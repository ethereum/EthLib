# Unsigned ENR provenance model

An unsigned record can identify a public-key commitment without authenticating its endpoint or metadata claims.
`UnsignedEnr.lean` models this distinction in Felix Lange's [draft, network-specs issue 294](https://github.com/ethereum/network-specs/issues/294).
The issue and its ten comments were read through the comment of 2026-12-09; this model treats them as proposals, not normative changes to ENR v4.

Import `EthLib.Networking.Proofs.Models.UnsignedEnr` explicitly to use the model.
No specification, export or default proof aggregator imports it.
It defines no encoding, parser, identity-scheme registration or network operation.
The v4 signature checks, 300-byte limit and discovery acceptance rules remain those of [EIP-778](https://eips.ethereum.org/EIPS/eip-778).

## Source mapping

| Source | Model | Status |
| --- | --- | --- |
| Issue 294, Removing the signature | `Record` has a 32-byte key hash, sequence and claims, with no signature. | Draft proposal. The field layout is semantic, not an RLP layout. |
| Issue 294, Removing the signature | `binds` compares the presented key's hash to the expected commitment. | Draft identity relation; the hash and key encoding remain abstract. |
| Issue 294, Liveness validation makes us visit the node anyway | A contact event can add an endpoint fact only after the key and direct-contact checks succeed. | Model assumption: evidence identifies the key at the exact observed IP address and UDP port. Reachability alone is insufficient. |
| Issue 294, Record updates only from source | Receipt preserves authenticated facts; confirmation checks the whole record. | Draft source-only rule, with its unspecified mechanism represented by an abstract check. |
| [Lange, 2026-12-03](https://github.com/ethereum/network-specs/issues/294#issuecomment-7374687194) | The key type and evidence checks are parameters. | Proposed ML-DSA certificate signing; no parameter set, certificate format or WebTransport mechanism is selected. |
| [Lange, 2026-12-06](https://github.com/ethereum/network-specs/issues/294#issuecomment-7461592462) | No transitional v4 rule is added. | A signed v4 record carrying a PQ hash is a separate migration proposal, conditional on the existing signature's security. |
| [Discussion, 2026-12-07](https://github.com/ethereum/network-specs/issues/294#issuecomment-7496382948) | Relayed contents cannot remove authenticated facts either. | The discussion asks about metadata filtering, eviction and bans; it does not establish a client policy. |
| EIP-778, Specification and v4 Identity Scheme | Existing sequence, pair, endpoint and byte types are reused. | Normative v4 code is unchanged; the draft is a separate model. |

## Evidence and assumptions

`Record` reuses `UInt64`, `Bytes32` and the ENR key/value representation.
Its pairs can contain endpoint claims and arbitrary metadata.
They are untrusted data, without a wire-format validity claim.
Record equality is structural: pair order and duplicate keys are not normalised, so the model's exact-record check is stricter than ENR's sorted, unique-key rule.
`Discv5.Endpoint` denotes the observed IP address and UDP port, independently of those pairs.
The abstract contact check must validate the endpoint and authenticate possession of the key there.
Knowing a public key, a matching hash, a certificate hash or receiving an unauthenticated PONG does not supply that evidence.

`Primitives` supplies a public-key hash and two evidence checks.
The contact check establishes a key at an observed endpoint; the record check establishes direct confirmation of the exact record, including its sequence and all pairs.
Confirmation attributes the claims to that key; it does not establish that the claims are true.
`Sound` states their assumptions against independently supplied `Semantics` relations.
`authentic_run` proves that the assumptions preserve authenticity over mixed histories, provided the starting state is authentic.
It does not prove those assumptions for TLS, QUIC, ML-KEM or ML-DSA.
In particular, ML-KEM key establishment alone is not an authentication mechanism in this model.

The commitment denotes the key that matches it, not an externally trusted named node.
Authenticating a previously known identity also needs an independently trusted expected commitment.
`key_eq_of_binds` needs exclusion of a second preimage for that designated key; there is no axiom of global hash injectivity and no computational PQ security bound.
The receipt theorems need neither that condition nor the soundness assumptions.

`State` is a history of evidence, not a discovery table or a live-session cache.
Receipt adds hints; successful checks append facts and failed checks leave the state unchanged.
These choices expose provenance without choosing eviction, version selection, expiration, anti-replay, rotation or ban policy.
The evidence checks must supply freshness where a transport requires it.
The theorems do not assert that a previously contacted endpoint remains reachable.

## What the theorems establish

`receipt_history_preserves` preserves both authenticated collections for every initial state and every finite list of received records.
Thus arbitrary sequence jumps, changed metadata, duplicates and different commitments confer no additional authority and remove none.
`receipt_history_unauthenticated` specializes this result to an empty evidence history.
`binds_update` shows why a key hash does not protect the claimed content: changing the sequence and pairs preserves the binding test.

Endpoint and content evidence stay separate in both directions.
`contact_preserves_records` shows that contact does not confirm metadata.
`confirmation_preserves_endpoints` shows that confirmation does not prove contact with any advertised endpoint.
For example, a relay can advertise sequence 2 while the observer holds a directly confirmed record at sequence 1.
The observer retains its sequence-1 evidence until separate source evidence is supplied; the relay's larger number changes only its hints.

## Open design choices

The draft's illustrative `mlk7` name, reuse of the signature slot and `qh` certificate hashes are not standardized here.
The public-key hash algorithm, key encoding and domain separation, certificate authorization and rotation, and record-hash validation mechanism remain unspecified.
The issue proposes QUIC datagrams and TLS but does not provide a complete handshake or migration protocol.
Lange describes libp2p changes as a [non-goal](https://github.com/ethereum/network-specs/issues/294#issuecomment-7374755631) and leaves DNS-list replacement [open](https://github.com/ethereum/network-specs/issues/294#issuecomment-7554004732).
Discussion measurements and suggested transport tuning are not treated as normative rules or independently reproduced results.
There is no refinement theorem to an implemented unsigned protocol, since none is specified here.

## Checks

Run the model, offline behavioral tests and scoped axiom audit:

```sh
lake build --wfail EthLib.Networking.Proofs.Models.UnsignedEnr test-unsigned-enr check-decls
lake exe test-unsigned-enr
lake exe check-decls --scope EthLib.Networking.Proofs.Models.UnsignedEnr --baseline /dev/null EthLib.Networking.Proofs.Models.UnsignedEnr
```

The executable tests use small mock keys and exact-match evidence, including a deliberately colliding hash.
Their expected results follow from the documented trust boundaries; they are not PQ test vectors.
The v4 regression uses the pinned EIP-778 vector, then rejects a changed sequence, an absent signature, the draft scheme name and an oversized record.
CI runs this executable and the scoped audit separately from the default build.
The `doc-names` executable loads this model by default to check this README, so a compile error here also fails `doc-names`; nothing else depends on it.
No test opens a socket or contacts a discovery endpoint.
