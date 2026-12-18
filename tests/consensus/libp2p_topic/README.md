# Electra attestation topic binding

This integration gives C-04.01 through C-04.03 of the [libp2p-fv inventory][inventory] a concrete Electra profile.
It uses EthLib's topic parser, topic table, Snappy decoder and typed SSZ decoder.
It adds a proof witness and a compiled fixture runner, not a dependency on libp2p-fv or a client-facing API.
The profile accepts only `beacon_attestation_{subnet_id}` at one configured digest, with the `ssz_snappy` encoding.
EthLib calls Electra's combined network upgrade `.pectra`.

## Sources and scope

The inventory is pinned to NyxFoundation/libp2p-fv commit c31228c2493a2736d1df478b10835c64b9c82d1b.
Its C-04 rows are the integration obligations; they do not supply an implementation or an Ethereum wire specification.
The reference for this profile is ethereum/consensus-specs commit dbc6c68e3607c217009fcec8ef56db3461978ff7, the repository's shared test pin, in [Electra topics and messages][topics] and [Phase 0 topics and messages][phase0].
That reference selects `SingleAttestation` for attestation subnet messages from Electra.
The integration reuses EthLib's existing definitions rather than copying the reference implementation.

| Obligation | Evidence in `EthLib/Consensus/Proofs/Gossip/Libp2pTopic.lean` |
| --- | --- |
| C-04.01: reject unknown topics | `select_error_of_unknown` and `decode_error_of_select` |
| C-04.02: preserve the selected fork, topic, subnet and schema | `select_eq_ok_iff`, `schema_eq_singleAttestation` and `decode_eq_ok_iff` |
| C-04.03: refuse a different object schema | `decode_error_of_schema`, plus wrong-shape SSZ cases in the runner |

These are universal Lean statements about the profile, not a proof of libp2p-fv's entire pipeline.
The inventory's parser and validator contracts remain external to its pipeline model.
No code in another repository changes, and this integration adds no leanP2P or ENR behavior.

## Assumptions

The caller must supply the configuration and digest of the intended Electra network.
The profile compares the wire digest exactly; it does not compute a digest, authenticate the configuration or resolve digest collisions.
It allows no overlap with another fork, even if that fork uses the same SSZ schema.
This is a restriction of this profile, not a rule that all cross-fork objects are invalid.

The claimed object schema must describe the object presented by the caller.
It is compared with the schema in EthLib's topic table, and it never chooses the decoder.
SSZ has no nominal type tag: equal layouts cannot reveal the producer's intended type or fork from bytes alone.
Schema disagreement is therefore checked explicitly, while malformed payloads must independently fail the real decoder.

Topic parsing only checks string syntax.
Selection additionally checks the configured digest, attestation topic family and subnet membership.
Decoding additionally checks the claimed schema, bounded Snappy decompression and SSZ structure.
None of those successes is gossip ACCEPT: signatures, subnet assignment from committees, timing, state, duplicate handling and ordered consensus validation remain separate obligations.

## Fixtures

`scripts/Libp2pTopicTests.lean` derives its expected values by hand from the layouts below.
No output of the code under test supplies the expected object or wire bytes.
The synthetic digest `12345678` is not a mainnet digest.
Mainnet's preset and configuration supply the 64-subnet membership and payload cap.
The Snappy literal follows sections 1 and 2.1 of the [pinned format description][snappy].

The positive object has committee index 3, attester index 5, and zero in every remaining field.
It is structurally decodable but carries no valid signature.
Its SSZ layout is:

```text
committee index:       8 bytes, little-endian 3
attester index:        8 bytes, little-endian 5
attestation data:    128 zero bytes
signature:            96 zero bytes
total:               240 bytes
Snappy length:       f0 01
Snappy literal tag:  f0 ef  (one length byte; 239 + 1 literal bytes)
```

Selection cases cover subnets 0, 63 and 64, unknown and non-attestation names, noncanonical subnet strings, malformed and mismatched digests, and wrong encoding and prefix.
Decoding cases cover mismatched schemas, signed-exit bytes under the correct claimed schema, truncated SSZ and Snappy, and an excessive declared length.
Inputs that fail two checks pin the order of those checks.
The signed-exit fixture has 112 zero bytes: two uint64 fields and a 96-byte signature.
Neither successful parsing nor successful decompression can turn those bytes into a single attestation.

Run `lake exe libp2p-topic-tests`.
CI builds the runner separately from the default targets and runs it with the verification checks.
The universal proofs belong to the default proof build and its declaration/axiom check.

[inventory]: https://github.com/NyxFoundation/libp2p-fv/blob/c31228c2493a2736d1df478b10835c64b9c82d1b/docs/properties/encoding-and-validation.md#c-04
[topics]: https://github.com/ethereum/consensus-specs/blob/dbc6c68e3607c217009fcec8ef56db3461978ff7/specs/electra/p2p-interface.md#topics-and-messages
[phase0]: https://github.com/ethereum/consensus-specs/blob/dbc6c68e3607c217009fcec8ef56db3461978ff7/specs/phase0/p2p-interface.md#topics-and-messages
[snappy]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt
