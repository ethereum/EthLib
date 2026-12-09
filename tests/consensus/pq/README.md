# The PQ fork

These vectors check the PQ fork of the beacon chain, for the minimal preset.
No release of consensus-specs holds PQ cases yet, so they were generated from the `pq` branch.

The directory holds 123 cases in `minimal/pq/`, one subdirectory per runner and handler.

- `fork/fork/` holds 16 upgrade cases.
  Each one gives a Heze state and the PQ state that the upgrade makes from it.
  The cases cover validators and builders with and without registered leanXMSS keys, slashed and exiting validators, pending deposits, and keys derived from a BLS key.
- `transition/core/` holds 3 transition cases with the PQ fork at epoch 2.
  Each one starts from a Heze state at genesis and runs 16 blocks.
  Blocks 0 to 14 are Heze blocks, and block 14, at slot 15, is the last one before the fork.
  The payload of block 14 is delivered, so block 15, the first PQ block, has a full parent.
  Block 15 carries the execution requests that the bid of block 14 commits to.
  Two cases give the state after block 15.
  In the third, block 15 adds a voluntary exit to the requests of that parent.
  The parent comes before the fork, and its requests have the Heze form, which has no voluntary exits.
  So block 15 is invalid, and the case has no post state.
- `operations/` holds 61 cases of 12 block operations.
  They cover the attestations and attester slashings of PQ, the RANDAO reveal by VRF, the parent payload, and each execution request.
  The requests are the deposits, withdrawals and consolidations, the builder deposits and exits, the voluntary exits, and the validator and builder preregistrations.
  Each case gives a PQ state, one operation, and the state after it.
  The one invalid case, a reveal of another validator, has no post state.
- `epoch_processing/` holds 14 cases of 3 steps of the epoch transition.
  The steps are the window of aggregation committees, the pending deposits with the legacy deposits, and the expiry of preregistrations.
  Each case gives the state before the step and the state after it.
  The files `pre_epoch` and `post_epoch` give the states before and after the whole epoch transition, and the test does not read them.
- `sanity/blocks/` holds 3 block cases, and `random/random/` holds 16.
  Each one gives a PQ state, some blocks, and the state after them.
  The case `invalid_proof_without_attestations` has a block without attestations whose proof is not empty, and no post state.
- `networking/gossip_attester_slashing/` holds 10 gossip cases of the attester slashings of PQ.
  Each one gives a store, a message, and the outcome and reason that gossip validation gives it.

`bindings/python/tests/consensus/test_pq_vectors.py` runs each case.

The checks of the bindings verify BLS signatures.
They reject every leanXMSS signature and STARK proof, since they hold no leanXMSS verifier.
So the test runs each case that holds a valid leanXMSS signature or STARK proof with every signature check off.
These cases are the PQ blocks of the transition cases, 3 attester slashings and 2 sanity cases, and the test lists them.
It also checks that the bindings reject each of them with the checks on.
The gossip case `gossip_attester_slashing__reject_invalid_stark_2` needs a STARK verifier to give its reason, so the test checks only the reason that the bindings give.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `pq`, at commit `901d0903e7f59fba1243f9ad3bd8e2d490560360`.
That commit signs with py-lean-pq 0.22.0, whose leanXMSS signatures are 1,556 bytes long.

In a checkout of that commit, with `$OUT` an empty directory:

```bash
make build
T=tests/core/pyspec/eth_consensus_specs/test/pq
uv run pytest --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  $T/block_processing $T/epoch_processing $T/fork $T/networking $T/random $T/sanity $T/transition
```

Then copy the `minimal` directory of `$OUT` here.
Two runs give the same bytes.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/`.
