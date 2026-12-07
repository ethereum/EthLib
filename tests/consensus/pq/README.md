# The upgrade to PQ and the first PQ blocks

These vectors check the upgrade from Heze to PQ, and the first blocks that a chain builds after it.
No release of consensus-specs holds PQ cases yet, so they were generated from the `pq` branch.

The directory holds two groups of cases, both for the minimal preset.

- `minimal/pq/fork/` holds 16 upgrade cases.
  Each one gives a Heze state and the PQ state that the upgrade makes from it.
  The cases cover validators and builders with and without registered leanXMSS keys, slashed and exiting validators, pending deposits, and keys derived from a BLS key.
- `minimal/pq/transition/` holds 3 transition cases with the PQ fork at epoch 2.
  Each one starts from a Heze state at genesis and runs 16 blocks.
  Blocks 0 to 14 are Heze blocks, and block 14, at slot 15, is the last one before the fork.
  The payload of block 14 is delivered, so block 15, the first PQ block, has a full parent.
  Block 15 carries the execution requests that the bid of block 14 commits to.
  Two cases give the state after block 15.
  In the third, block 15 adds a voluntary exit to the requests of that parent.
  The parent comes before the fork, and its requests have the Heze form, which has no voluntary exits.
  So block 15 is invalid, and the case has no post state.

`bindings/python/tests/consensus/test_pq_vectors.py` runs each upgrade case, and replays each transition case block by block.
Each block names the root of the state after it, and EthLib checks that root at each block.
The test then compares the final state with the post state, byte for byte.

The test checks the BLS signatures of the Heze blocks.
With the checks on, the bindings reject every leanXMSS signature and STARK proof, since they hold no leanXMSS verifier.
So the test runs block 15 with every signature check off.
No signature or proof in block 15 is checked here: the leanXMSS signature of the proposer, the RANDAO reveal, and the STARK proof of the attestations.

## How the cases were produced

The cases come from the reference tests of `ethereum/consensus-specs`, branch `pq`, at commit `67c1688e9059e6a84d8217990b3fc06bb4a766a7`.
That commit signs with py-lean-pq 0.22.0, whose leanXMSS signatures are 1,556 bytes long.

At that commit the three transition tests save their pre state before they register the leanXMSS keys of the validators.
Block 0 then names a parent root that the saved pre state does not give, so no replay passes block 0.
Pull request 5959 of consensus-specs registers the keys before the tests save the state.
It is not merged yet, and it is based on an earlier commit of the branch.
So the cases here were generated with its change applied to the pinned commit, and the change is recorded below.
It changes only the three pre states of the transition cases.
Once the pull request is merged, the pin moves to the merge commit, and this section drops the change.

In a checkout of the pinned commit, save the change below as `$PATCH`, with `$OUT` an empty directory:

```bash
git apply "$PATCH"
make build
uv run pytest --fork=pq --preset=minimal --reftests --reftests-output="$OUT" \
  tests/core/pyspec/eth_consensus_specs/test/pq/fork \
  tests/core/pyspec/eth_consensus_specs/test/pq/transition
```

Then copy the `minimal` directory of `$OUT` here.
Two runs give the same bytes.
Then rebuild `SHA256SUMS`: keep its `# Source:` line, and list the sha256 of every file under `minimal/`.

The change of pull request 5959:

```diff
--- a/tests/core/pyspec/eth_consensus_specs/test/pq/transition/test_transition.py
+++ b/tests/core/pyspec/eth_consensus_specs/test/pq/transition/test_transition.py
@@ -26,7 +26,6 @@ def _transition_to_pq_after_full_payload(spec, post_spec, state, fork_epoch, pre
     ``requests``, then upgrade the state at the fork slot. Return the pre-fork
     blocks and the post-fork state.
     """
-    register_xmss_pubkeys(spec, state)
     last_pre_fork_slot = spec.Uint64(fork_epoch) * spec.SLOTS_PER_EPOCH - 1
     blocks = [
         pre_tag(block)
@@ -79,6 +78,7 @@ def test_transition_full_last_pre_fork_payload(
     post_spec, _ = spec_with_config_overrides(
         get_copy_of_spec(post_spec), {"PQ_FORK_EPOCH": fork_epoch}
     )
+    register_xmss_pubkeys(spec, state)
     yield "pre", state
 
     deposits = _prepare_pre_fork_deposit_requests(spec, state)
@@ -118,6 +118,7 @@ def test_transition_full_last_pre_fork_payload_with_pq_registration(
     post_spec, _ = spec_with_config_overrides(
         get_copy_of_spec(post_spec), {"PQ_FORK_EPOCH": fork_epoch}
     )
+    register_xmss_pubkeys(spec, state)
     yield "pre", state
 
     deposits = _prepare_pre_fork_deposit_requests(spec, state)
@@ -159,6 +160,7 @@ def test_transition_full_last_pre_fork_payload_with_voluntary_exit(
     post_spec, _ = spec_with_config_overrides(
         get_copy_of_spec(post_spec), {"PQ_FORK_EPOCH": fork_epoch}
     )
+    register_xmss_pubkeys(spec, state)
     yield "pre", state
 
     deposits = _prepare_pre_fork_deposit_requests(spec, state)
```
