# Consensus test vectors

A preset or a configuration of the beacon chain is a list of named values.
EthLib writes each list in Lean, and a typo in one value would change every rule that reads it.
So the Python suite compares the Lean values with the files that consensus-specs publishes.

The directory `parameters/` holds those files: the mainnet and minimal presets from Phase 0 to Heze, and the mainnet and minimal configurations.
They come from `ethereum/consensus-specs` at commit `fcc2faa420e03a279afd49b439e8cc03d510c324`, the release `v1.7.5`.
Each file keeps its upstream bytes and its upstream path below `parameters/`, and `parameters/SHA256SUMS` records its digest.

`bindings/python/tests/consensus/test_parameters.py` reads them and runs three comparisons:

- Each preset in Lean holds every value of the preset files, under the same name.
- Each configuration in Lean holds every value of its file, except three kinds.
  The gossip message ID defines the two message domains of the file as constants, so the configuration leaves them out.
  It leaves out Izar, the fork after Heze in the release, which EthLib does not define: its fork version and epoch, and seven values of Izar.
  These are the withdrawal delay of unregistered validators and the activation churn quotient of Izar.
  They are also the sizes of the core and of an orbit, and the entry churn quotient of the core.
  The last two are the number of attestation subnets and the subnets per node.
  It also leaves out the values of the feature forks of EIP-8198 and EIP-7805, which no fork schedules.
- At each fork from Phase 0 on, the parameters in Lean hold each value that a fork replaces.
  Each one is the value of the latest fork that names it.

A replacement carries the name of its fork as a suffix, such as `INACTIVITY_PENALTY_QUOTIENT_ALTAIR` in the Altair preset.
One suffixed value is new rather than a replacement: `MAX_EFFECTIVE_BALANCE_ELECTRA`, the largest effective balance of a compounding validator.
The suite fails on any other suffixed value, so a replacement that Lean does not hold cannot pass unnoticed.

The directory `networking/` holds the custody vectors of Fulu from the test release `v1.7.5` of `ethereum/consensus-specs`, built at the same commit.
They are the cases of the handlers `get_custody_groups` and `compute_columns_for_custody_group`, copied byte for byte under their path in `mainnet.tar.gz` and `minimal.tar.gz`.
The minimal cases hold the same values as the mainnet ones, because the two presets share every custody parameter.
They still run the Lean definitions on the minimal preset.
The release repeats the same cases for Gloas, with only the fork name changed, so the directory keeps those of Fulu.
`bindings/python/tests/consensus/test_custody.py` runs each case through the Lean definitions.

The directory `ssz_static/` holds static SSZ cases of the containers that EthLib defines.
A case gives the bytes of a container, compressed with Snappy, and the root of its value.
They are copied byte for byte under their path in `minimal.tar.gz` and `mainnet.tar.gz`, from Phase 0 to Heze.
From each archive the directory keeps the first case of each suite.
The suite `ssz_limit` is the exception, and the directory keeps only its minimal cases.
From Gloas it gives one case at the limit and one case past it for each list whose limit the release tests.
At Heze these include the two lists of PQ registration requests.
The directory keeps every case of the suite for the containers that EthLib defines.
A case keeps the file `meta.yaml` that says whether it is valid, and a case past the limit has no `roots.yaml`.
Such a case must fail to decode at that limit, with one element more than the limit allows.
The suite also gives cases of bare list types, such as `Attestations`, which EthLib names only as fields of a container.
Each of those lists is a field of a container whose cases the directory keeps, so the directory leaves them out.
It keeps the files `serialized.ssz_snappy` and `roots.yaml` of each case, and leaves out `value.yaml`.
The release has no Heze case of `Deposit`, `Eth1Block` and `Eth1Data`.
[EIP-8015](https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8015.md) removes the deposits and the eth1 data of the block body, and the eth1 fields of the state.
`bindings/python/tests/consensus/test_ssz_static.py` decodes each case in Lean, then checks the root and the bytes encoded again.
Every week, the same test also runs every case of both archives for the containers that EthLib defines.
It then checks that the vendored files are copies of the archived ones.

The directory `shuffling/` holds the shuffling cases of Phase 0 from the same test release, for the minimal and the mainnet presets.
They are copied byte for byte under their path in `minimal.tar.gz` and `mainnet.tar.gz`.
Each case gives a seed, a count of indices and the shuffled position of each index.
The shuffle runs the 10 rounds of the minimal preset or the 90 rounds of the mainnet preset.
`bindings/python/tests/consensus/test_shuffling.py` compares each list with the shuffle in Lean.

The run on each change reads only the cases of this directory, and the weekly parity job reads every case of the archives.
That job also fails when a preset, fork and handler that a runner covers has no case here.
So a new runner comes with vendored cases of each preset and fork.

The directory `merkle_proof/` holds every `single_merkle_proof` case of `BeaconBlockBody`, from Deneb to Fulu, in both archives.
A case gives a body, a generalized index, the node at that index and its branch.
Each case keeps its files `object.ssz_snappy` and `proof.yaml` under its path in the archive.
`bindings/python/tests/consensus/test_merkle_proof.py` builds the node and the branch in Lean, and compares them with the case.

The directory `light_client/` holds the `single_merkle_proof` cases of the light client, from Altair to Gloas, in both archives.
A case gives a beacon state or a block body, and the node of a sync committee, the finalized root or the execution data.
From Capella to Fulu that data is the execution payload, and from Gloas the parent block hash of the bid.
It also gives the generalized index of that node and its branch.
Each case keeps its files `object.ssz_snappy` and `proof.yaml` under its path in the archive.
`bindings/python/tests/consensus/test_light_client_proofs.py` builds the node and the branch in Lean, and compares them with the case.
It also climbs the branch with the SHA-256 of `hashlib`, to check that it reaches the root of the value.
Every week, the parity job runs every case of both archives, and the same test checks that the vendored files are copies.

The same directory holds the minimal `sync` and `update_ranking` cases of the light client, from Altair to Gloas.
A `sync` case gives a trusted block root, a bootstrap and a list of steps.
A step processes an update or forces one, then gives the slot and the roots of the finalized and the optimistic header.
A `sync` case also gives its configuration, which replaces values of the minimal configuration.
The directory keeps every `sync` case: the five of each fork that stay at one fork, and those that upgrade to a later fork.
An upgrade case brings the bootstrap, the updates or the store to the form of a later fork first.
An `update_ranking` case lists updates from the best to the worst.
`bindings/python/tests/consensus/test_light_client_sync.py` runs both kinds of cases in Lean.

The directory `data_columns/` holds the Fulu and Gloas cases of the gossip handler `gossip_data_column_sidecar`, in both archives.
Each case keeps its files under its path in the archive, except the state, which the checks of a sidecar alone do not read.
A case gives some sidecars, each with the verdict of gossip validation and the reason for a rejection.
`bindings/python/tests/consensus/test_data_column.py` runs the three checks of a sidecar alone at Fulu: its shape, its branch and its cell proofs.
A sidecar rejected for one of them fails that check, and every other sidecar passes all three.
From Gloas a sidecar has no branch, and its commitments are in the bid of the block whose root it names.
So from Gloas the file finds that block among the blocks of the case, and runs the two other checks against it.
A sidecar whose block the case does not give must be rejected before gossip validation reads the block.
The Fulu and Gloas cases run in full from `gossip/`, which keeps them with their state.
The same file rebuilds every sidecar of a block from one sidecar, and from the bodies of `merkle_proof/` for Fulu.
From Gloas it rebuilds each valid sidecar from its block, and from itself.
It also builds the matrix of two blobs of the KZG vectors under `tests/cryptography/kzg/`, and recovers it from half of its columns.


The directory `operations/` holds block operation cases of `minimal.tar.gz`, copied byte for byte under their path in the archive.
A case gives a state before the operation, the operation, and the state after it when the operation is valid.
A case without a state after it must be rejected.
The directory keeps two cases of each handler that EthLib runs, at each fork from Phase 0 to Gloas where it runs.
These are the block header, and the proposer and attester slashings, from Phase 0 to Gloas.
They are also the attestation from Phase 0 to Gloas and the deposit from Phase 0 to Electra.
The voluntary exit runs from Phase 0 to Gloas too.
The attestation at Electra and Fulu and the voluntary exit at Electra, Fulu and Gloas keep one case each.
The deposit, withdrawal and consolidation requests run from Electra to Gloas.
After Electra the requests keep one case each.
The sync aggregate runs from Altair to Gloas.
The execution payload runs from Bellatrix to Fulu.
Its cases also fix the answer of the execution layer, in `execution.yaml`.
Bellatrix keeps two more of them: a payload with a transaction of no bytes, and a wrong parent hash.
The withdrawals and the changes of BLS credentials run from Capella to Gloas.
At Gloas the block header, the attester slashing, the sync aggregate and the change of BLS credentials keep one case each.
At Gloas the proposer slashing keeps three cases, and the withdrawals four.
The handlers new at Gloas are the payload attestation, the execution payload bid, the builder deposit and exit requests, and the parent execution payload.
The parent execution payload runs from a block whose payload is in its parent.
From Gloas a slashing also removes the pending builder payments of the slashed proposer.
At Gloas the attestation keeps four cases.
In the two valid cases, a builder payment gains weight, and a payload vote that does not match earns no head flag.
The two invalid cases have an index above one, and index one in a vote for the block of its own slot.
The exit churn cases of Gloas run as voluntary exits, and the directory keeps one of them.
Where the handler has both, one case is valid and one invalid.
Every builder deposit or exit request case of the release has a state after it.
So the second case of these two handlers is a request that leaves the state as it was.
At Heze the directory keeps 16 cases of the validator PQ registration request and six of the builder one.
No CI job runs the Heze operation cases of the archive.
So each of these cases is chosen for a check that no other kept case reaches.
They cover who may register, which key is free, which target a consolidation may name, and what a registration records.
It also keeps three cases of the parent execution payload with such requests.
In two of them, a validator or a builder starts to exit in the same payload, so its registration is ignored.
Another validator or builder then registers the same data.
These two cases stand in for the handler cases of a validator or a builder that has started to exit.
In the third, the block leaves out a registration that the parent bid commits to.
The other Heze operation cases of the release run only locally, from the archive.
A mainnet state is a few hundred kilobytes, so only the weekly parity job reads the mainnet cases, up to Gloas.
`bindings/python/tests/consensus/test_operations.py` runs each case through the Lean transition and compares the state after it.

The directory `epoch_processing/` holds epoch step cases of `minimal.tar.gz` in the same way.
A case gives a state before the step and the state after it.
The directory keeps two cases of each step that EthLib runs, at each fork from Phase 0 to Gloas where it runs.
These are justification and finalization, and the rewards and penalties, from Phase 0 to Gloas.
The inactivity scores, the rotation of the flags and the sync committee update run from Altair to Gloas.
The historical summaries run from Capella to Gloas.
The registry updates, the slashings and the effective balances run from Phase 0 to Gloas.
They keep one case each at Electra, Fulu and Gloas.
The resets of the deposit votes, the slashings and the RANDAO mixes run from Phase 0 to Gloas.
The historical roots run from Phase 0 to Bellatrix, and the rotation of pending attestations at Phase 0.
They are also the proposer lookahead at Fulu and Gloas.
Then come the builder pending payments and the window of payload committees at Gloas.
The pending deposits and the pending consolidations run from Electra to Gloas.
Electra keeps three cases of the deposits and two of the consolidations, and Fulu and Gloas one each.
The deposit churn cases of Gloas run as pending deposits, and the directory keeps two of them.
The release has a single case of the window, so the directory keeps that one.
Where a step has no case without a state after it, both kept cases are valid.
The release has no mainnet case of the sync committee update, since its period is 256 epochs.
At Heze the steps run only from the archive, so the directory keeps no Heze case.
`bindings/python/tests/consensus/test_epoch_processing.py` runs each case through the Lean step and compares the state after it.

The directory `rewards/` holds rewards cases of `minimal.tar.gz` in the same way.
A case gives a state, and the rewards and penalties of each validator for each kind of vote.
Before Altair the kinds are the source, the target, the head, the inclusion delay and inactivity.
From Altair the source, the target and the head are participation flags, and the inclusion delay is gone.
The directory keeps one case of each group at each fork from Phase 0 to Gloas.
The groups are `basic`, `leak` and `random`, and from Altair also `inactivity_scores`.
At Heze the groups run only from the archive, so the directory keeps no Heze case.
`bindings/python/tests/consensus/test_rewards.py` computes each kind of deltas in Lean and compares them with the case.

The directory `transition/` holds cases of the whole state transition from `minimal.tar.gz` in the same way.
A `sanity/slots` case advances a state by some slots.
A `sanity/blocks`, `finality` or `random` case runs a list of signed blocks, and must be rejected when it has no state after it.
The directory keeps two cases of each group at Phase 0, Altair, Bellatrix, Capella and Deneb.
Electra, Fulu and Gloas keep one case of each group.
Gloas keeps three `sanity/slots` cases: two reset the availability of a payload, and one crosses an epoch.
At Heze the groups run only from the archive, so the directory keeps no Heze case.
`bindings/python/tests/consensus/test_transition.py` runs each case through the Lean transition and compares the state after it.

The directory `fork/` holds upgrade cases from `minimal.tar.gz` in the same way.
A case gives a state of one fork and the state that the upgrade to the next fork makes of it.
The directory keeps at least two cases of each upgrade from Altair to Heze.
It keeps more where the upgrade has steps of its own: the attestations of Altair, the queues of Electra and the builders of Gloas.
`bindings/python/tests/consensus/test_fork.py` runs each case through the Lean upgrade and compares the state after it.

The directory `fork_choice/` holds cases of the fork choice from `minimal.tar.gz` in the same way.
A case starts a store from an anchor state and an anchor block, then runs a list of steps.
A step moves the clock, adds a block, an attestation, an attester slashing or a block of proof of work, or checks the store.
From Deneb a block step can also give the blobs and the proofs that the node holds for the block.
The directory keeps one case of each handler at Altair, Bellatrix, Capella and Deneb, and two of `on_block`, one of which a store must reject.
At Bellatrix it also keeps two `on_merge_block` cases.
In the first, the first payload follows a terminal block of proof of work.
In the second, the store does not know the parent of the block that the payload follows.
At Deneb it also keeps two `on_block` cases with blobs.
In the first, the proofs show that the blobs match the commitments of each block.
In the second, a proof does not match, so the store rejects the block.
At Electra and Fulu it keeps the smallest case of each handler, of the optimistic sync and of each fast confirmation suite.
Electra adds the handler `deposit_with_reorg`.
At Fulu its `on_block` case is one whose block lacks the columns that the node samples.
At Gloas it also keeps the smallest case of each fast confirmation suite.
It also keeps three fork choice compliance cases of `block_cover_test` from `comptests.tar.gz` of the same release.
A generator derives these cases from models of block trees.
In the Altair case the store must reject three of the blocks.
Two cases run at Gloas.
In one the store rejects four blocks.
In the other it rejects two blocks, and it accepts some payload committee votes and rejects others.
At each of Fulu and Gloas, two cases set `ATTESTER_SLASHINGS_DISABLED_EPOCH` to 1 for EIP-8560.
In one, the store accepts a block with an attester slashing at slot 7 and rejects one at slot 8, the first slot of epoch 1.
In the other, the store clock reaches slot 8 before the block from slot 7 arrives.
The store accepts that block and makes it the head.
A further Gloas case disables attester slashings from epoch 0.
`bindings/python/tests/consensus/test_fork_choice.py` runs each case on one store in Lean and compares each step with the case.

The directory `gossip/` holds gossip validation cases from `minimal.tar.gz` in the same way.
A case starts a store from an anchor state and an anchor block, then validates a list of messages of one topic in turn.
Each message expects to be valid, ignored or rejected, and a failure names its reason.
The directory keeps the cases of attester slashings, proposer slashings, voluntary exits and changes of BLS credentials.
It keeps every case of these topics at Capella and Deneb, since Deneb changes the domain of an exit signature.
At Phase 0, Altair, Bellatrix, Electra and Fulu it keeps the case with one valid message of each topic.
It also keeps the cases of the two sync committee topics, which start at Altair.
It keeps every case of these two topics at Altair, and the case with one valid message at each later fork.
It keeps every case of the block topic from Altair to Deneb.
A block case may import more blocks after the anchor, and mark some as failed or pending.
It may also give the status of their payloads.
The store takes the justified and finalized checkpoints from the states of the blocks it imports.
At Phase 0, Electra and Fulu it keeps the case with one valid block.
It keeps every case of the attestation and aggregate topics at Altair, Deneb and Electra.
Deneb changes the window of time of a vote, and Electra moves the committee out of the attestation data.
At Phase 0, Bellatrix, Capella and Fulu it keeps the case with one valid message of each of these topics.
It keeps every blob sidecar case at Deneb, and at Electra the valid case and the case of an index past the limit.
It keeps every Fulu case of the column sidecar topic, with its state.
It keeps every Fulu case of the partial column topic too.
A partial message carries some cells of one column and a bitmap of the blobs that they belong to.
On the first push it also carries the header of its block.
A case gives a group ID with each message, and may list headers that the node has already validated.
It also keeps every Gloas case of the partial column topic.
From Gloas a partial message has no header, and its group ID also names the slot of its block.
At Gloas it keeps four cases of the topic of proposer preferences.
It also keeps every Gloas case of the topics of payload envelopes and of payload votes.
From Gloas a block of a case may come with the envelope of its payload, which the store keeps.
It keeps ten Gloas cases of the bid topic.
A bid case can send proposer preferences before a bid.
The store takes the verified parent payload from the blocks of the case.
A separate test sends the parent envelope through gossip alone and checks that the node ignores the bid.
It keeps 23 Gloas cases of blocks, attestations and aggregates, for the checks that Gloas adds.
Those checks read the bid of a block, its parent payload, and the payload that a vote sees.
The anchor block of a case may come with the envelope of its payload too.
At Gloas it keeps one valid case of each of the six topics that Gloas leaves unchanged.
It keeps every minimal Gloas case of the column sidecar topic too.
At Fulu and Gloas it also keeps three cases of EIP-8560 each.
The block topic rejects a block with an attester slashing, and the topic of attester slashings ignores two messages.
The `config.yaml` of each case sets the epoch to 0.
`bindings/python/tests/consensus/test_gossip_validation.py` validates each message in Lean and compares the outcome and the reason with the case.

The directory `genesis/` holds every genesis case of `minimal.tar.gz` in the same way.
An `initialization` case builds the genesis state from a block hash, a time and some deposits.
A `validity` case tells whether a candidate state launches the chain.
The release has genesis cases only at Phase 0 and only for the minimal preset.
`bindings/python/tests/consensus/test_genesis.py` runs each case through the Lean genesis and compares the result.

The test release publishes four archives.
Their SHA-256 digests are:

- `comptests.tar.gz`: `b2762b9e3845acbd1c326a4416baebc2088804a74965b7c0567217fc86afde44`, 326,533,920 bytes.
- `general.tar.gz`: `3bb36a4b261a117ef69367dce45b5f143125e5491b98317d8ce45ca364026f02`, 3,350 bytes.
- `mainnet.tar.gz`: `9f7d06e355232316b1192119d6684d5a46952b7ce1aa1ec5962ab3c80ae87fac`, 1,227,338,863 bytes.
- `minimal.tar.gz`: `c97e9ff9b58561b79011a2847f2f6702fac9a7fc690219903861e09f488c178e`, 657,923,590 bytes.

The directory `builder_api/` holds the examples of the Builder API, from `ethereum/builder-specs` at commit `fdd16ac22577b012460588fef7c9e3e5f816c320`.
They are SSZ examples and their JSON forms in `examples/<fork>/`, copied byte for byte under their fork.
From Bellatrix to Fulu, they are the files `signed_*`: every fork has a signed bid and a signed blinded block.
Bellatrix also has a signed validator registration.
For Gloas they are every file of `examples/gloas/`: a signed request authentication, builder preferences and a preferences request.

`bindings/python/tests/consensus/test_builder_api.py` decodes each example and encodes it again.
It checks signed roots against the roots of their message and signature, and Gloas roots with independent SSZ calculations.
It also compares a few fields with the JSON form.
The signatures of the examples are placeholders, so the tests of the signature checks sign their own messages.

The directory `beacon_api/` holds the schemas of the Beacon API, from `ethereum/beacon-APIs` at commit `0145e001d497de23313ea9263469f43077067afd`.
A schema says how the JSON of the API spells a container: the keys of each object, and the pattern of each string.
The files are copied byte for byte under their paths in that repository.
`beacon_api/SHA256SUMS` records the digest of each file.
They are the files of `types/` that define the containers of the `ssz_static/` cases, and the files that the schemas of those containers refer to.
Two of those references, in `types/altair/sync_committee.yaml`, pass through `beacon-node-oapi.yaml`, so the directory holds that file too.
Some other references of these files point to files that the directory does not hold, and the tests follow none of them.

`bindings/python/tests/consensus/test_beacon_api_json.py` writes the JSON of the `ssz_static/` cases through the bindings, and checks it against the schemas.
It checks every case of a fork that has a consensus version.
It also leaves out the containers that no schema defines, such as `SigningData`, and it asserts that list of names.
It reads the JSON back, in lowercase and in uppercase hex, and compares the bytes with the case.
The schemas give the lengths of lists and strings for the mainnet preset, so the test checks them only on mainnet cases.

A schema can give an example of a string.
The test takes the case with the most compressed bytes of each container at each preset and fork.
In it, the test takes one string of each type and shape of path, where the indices of lists do not count.
It puts the example in place of that string, unless the string is hex of a fixed length that the example does not have.
It then reads the document through the bindings.

The examples of `builder_api/` also come with JSON forms.
The test compares the JSON of the bindings with them, and reads them back to the same bytes.

The directory `relay_api/` holds files of the Relay API, from `flashbots/relay-specs` at commit `a4e0a50d9d46bfe881fd74cc7e0db366371f4eed`.
The source has no tag and no release; this commit is its Fulu update.
The files are copied byte for byte under their paths in that repository.
`examples/<fork>/submit_block_request.json` is the JSON example of a block submission, from Bellatrix to Fulu.
`specs/<fork>/builder.md` is the document that defines the containers of the submission at that fork.

`bindings/python/tests/consensus/test_relay_api.py` reads the payload of each example through the bindings, and from Deneb its blobs bundle, from Electra its requests.
The bid traces of the examples lack the key of the proposer, so the test checks that the bindings refuse them.
The blobs of the Deneb and Electra examples hold 32 bytes, not the 131,072 bytes of a blob.
The test checks that the bindings refuse those bundles too.
It then adds the key and pads each blob with zeros, and checks the bytes and the root of the whole submission.
It also reads the containers of the documents, and computes their roots in Python from the completed examples.
They agree with the roots of EthLib, except for the requests.
The Electra document bounds the consolidation requests of a payload by 1, and Fulu keeps that bound.
The mainnet preset bounds them by 2, so the trees of the two lists have different depths.
The test checks that the roots differ, and that they agree when the bound of the preset replaces that of the documents.
Another test builds the bid that a relay serves from each completed example, and from a generated submission.
It checks the header against the payload, with the roots of its lists computed in Python.
It also checks the value, the key, and from Deneb the commitments and from Electra the requests.
Two more tests build the list of validators that a relay serves from the minimal Fulu state of `light_client/minimal/fulu/light_client/single_merkle_proof/BeaconState/current_sync_committee_merkle_proof`.
The first registers every validator and compares the list with the proposer lookahead of the state, read from its JSON; with no registration the list is empty.
The second moves the state inside an epoch, replaces the lookahead, registers one validator, and checks that only the slots of that validator have entries.
A last test checks that the list is refused at the forks before and after Fulu.

The directory `keymanager_api/` holds files of the Keymanager API, from `ethereum/keymanager-APIs` at commit `2d8a02843cbf91f7ebc6274bf68a89b908019130`.
The files are copied byte for byte under their paths in that repository.
`keymanager-oapi.yaml` is the OpenAPI document, which names the schemas of the API.
`types/` holds the files that define those schemas, with an example of most of them.
`apis/builder_config.yaml` defines the builder configuration calls, with an example of a get and of a set.
The test runs both examples through the calls, which read and write the schemas `BuilderConfig` and `BuilderEntry`.
The source has no other test vectors.

`bindings/python/tests/consensus/test_keymanager_api.py` reads the example of each schema that EthLib specifies through the bindings, and checks what the writer gives back.
A schema with no example of its own takes the examples of its fields.
The test also checks the letter case of hex, the pattern of an integer, and the codes of the errors.
The same file runs the call that imports keystores, on keystores that it builds with PBKDF2 and AES-128-CTR, and on the PBKDF2 keystore of ERC-2335 in `tests/cryptography/keystore/`.
It checks the example of issue #2136 and the cases of the use case "Add a key" in `use-cases/README.md` of the source.
It also lists the keys of a client, and runs the use case "Delete a key" of the source, with the request `a, a, b, c` and its statuses.
It runs the calls on remote keys with the example of issue #2139: an import of `a, b, b` onto `a`, then a delete of `b, c`.
It moves a key from one client to another with a delete and an import, as the use case "Move a key" of the source says.
It runs the example of issue #2140 on the fee recipient, and sets the gas limit and the graffiti of a key, with the examples of the types as the defaults of the client.
It signs the voluntary exit of the case `basic` of the voluntary exits of `operations/minimal/`, at Capella and at Deneb, with the key of its validator, and checks the signature of the case byte for byte.

The directory `remote_signing_api/` holds the sign endpoint of the Remote-signing API, from `ethereum/remote-signing-api` at commit `514525ca961a9d001e96a02bf870285a8ae401a4`.
The file `signing/paths/sign.yaml` is copied byte for byte under its path in that repository.
It defines the endpoint, and it holds one example request for each kind of request, and for each version of a versioned body.
`bindings/python/tests/consensus/test_remote_signing_api.py` reads each example that matches the schemas through the bindings, and checks that writing it again gives the same document.
Two examples do not spell their fields as the schemas do: the fork info of `AGGREGATION_SLOT`, and the whole deprecated `BLOCK` example, write camel case.
The test checks that the bindings refuse them, and that the first one reads once its fork info takes the spelling of the schema.
The examples name no preset, and five of them fix the size of a bitfield.
The Altair block and the sync committee contribution have the sizes of the minimal preset, and the Electra, Fulu and Gloas aggregates those of the mainnet preset.
The test reads each example under every preset whose sizes it has, and checks the refusal under the other one.
The test also computes the root that the signer signs for each example of a kind before Gloas that carries a root and reads, and compares it with the example's `signingRoot`, under the minimal configuration, whose genesis fork version is that of the examples.
For the Electra and Fulu aggregates, the test also computes that root under the mainnet preset with its own merkleization.
The test also reads the examples of the five kinds that Gloas adds, which carry no signing root.
It computes the roots of the payload attestation, the preferences and the authentication with its own merkleization, and records those of the bid and the envelope, which are progressive containers.
Finally, it runs the sign endpoint on each example that reads, with a fixed secret key, and checks each signature with `py_ecc`.
