"""Tests for EIP-8526 SHAKE256/320 SSZ roots, indices, and 40-byte Merkle proofs."""

# Vectors A through G match the EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937).

import hashlib

from ethlib.errors import SszError
from ethlib.serialization.ssz import eip8526
from raising import raises


def _shake320(data: bytes) -> bytes:
    """Reference SHAKE256 with 40-byte (320-bit) output."""
    return hashlib.shake_256(data).digest(40)


def _mix_in(root: bytes, word_le_int: int) -> bytes:
    """Mix a 40-byte little-endian count or selector word into a 40-byte root."""
    return _shake320(root + word_le_int.to_bytes(40, "little"))


# ---- EIP-8526 SHAKE256/320 draft test cases A..G (ethereum/EIPs#12937) --


def test_published_vector_a_vector_uint64_6() -> None:
    """Draft vector A: Vector[uint64, 6] packs 5 elements into chunk 0 and 1 into chunk 1."""
    ty = {"vector": [{"uint": 8}, 6]}
    val = {"seq": [{"uint": i} for i in [1, 2, 3, 4, 5, 6]]}

    chunk_0 = bytes.fromhex(
        "01000000000000000200000000000000030000000000000004000000000000000500000000000000"
    )
    chunk_1 = bytes.fromhex(
        "06000000000000000000000000000000000000000000000000000000000000000000000000000000"
    )
    expected_root = bytes.fromhex(
        "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"
    )

    root = eip8526.hash_tree_root(ty, val)
    assert root == expected_root
    assert eip8526.merkleize_chunks([chunk_0, chunk_1]) == expected_root
    assert eip8526.get_generalized_index(ty, 0) == 2
    assert eip8526.get_generalized_index(ty, 4) == 2
    assert eip8526.get_generalized_index(ty, 5) == 3

    branch_2 = eip8526.compute_merkle_proof(ty, val, 2)
    assert branch_2 == [chunk_1]
    assert eip8526.verify_merkle_proof(chunk_0, branch_2, 2, expected_root)
    branch_3 = eip8526.compute_merkle_proof(ty, val, 3)
    assert branch_3 == [chunk_0]
    assert eip8526.verify_merkle_proof(chunk_1, branch_3, 3, expected_root)


def test_published_vector_b_vector_uint128_5() -> None:
    """Draft vector B: Vector[uint128, 5] packs 2 elements per 40-byte chunk (8B tail zero)."""
    ty = {"vector": [{"uint": 16}, 5]}
    val = {"seq": [{"uint": i} for i in [1, 2, 3, 4, 5]]}

    chunk_0 = bytes.fromhex(
        "01000000000000000000000000000000020000000000000000000000000000000000000000000000"
    )
    chunk_1 = bytes.fromhex(
        "03000000000000000000000000000000040000000000000000000000000000000000000000000000"
    )
    chunk_2 = bytes.fromhex(
        "05000000000000000000000000000000000000000000000000000000000000000000000000000000"
    )
    left = bytes.fromhex(
        "60db0ac6a32324a255268ade9b31709f6bcd38d7503e7309c88c50b34cbdeab67a1a3c838161c018"
    )
    right = bytes.fromhex(
        "a58d71c48309f90ac937faf3d1092a2b9d9ce3f010bddd10d65d3df5156fc7baa2f4fc36f00e707b"
    )
    expected_root = bytes.fromhex(
        "4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd"
    )

    assert eip8526.hash_tree_root(ty, val) == expected_root
    assert eip8526.merkleize_chunks([chunk_0, chunk_1, chunk_2]) == expected_root
    assert eip8526.get_generalized_index(ty, 0) == 4
    assert eip8526.get_generalized_index(ty, 1) == 4
    assert eip8526.get_generalized_index(ty, 2) == 5
    assert eip8526.get_generalized_index(ty, 4) == 6

    assert eip8526.compute_merkle_proof(ty, val, 4) == [chunk_1, right]
    assert eip8526.compute_merkle_proof(ty, val, 6) == [bytes(40), left]
    assert eip8526.verify_merkle_proof(chunk_0, [chunk_1, right], 4, expected_root)
    assert eip8526.verify_merkle_proof(chunk_2, [bytes(40), left], 6, expected_root)


def test_published_vector_c_bitvector_577() -> None:
    """Draft vector C: Bitvector[577] packs 320 bits per 40-byte chunk."""
    ty = {"bitvector": 577}
    val = {"bits": [i in (0, 256, 320) for i in range(577)]}

    chunk_0 = bytes.fromhex(
        "01000000000000000000000000000000000000000000000000000000000000000100000000000000"
    )
    chunk_1 = bytes.fromhex(
        "01000000000000000000000000000000000000000000000000000000000000000000000000000000"
    )
    expected_root = bytes.fromhex(
        "1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919"
    )

    assert eip8526.hash_tree_root(ty, val) == expected_root
    assert eip8526.get_generalized_index(ty, 0) == 2
    assert eip8526.get_generalized_index(ty, 319) == 2
    assert eip8526.get_generalized_index(ty, 320) == 3
    assert eip8526.compute_merkle_proof(ty, val, 2) == [chunk_1]
    assert eip8526.verify_merkle_proof(chunk_0, [chunk_1], 2, expected_root)


def test_published_vector_d_list_bytevector_80() -> None:
    """Draft vector D: List[ByteVector[80], 4], both one-element and empty."""
    ty = {"list": [{"byte_vector": 80}, 4]}

    d_one = {"seq": [{"bytes": bytes(range(80))}]}
    elem_root = bytes.fromhex(
        "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9"
    )
    node_4 = bytes.fromhex(
        "f652ab994c9707224ffec7020c9e36c0045e0df76907bbafe60a1602759044128fa916a05fbbed0b"
    )
    node_5 = bytes.fromhex(
        "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399"
    )
    data_root_one = bytes.fromhex(
        "eed27b52faed7a274e6499f63a0f641376832ebfdf7e85edde0c591fc28336d9b553aae9f2be4022"
    )
    expected_one = bytes.fromhex(
        "e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f"
    )
    assert eip8526.hash_tree_root(ty, d_one) == expected_one
    assert eip8526.get_generalized_index(ty, 0) == 8
    assert eip8526.get_generalized_index(ty, "__len__") == 3
    branch_8 = eip8526.compute_merkle_proof(ty, d_one, 8)
    assert branch_8 == [bytes(40), node_5, (1).to_bytes(40, "little")]
    assert eip8526.verify_merkle_proof(elem_root, branch_8, 8, expected_one)
    assert eip8526.verify_merkle_proof(
        node_4, [node_5, (1).to_bytes(40, "little")], 4, expected_one
    )
    assert eip8526.verify_merkle_proof(data_root_one, [(1).to_bytes(40, "little")], 2, expected_one)

    d_empty = {"seq": []}
    data_root_empty = bytes.fromhex(
        "4b60482917ba589454090488e0b7246f1b559a69449c96b77fb7fec6159b17b5c4a785d238c5d69a"
    )
    expected_empty = bytes.fromhex(
        "5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749"
    )
    assert eip8526.hash_tree_root(ty, d_empty) == expected_empty
    assert eip8526.verify_merkle_proof(
        data_root_empty, [(0).to_bytes(40, "little")], 2, expected_empty
    )


def test_published_vectors_e_f_g() -> None:
    """Draft vectors E (Container), F (List[uint64, 9]), and G (basic uint64)."""
    ty_e = {"container": [["x", {"uint": 8}]]}
    val_e = {"seq": [{"uint": 1}]}
    expected_e = bytes.fromhex(
        "01000000000000000000000000000000000000000000000000000000000000000000000000000000"
    )
    assert eip8526.hash_tree_root(ty_e, val_e) == expected_e

    # Depth-0 branch and singleton multiproof at root index 1 succeed.
    assert eip8526.get_generalized_index(ty_e, "x") == 1
    assert eip8526.compute_merkle_proof(ty_e, val_e, 1) == []
    assert eip8526.verify_merkle_proof(expected_e, [], 1, expected_e)
    assert eip8526.compute_merkle_multiproof(ty_e, val_e, [1]) == []
    assert eip8526.verify_merkle_multiproof([expected_e], [], [1], expected_e)

    ty_f = {"list": [{"uint": 8}, 9]}
    val_f = {"seq": [{"uint": i} for i in [1, 2, 3, 4, 5, 6]]}
    data_root_f = bytes.fromhex(
        "e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf"
    )
    expected_f = bytes.fromhex(
        "3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930"
    )
    assert eip8526.hash_tree_root(ty_f, val_f) == expected_f
    assert eip8526.get_generalized_index(ty_f, 0) == 4
    assert eip8526.get_generalized_index(ty_f, 5) == 5
    assert eip8526.verify_merkle_proof(data_root_f, [(6).to_bytes(40, "little")], 2, expected_f)

    ty_g = {"uint": 8}
    val_g = {"uint": 1}
    assert eip8526.hash_tree_root_tagged(ty_g, val_g, "shake256_320") == expected_e
    expected_g_sha256 = bytes.fromhex(
        "0100000000000000000000000000000000000000000000000000000000000000"
    )
    assert eip8526.hash_tree_root_tagged(ty_g, val_g, None) == expected_g_sha256
    assert eip8526.hash_tree_root_tagged(ty_g, val_g, "sha256") == expected_g_sha256


# ---- Default hash, homogeneity, and tagged-type validation --------------


def test_unannotated_composite_defaults_to_sha256_and_mixed_rejected() -> None:
    """Omitting hash on any composite selects SHA-256; mixed-hash nesting is rejected."""
    # Unannotated ByteVector[1] produces a 32-byte SHA-256 root.
    unannotated = eip8526.hash_tree_root_tagged({"byte_vector": 1}, {"bytes": b"\x42"})
    assert len(unannotated) == 32
    assert unannotated == b"\x42" + bytes(31)

    # Draft illegal #1: List[ByteVector(hash=shake256_320)[80], 4] (omitted outer hash = sha256).
    illegal_1 = {"list": [{"byte_vector": {"hash": "shake256_320", "body": 80}}, 4]}
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.badDeclaration"):
        eip8526.hash_tree_root_tagged(illegal_1, {"seq": []})

    # Draft illegal #2: List(hash=shake256_320)[ByteVector[80], 4] (omitted inner hash = sha256).
    illegal_2 = {
        "list": {
            "hash": "shake256_320",
            "body": [{"byte_vector": 80}, 4],
        }
    }
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.badDeclaration"):
        eip8526.hash_tree_root_tagged(illegal_2, {"seq": []})

    # Overriding a shake256_320 composite with sha256 is rejected.
    valid_list = {"list": {"hash": "shake256_320", "body": [{"uint": 8}, 9]}}
    with raises(SszError, "value rejected: EthLib.Serialization.Ssz.Err.badDeclaration"):
        eip8526.hash_tree_root_tagged(valid_list, {"seq": []}, "sha256")

    # Duplicate field names in tagged containers are rejected.
    dup_container = {
        "container": {
            "hash": "shake256_320",
            "body": [["x", "bool"], ["x", "bool"]],
        }
    }
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.badDeclaration"):
        eip8526.hash_tree_root_tagged(dup_container, {"seq": [{"bool": False}, {"bool": True}]})

    # CompatibleUnion containing an ordinary Union option is valid and roots cleanly.
    cu_with_union = {
        "compatible_union": {
            "hash": "shake256_320",
            "body": [[1, {"union": {"hash": "shake256_320", "body": [None, "bool"]}}]],
        }
    }
    val_cu_u = {"union": [1, {"union": [1, {"bool": True}]}]}
    inner_u = _mix_in(b"\x01" + bytes(39), 1)
    assert eip8526.hash_tree_root_tagged(cu_with_union, val_cu_u) == _mix_in(inner_u, 1)

    # The {"byte": None} alias works inside tagged descriptors, and extra wrapper keys fail.
    vec_byte = {"vector": {"hash": "shake256_320", "body": [{"byte": None}, 2]}}
    assert eip8526.hash_tree_root_tagged(
        vec_byte, {"seq": [{"uint": 1}, {"uint": 2}]}
    ) == b"\x01\x02" + bytes(38)
    bad_wrapper = {"byte_vector": {"hash": "shake256_320", "body": 1, "extra": 9}}
    with raises(
        SszError,
        'type: tagged composite dict accepts only "hash" and "body" keys',
    ):
        eip8526.hash_tree_root_tagged(bad_wrapper, {"bytes": b"\x01"})


# ---- Extended coverage vectors X01 through X14 --------------------------


def test_extended_vectors_x01_to_x14() -> None:
    """Extended EIP-8526 vectors covering basic, composite, progressive, and union SSZ types."""
    # X01: bool(True)
    assert eip8526.hash_tree_root("bool", {"bool": True}) == b"\x01" + bytes(39)

    # X02: ByteList[80] with 41 bytes
    raw41 = bytes(range(1, 42))
    c0, c1 = raw41[:40], raw41[40:] + bytes(39)
    assert eip8526.hash_tree_root({"byte_list": 80}, {"bytes": raw41}) == _mix_in(
        _shake320(c0 + c1), 41
    )

    # X03: Vector[uint16, 21]
    xs21 = list(range(1, 22))
    c0 = b"".join(x.to_bytes(2, "little") for x in xs21[:20])
    c1 = (21).to_bytes(2, "little") + bytes(38)
    assert eip8526.hash_tree_root(
        {"vector": [{"uint": 2}, 21]}, {"seq": [{"uint": x} for x in xs21]}
    ) == _shake320(c0 + c1)

    # X04: Vector[uint32, 11]
    xs11 = list(range(1, 12))
    c0 = b"".join(x.to_bytes(4, "little") for x in xs11[:10])
    c1 = (11).to_bytes(4, "little") + bytes(36)
    assert eip8526.hash_tree_root(
        {"vector": [{"uint": 4}, 11]}, {"seq": [{"uint": x} for x in xs11]}
    ) == _shake320(c0 + c1)

    # X05: Vector[uint256, 2]
    u256_c0 = (1).to_bytes(32, "little") + bytes(8)
    u256_c1 = (2).to_bytes(32, "little") + bytes(8)
    assert eip8526.hash_tree_root(
        {"vector": [{"uint": 32}, 2]}, {"seq": [{"uint": 1}, {"uint": 2}]}
    ) == _shake320(u256_c0 + u256_c1)

    # X06: Bitlist[641] with 321 bits set at 0 and 320
    bits321 = [i in (0, 320) for i in range(321)]
    b0 = b"\x01" + bytes(39)
    b1 = b"\x01" + bytes(39)
    z0 = bytes(40)
    z1 = _shake320(z0 + z0)
    assert eip8526.hash_tree_root({"bitlist": 641}, {"bits": bits321}) == _mix_in(
        _shake320(_shake320(b0 + b1) + z1), 321
    )

    # X07: ProgressiveBitlist with 321 bits set at 0 and 320
    prog_right = _shake320(_shake320(_shake320(b1 + z0) + z1) + z0)
    assert eip8526.hash_tree_root({"progressive_bitlist": None}, {"bits": bits321}) == _mix_in(
        _shake320(b0 + prog_right), 321
    )

    # X08: ProgressiveContainer([True, False, True], [a: uint64, b: uint64])
    pc_ty = {
        "progressive_container": [
            [True, False, True],
            [["a", {"uint": 8}], ["b", {"uint": 8}]],
        ]
    }
    pc_val = {"seq": [{"uint": 7}, {"uint": 9}]}
    fa = (7).to_bytes(8, "little") + bytes(32)
    fb = (9).to_bytes(8, "little") + bytes(32)
    pc_inner = _shake320(_shake320(_shake320(z0 + fb) + z1) + z0)
    pc_data = _shake320(fa + pc_inner)
    active_word = b"\x05" + bytes(39)
    assert eip8526.hash_tree_root(pc_ty, pc_val) == _shake320(pc_data + active_word)

    # X09: CompatibleUnion of two EIP-8016 compatible ProgressiveContainers
    cu_ty = {
        "compatible_union": [
            [1, {"progressive_container": [[True], [["a", {"uint": 8}]]]}],
            [
                2,
                {
                    "progressive_container": [
                        [True, True],
                        [["a", {"uint": 8}], ["b", {"uint": 8}]],
                    ]
                },
            ],
        ]
    }
    cu_val = {"union": [2, {"seq": [{"uint": 7}, {"uint": 9}]}]}
    cu_opt2_inner = _shake320(_shake320(_shake320(fb + z0) + z1) + z0)
    cu_opt2_root = _shake320(_shake320(fa + cu_opt2_inner) + (b"\x03" + bytes(39)))
    assert eip8526.hash_tree_root(cu_ty, cu_val) == _mix_in(cu_opt2_root, 2)

    # X10: Ordinary Union[None, uint16] with selector 0 (None) and selector 1 (0x0102)
    u_ty = {"union": {"hash": "shake256_320", "body": [None, {"uint": 2}]}}
    assert eip8526.hash_tree_root_tagged(u_ty, {"union": [0, {"seq": []}]}) == _mix_in(z0, 0)
    assert eip8526.hash_tree_root_tagged(u_ty, {"union": [1, {"uint": 0x0102}]}) == _mix_in(
        (0x0102).to_bytes(2, "little") + bytes(38), 1
    )

    # X11: ProgressiveList[uint128] with 5 elements
    pl_ty = {"progressive_list": [{"uint": 16}, None]}
    pl_val = {"seq": [{"uint": i} for i in [1, 2, 3, 4, 5]]}
    u0 = (1).to_bytes(16, "little") + (2).to_bytes(16, "little") + bytes(8)
    u1 = (3).to_bytes(16, "little") + (4).to_bytes(16, "little") + bytes(8)
    u2 = (5).to_bytes(16, "little") + bytes(24)
    pl_right = _shake320(_shake320(_shake320(u1 + u2) + z1) + z0)
    assert eip8526.hash_tree_root(pl_ty, pl_val) == _mix_in(_shake320(u0 + pl_right), 5)

    # X12: ByteVector[40] exact single chunk
    b40 = bytes(range(40))
    assert eip8526.hash_tree_root({"byte_vector": 40}, {"bytes": b40}) == b40

    # X13: ByteVector[41] crosses 40-byte boundary
    b41 = bytes(range(41))
    assert eip8526.hash_tree_root({"byte_vector": 41}, {"bytes": b41}) == _shake320(
        b41[:40] + b41[40:] + bytes(39)
    )

    # X14: Empty List[uint128, 5] mixed with 0
    empty_l = {"list": [{"uint": 16}, 5]}
    z2 = _shake320(z1 + z1)
    assert eip8526.hash_tree_root(empty_l, {"seq": []}) == _mix_in(z2, 0)


# ---- Path resolution, typed selector verification, and proofs -----------


def test_container_numeric_field_name_consistency() -> None:
    """Numeric path steps on containers resolve by field name, matching string steps."""
    ct = {"container": [["x", {"uint": 8}], ["0", {"uint": 2}]]}
    assert eip8526.get_generalized_index(ct, 0) == eip8526.get_generalized_index(ct, "0") == 3

    pc = {
        "progressive_container": [
            [True, False, True],
            [["x", {"uint": 8}], ["0", {"uint": 2}]],
        ]
    }
    assert eip8526.get_generalized_index(pc, 0) == eip8526.get_generalized_index(pc, "0")


def test_verify_path_unions_and_empty_list_slot() -> None:
    """Typed path verification authenticates ordinary Union selectors and list slots."""
    z0 = bytes(40)

    # Ordinary Union[None, uint16]: selector 0 (None) vs selector 1.
    u_none = {"union": {"hash": "shake256_320", "body": [None, {"uint": 2}]}}
    root_none = eip8526.hash_tree_root_tagged(u_none, {"union": [0, {"seq": []}]})
    assert eip8526.verify_path(u_none, [0], z0, [(0).to_bytes(40, "little")], root_none)
    # Selector mismatch: claiming option 1 against a selector-0 root fails.
    assert not eip8526.verify_path(u_none, [1], z0, [(0).to_bytes(40, "little")], root_none)

    # Ordinary Union[uint16, uint64]: selector 0 with a real first option.
    u_real = {"union": {"hash": "shake256_320", "body": [{"uint": 2}, {"uint": 8}]}}
    leaf_u16 = (42).to_bytes(2, "little") + bytes(38)
    root_real = eip8526.hash_tree_root_tagged(u_real, {"union": [0, {"uint": 42}]})
    assert eip8526.verify_path(u_real, [0], leaf_u16, [(0).to_bytes(40, "little")], root_real)
    assert not eip8526.verify_path(u_real, [1], leaf_u16, [(0).to_bytes(40, "little")], root_real)

    # Empty list position-0 proof authenticates the zero chunk at slot 0 (not membership).
    empty_list = {"list": {"hash": "shake256_320", "body": [{"uint": 1}, 40]}}
    root_empty = eip8526.hash_tree_root({"list": [{"uint": 1}, 40]}, {"seq": []})
    assert eip8526.verify_path(empty_list, [0], z0, [(0).to_bytes(40, "little")], root_empty)


def test_multiproof_round_trip_nonexistent_and_tamper() -> None:
    """40-byte multiproof validates claimed indices, verifies, and rejects tampering."""
    ty = {"vector": [{"uint": 16}, 5]}
    val = {"seq": [{"uint": i} for i in [1, 2, 3, 4, 5]]}
    root = eip8526.hash_tree_root(ty, val)

    chunk_0 = (1).to_bytes(16, "little") + (2).to_bytes(16, "little") + bytes(8)
    chunk_2 = (5).to_bytes(16, "little") + bytes(24)

    proof = eip8526.compute_merkle_multiproof(ty, val, [4, 6])
    assert all(len(node) == 40 for node in proof)
    assert eip8526.verify_merkle_multiproof([chunk_0, chunk_2], proof, [4, 6], root)

    # Tampered leaf or root fails verification.
    bad_leaf = bytes([chunk_0[0] ^ 1]) + chunk_0[1:]
    assert not eip8526.verify_merkle_multiproof([bad_leaf, chunk_2], proof, [4, 6], root)
    bad_root = bytes([root[0] ^ 1]) + root[1:]
    assert not eip8526.verify_merkle_multiproof([chunk_0, chunk_2], proof, [4, 6], bad_root)

    # Claiming nonexistent child indices below a single-leaf ByteVector[40] is rejected.
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.pathIntoPacked"):
        eip8526.compute_merkle_multiproof({"byte_vector": 40}, {"bytes": bytes(40)}, [2, 3])


def test_bad_width_nodes_and_roots_rejected() -> None:
    """Non-40-byte chunks, leaves, helpers, and expected roots are all rejected before hashing."""
    valid_40 = bytes(40)
    bad_32 = bytes(32)
    bad_41 = bytes(41)

    with raises(SszError, "chunks rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.merkleize_chunks([bad_32])
    with raises(SszError, "chunks rejected: EthLib.Serialization.Ssz.Err.scope 40 41"):
        eip8526.merkleize_chunks([bad_41])

    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_proof(bad_32, [valid_40], 2, valid_40)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_proof(valid_40, [bad_32], 2, valid_40)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 41"):
        eip8526.verify_merkle_proof(valid_40, [bad_41], 2, valid_40)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_proof(valid_40, [valid_40], 2, bad_32)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 41"):
        eip8526.verify_merkle_proof(valid_40, [valid_40], 2, bad_41)

    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_multiproof([bad_32], [valid_40], [2], valid_40)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_multiproof([valid_40], [bad_32], [2], valid_40)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 32"):
        eip8526.verify_merkle_multiproof([valid_40], [valid_40], [2], bad_32)
    with raises(SszError, "proof rejected: EthLib.Serialization.Ssz.Err.scope 40 41"):
        eip8526.verify_merkle_multiproof([valid_40], [valid_40], [2], bad_41)


def test_eip8016_nested_union_layout_and_alias_parity() -> None:
    """Tagged EIP-8016 compatibility matches base rules on nested unions, layouts, and aliases."""
    # Nested CompatibleUnion options must be compatible across every pair of options.
    nested_cu = {
        "compatible_union": {
            "hash": "shake256_320",
            "body": [
                [1, {"compatible_union": {"hash": "shake256_320", "body": [[1, "bool"]]}}],
                [
                    2,
                    {"compatible_union": {"hash": "shake256_320", "body": [[2, {"uint": 8}]]}},
                ],
            ],
        }
    }
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.unionIncompatible 1 2"):
        eip8526.hash_tree_root_tagged(nested_cu, {"union": [1, {"union": [1, {"bool": True}]}]})

    # ProgressiveContainer options cannot place the same field name at two distinct positions.
    moved_field = {
        "compatible_union": {
            "hash": "shake256_320",
            "body": [
                [
                    1,
                    {
                        "progressive_container": {
                            "hash": "shake256_320",
                            "body": [[True], [["x", "bool"]]],
                        }
                    },
                ],
                [
                    2,
                    {
                        "progressive_container": {
                            "hash": "shake256_320",
                            "body": [[False, True], [["x", "bool"]]],
                        }
                    },
                ],
            ],
        }
    }
    with raises(SszError, "type rejected: EthLib.Serialization.Ssz.Err.unionIncompatible 1 2"):
        eip8526.hash_tree_root_tagged(moved_field, {"union": [1, {"seq": [{"bool": True}]}]})

    # Ordinary Union options using ByteVector[1] vs Vector[byte, 1] aliases are compatible.
    alias_cu = {
        "compatible_union": {
            "hash": "shake256_320",
            "body": [
                [
                    1,
                    {
                        "union": {
                            "hash": "shake256_320",
                            "body": [None, {"byte_vector": {"hash": "shake256_320", "body": 1}}],
                        }
                    },
                ],
                [
                    2,
                    {
                        "union": {
                            "hash": "shake256_320",
                            "body": [
                                None,
                                {
                                    "vector": {
                                        "hash": "shake256_320",
                                        "body": [{"byte": None}, 1],
                                    }
                                },
                            ],
                        }
                    },
                ],
            ],
        }
    }
    root = eip8526.hash_tree_root_tagged(
        alias_cu, {"union": [1, {"union": [1, {"bytes": b"\xab"}]}]}
    )
    assert len(root) == 40

    # ProgressiveList with ordinary-union elements addresses padding slots consistently.
    pl_union = {
        "progressive_list": {
            "hash": "shake256_320",
            "body": [
                {"union": {"hash": "shake256_320", "body": [None, {"uint": 1}]}},
                2,
            ],
        }
    }
    none_val = {"union": [0, {"seq": []}]}
    pl_root = eip8526.hash_tree_root_tagged(pl_union, {"seq": [none_val, none_val]})
    z0 = bytes(40)
    z1 = hashlib.shake_256(z0 + z0).digest(40)
    len2 = (2).to_bytes(8, "little") + bytes(32)
    # Position 2 is a padding slot in window 1 (gindex 41); siblings are [40, 21, 11, 4, 3].
    assert eip8526.verify_path(pl_union, [2], z0, [z1, z1, z0, z1, len2], pl_root)
