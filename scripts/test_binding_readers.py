"""Tests for the C calls that supply the result checks of the binding generator."""

import unittest

from binding_readers import readers


class Readers(unittest.TestCase):
    def test_direct_calls_and_function_pointer(self):
        self.assertEqual(
            readers("""
                extern lean_object* eth_hash(lean_object*);
                return except_into_pybytes(
                    eth_hash(make_input(data, size)), HASH_ERROR);
                return call_pyvalue_export(eth_convert, args, 2, ERROR);
                return call_pyvalue_export_pq(eth_checked, args, 3, ERROR);
                return except_into_pyitem(eth_item(data));
                return except_into_pyvalue(eth_convert(args), ERROR);
                """),
            [
                ("eth_hash", "except_into_pybytes"),
                ("eth_convert", "call_pyvalue_export"),
                ("eth_checked", "call_pyvalue_export_pq"),
                ("eth_item", "except_into_pyitem"),
                ("eth_convert", "except_into_pyvalue"),
            ],
        )

    def test_local_after_cleanup(self):
        self.assertEqual(
            readers("""
                void f() {
                  lean_object* answer = eth_verify(data);
                  PyMem_Free(buffer);
                  if (except_into_flag(answer, ERROR, &ok)) return NULL;
                }
                void g() {
                  lean_object* answer = eth_bytes(data);
                  return except_into_buffer(answer, ERROR, out, len);
                }
                """),
            [("eth_verify", "except_into_flag"), ("eth_bytes", "except_into_buffer")],
        )

    def test_second_reader_cannot_hide_first(self):
        self.assertEqual(
            readers("""
                lean_object* result = eth_number(data);
                if (branch) { return except_into_pybytes(result, ERROR); }
                return except_into_pyint(result, ERROR);
                """),
            [("eth_number", "except_into_pybytes"), ("eth_number", "except_into_pyint")],
        )

    def test_assignment_to_an_outer_variable_cannot_hide_a_later_reader(self):
        self.assertEqual(
            readers("""
                lean_object* result;
                if (special) {
                    result = eth_number(data);
                    if (special == 1) return except_into_pyint(result, ERROR);
                } else return NULL;
                return except_into_pybytes(result, ERROR);
                """),
            [("eth_number", "")],
        )

    def test_comments_and_strings_are_not_calls(self):
        self.assertEqual(
            readers("""
                /* except_into_pybytes(eth_other(data), ERROR) */
                return except_into_pybool(/* skip */ eth_ok("eth_false(x)"), ERROR);
                """),
            [("eth_ok", "except_into_pybool")],
        )

    def test_unclosed_call(self):
        with self.assertRaisesRegex(ValueError, "^unclosed call of eth_hash$"):
            readers("eth_hash(data")

    def test_unrecognised_uses_are_reported(self):
        for source in (
            "return eth_result(arg);",
            "return except_into_pybytes(first, eth_result(arg));",
            "return except_into_pybytes(eth_result(arg) + 1, ERROR);",
            "return call_pyvalue_export(eth_result(arg), args, 1, ERROR);",
            "lean_object* x = eth_result(arg); lean_object* y = x;",
            "void f() { lean_object* x = eth_result(arg); } void g() { except_into_flag(x); }",
            "lean_object* x = eth_result(arg) ? p : q; return except_into_pyint(x, ERROR);",
            "lean_object* x = eth_result(arg), *y = p; return except_into_pyint(x, ERROR);",
            "lean_object* (*fp)(lean_object*) = eth_result; return except_into_pyint(fp(x), E);",
            "return other_caller(eth_result, args, 1, ERROR);",
            "x = eth_result",
        ):
            with self.subTest(source=source):
                self.assertEqual(readers(source), [("eth_result", "")])

    def test_alias_of_a_read_local_is_reported(self):
        self.assertEqual(
            readers("""
                lean_object* r = eth_number(data);
                if (a) return except_into_pyint(r, ERROR);
                lean_object* s = r;
                return except_into_pybytes(s, ERROR);
                """),
            [("eth_number", "except_into_pyint"), ("eth_number", "")],
        )

    def test_other_names_are_not_exports(self):
        self.assertEqual(readers("return except_into_pyint(ethash_x(data), ERROR);"), [])
