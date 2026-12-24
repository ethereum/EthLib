"""Each public module of the package lists its public names in `__all__`, and only names it has."""

import ast
import importlib
import pkgutil
from collections.abc import Iterator
from pathlib import Path

import pytest

import ethlib


def _public_modules() -> list[str]:
    """The dotted names of the modules of the package, except those with a private part."""
    names = [ethlib.__name__]
    for info in pkgutil.walk_packages(ethlib.__path__, prefix=f"{ethlib.__name__}."):
        if not any(part.startswith("_") for part in info.name.split(".")):
            names.append(info.name)
    return names


def _statements(body: list[ast.stmt]) -> Iterator[ast.stmt]:
    """The top-level statements of a module, with those of each top-level `if` and `else`."""
    for statement in body:
        if isinstance(statement, ast.If):
            yield from _statements(statement.body)
            yield from _statements(statement.orelse)
        else:
            yield statement


def _source(name: str) -> ast.Module:
    """The syntax tree of the source of a module."""
    path = importlib.import_module(name).__file__
    assert path is not None
    return ast.parse(Path(path).read_text())


def _bound_names(statement: ast.stmt) -> list[str]:
    """The names that a top-level statement defines, or re-exports with `import X as X`."""
    match statement:
        case ast.FunctionDef(name=name) | ast.AsyncFunctionDef(name=name) | ast.ClassDef(name=name):
            return [name]
        case ast.Assign(targets=targets):
            return [_target_name(target) for target in targets]
        case ast.AnnAssign(target=ast.Name(id=name)):
            return [name]
        case ast.ImportFrom(names=aliases):
            return [alias.name for alias in aliases if alias.asname == alias.name]
        case _:
            return []


def _target_name(target: ast.expr) -> str:
    """The name that a top-level assignment binds; a module binds one name per assignment."""
    if not isinstance(target, ast.Name):
        raise TypeError(f"expected one name per top-level assignment, got {ast.unparse(target)}")
    return target.id


def _defined_names(name: str) -> set[str]:
    """The public names that the source of a module defines or re-exports."""
    names = set()
    for statement in _statements(_source(name).body):
        names.update(n for n in _bound_names(statement) if not n.startswith("_"))
    return names


def _submodules(name: str) -> set[str]:
    """The public direct submodules of a package, imported or not."""
    module = importlib.import_module(name)
    if not hasattr(module, "__path__"):
        return set()
    return {
        info.name for info in pkgutil.iter_modules(module.__path__) if not info.name.startswith("_")
    }


def _is_final(annotation: ast.expr) -> bool:
    """Whether an annotation is `Final` or `Final[T]`."""
    if isinstance(annotation, ast.Subscript):
        annotation = annotation.value
    return isinstance(annotation, ast.Name) and annotation.id == "Final"


@pytest.mark.parametrize("name", _public_modules())
def test_every_public_name_is_exported(name: str) -> None:
    """A public name that the module defines or re-exports, or a submodule, is in `__all__`."""
    exported = set(importlib.import_module(name).__all__)
    assert _defined_names(name) | _submodules(name) <= exported


@pytest.mark.parametrize("name", _public_modules())
def test_every_export_exists(name: str) -> None:
    """Each name of the `__all__` of the module is an attribute or a submodule of it."""
    module = importlib.import_module(name)
    missing = [
        export
        for export in module.__all__
        if not hasattr(module, export) and export not in _submodules(name)
    ]
    assert missing == []


@pytest.mark.parametrize("name", _public_modules())
def test_every_constant_is_final(name: str) -> None:
    """Each public upper-case name that the module assigns is annotated `Final`."""
    unannotated = []
    for statement in _statements(_source(name).body):
        match statement:
            case ast.Assign(targets=targets):
                unannotated += [
                    constant for constant in map(_target_name, targets) if constant.isupper()
                ]
            case ast.AnnAssign(target=ast.Name(id=constant), annotation=annotation):
                if constant.isupper() and not _is_final(annotation):
                    unannotated.append(constant)
            case _:
                # The test checks plain and annotated assignments only.
                pass
    assert [constant for constant in unannotated if not constant.startswith("_")] == []
