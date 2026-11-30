"""A check that a value the extension returns has the type that the stub states."""

from types import NoneType, UnionType
from typing import Literal, Union, get_args, get_origin, get_type_hints, is_typeddict


def conforms(value: object, annotation: object) -> bool:
    """Whether a value has a type: a record, a union, a list, a tuple, a literal or a class."""
    origin = get_origin(annotation)
    args = get_args(annotation)
    if is_typeddict(annotation):
        # A record holds exactly its keys, each with a value of its type.
        # Every key is required, as the generator writes every record.
        hints = get_type_hints(annotation)
        return (
            isinstance(value, dict)
            and value.keys() == hints.keys()
            and all(conforms(value[key], hint) for key, hint in hints.items())
        )
    if origin is UnionType or origin is Union:
        return any(conforms(value, arg) for arg in args)
    if origin is Literal:
        # The value 1 and the value True are equal, so the class is compared too.
        return any(type(value) is type(arg) and value == arg for arg in args)
    if origin is list:
        (item,) = args
        return isinstance(value, list) and all(conforms(element, item) for element in value)
    if origin is tuple:
        if len(args) == 2 and args[1] is Ellipsis:
            return isinstance(value, tuple) and all(conforms(element, args[0]) for element in value)
        return (
            isinstance(value, tuple)
            and len(value) == len(args)
            and all(conforms(element, arg) for element, arg in zip(value, args, strict=True))
        )
    if annotation is None or annotation is NoneType:
        return value is None
    if isinstance(annotation, type) and origin is None:
        # A bool is an int in Python, but a type of the stub says which of the two it is.
        return type(value) is annotation
    raise TypeError(f"no rule for the type {annotation!r}")
