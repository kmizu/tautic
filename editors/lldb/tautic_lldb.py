"""Shows Tautic values in LLDB.

    lldb -o "command script import editors/lldb/tautic_lldb.py" build/app

Programs compiled with `tautic compile --backend llvm --debug` give every variable a
typedef named as in the source. The string `taut_debug_types` describes the data types.
The layout of values is in src/main/resources/tautic/llvm/value.c.
"""
import json
import struct

import lldb

NONE = 0x8000000000000001
CTOR, TEXT, BIG, CLOSURE, SHARED, VIEW, ARRAY, DICT, FLOAT = range(1, 10)
EMPTY = 0        # the key of a removed dictionary entry
WIDTH = 120      # characters in a summary
ELEMENTS = 1000  # children of a list
TEXT_LIMIT = 4096
_programs = {}


class Unreadable(Exception):
    """The memory does not hold a value, for example before a variable is set."""


class Program:
    """What the debugged executable says about its types."""

    def __init__(self, target, module, start):
        self.data = json.loads(read_string(target, start))["types"]
        self.typedefs = {t.GetName(): t for t in module.GetTypes(lldb.eTypeClassTypedef)}


def read_string(target, start):
    data = b""
    while b"\0" not in data:
        error, address = lldb.SBError(), lldb.SBAddress(start)
        address.OffsetAddress(len(data))
        # The constant can be close to the end of its section.
        for size in (4096, 64, 1):
            part = target.ReadMemory(address, size, error)
            if part:
                break
        else:
            raise Unreadable()
        data += part
    return data.split(b"\0")[0].decode("utf-8")


def program(target):
    for symbol in target.FindSymbols("taut_debug_types"):
        module, start = symbol.module, symbol.symbol.addr
        key = (str(module.file), module.GetUUIDString(), start.file_addr)
        if key not in _programs:
            _programs[key] = Program(target, module, start)
        return _programs[key]
    return None


def split(text):
    """`Map[String, List[A]]` as its name and arguments. A function has no name."""
    if arrow(text) or not text.endswith("]"):
        return text, []
    name, rest = text[:-1].split("[", 1)
    args, depth, start = [], 0, 0
    for i, c in enumerate(rest):
        if c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
        elif c == "," and depth == 0:
            args.append(rest[start:i].strip())
            start = i + 1
    return name, args + [rest[start:].strip()]


def arrow(text):
    depth = 0
    for i, c in enumerate(text):
        if c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
        elif depth == 0 and text.startswith("=>", i):
            return True
    return False


def fill(text, names):
    """Replaces type parameters by the arguments of a type."""
    out, word = [], ""
    for c in text + "\0":
        if c.isalnum() or c in "_$.'":
            word += c
        else:
            out.append(names.get(word, word))
            word = ""
            out.append(c)
    return "".join(out)[:-1]


class Reader:
    def __init__(self, target, process):
        self.process = process
        self.program = program(target)
        self.types = self.program.data if self.program else {}

    def memory(self, address, size):
        error = lldb.SBError()
        data = self.process.ReadMemory(address, size, error)
        if not error.Success() or data is None or len(data) != size:
            raise Unreadable()
        return data

    def head(self, word):
        if word == 0 or word % 8:
            raise Unreadable()
        kind, _, tag, n = struct.unpack("<BBHI", self.memory(word, 8))
        if not CTOR <= kind <= FLOAT:
            raise Unreadable()
        return kind, tag, n

    def constructor(self, word, kind):
        """The constructor of a value of a data type, with the type and address of each field."""
        name, args = split(kind)
        data = self.types.get(name)
        if data is None:
            return None
        if word & 1:
            tag, base = signed(word) >> 1, None
        else:
            block, tag, _ = self.head(word)
            if block != CTOR:
                return None
            base = word + 8
        if not 0 <= tag < len(data["constructors"]):
            raise Unreadable()
        ctor = data["constructors"][tag]
        names = dict(zip(data["params"], args))
        fields = [] if base is None else [
            (f["name"], fill(f["type"], names), base + 8 * i) for i, f in enumerate(ctor["fields"])]
        return ctor["name"], fields

    def word(self, address):
        return struct.unpack("<Q", self.memory(address, 8))[0]

    def items(self, word, kind, limit):
        """The addresses of the elements of a list, and whether there are more."""
        found, seen = [], set()
        while not word & 1:
            if len(found) == limit or word in seen:
                return found, True
            seen.add(word)
            _, fields = self.constructor(word, kind)
            found.append(fields[0][2])
            word = self.word(fields[1][2])
        return found, False

    def array(self, word, limit):
        """The addresses of the elements of an array, and whether there are more."""
        size = self.word(word + 8)
        return [word + 24 + 8 * i for i in range(min(size, limit))], size > limit

    def entries(self, word, limit, numbers):
        """The key and the address of the value of each entry of a dictionary, and whether there are more."""
        used, start = self.word(word + 16), self.word(word + 40)
        found = []
        for i in range(used):
            key = self.word(start + 24 * i)
            if key == EMPTY:
                continue  # A removed entry.
            if len(found) == limit:
                return found, True
            found.append((self.integer(key) if numbers else self.text(key), start + 24 * i + 8))
        return found, False

    def natural(self, word):
        """`BigUInt` is a number, or a chain of successors around one."""
        count = 0
        while not word & 1:
            kind, _, _ = self.head(word)
            if kind != CTOR or count > 100000:
                raise Unreadable()
            word = self.word(word + 8)
            count += 1
        return count + (word >> 1)

    def text(self, word):
        kind, _, _ = self.head(word)
        if kind not in (TEXT, VIEW):
            raise Unreadable()
        size = self.word(word + 8)
        start = word + 16 if kind == TEXT else self.word(word + 24)
        data = self.memory(start, min(size, TEXT_LIMIT)) if size else b""
        return json.dumps(data.decode("utf-8", "replace"), ensure_ascii=False) + ("…" if size > TEXT_LIMIT else "")

    def raw(self, word, width):
        """Bytes are stored like a text. They are shown in hexadecimal, as in `Bytes[68 69]`."""
        kind, _, _ = self.head(word)
        if kind not in (TEXT, VIEW):
            raise Unreadable()
        size = self.word(word + 8)
        start = word + 16 if kind == TEXT else self.word(word + 24)
        count = min(size, max(width - 7, 3) // 3)
        data = self.memory(start, count) if count else b""
        return "Bytes[" + data.hex(" ") + (" …" if size > count else "") + "]"

    def integer(self, word):
        if word & 1:
            return str(signed(word) >> 1)
        kind, tag, n = self.head(word)
        if kind != BIG or n > 100000:
            raise Unreadable()
        return str(int.from_bytes(self.memory(word + 8, 4 * n), "little") * (-1 if tag else 1))

    def real(self, word):
        """A word holds the bits of the number rotated by three places, with one bit replaced by the mark of a word."""
        if word & 1:
            word ^= word >> 1 & 1
            bits = word >> 3 | word << 61 & (1 << 64) - 1
        elif self.head(word)[0] == FLOAT:
            bits = self.word(word + 8)
        else:
            raise Unreadable()
        return repr(struct.unpack("<d", struct.pack("<Q", bits))[0])

    def show(self, word, kind, width=WIDTH, depth=4):
        if word == NONE:
            return "<moved or not set>"
        name, args = split(kind)
        if arrow(kind):
            return "<function>"
        if name == "BigInt":
            return self.integer(word)
        if name == "Float64":
            return self.real(word)
        if name == "String":
            return self.text(word)
        if name == "Bytes" and not word & 1 and self.head(word)[0] != CTOR:
            return self.raw(word, width)
        if name == "BigUInt":
            return str(self.natural(word))
        if name == "Unit":
            return "()"
        if name == "Bool" and word & 1 and word >> 1 < 2:
            return self.constructor(word, kind)[0].lower() if name in self.types else ("false", "true")[word >> 1]
        if not word & 1 and self.head(word)[0] == SHARED:
            return "Rc(" + self.show(self.word(word + 8), args[0] if args else "?", width - 4, depth) + ")"
        block = None if word & 1 else self.head(word)[0]
        if block == ARRAY:
            found, more = self.array(word, 100)
            return self.join("Array[", [(None, args[0] if args else "?", a) for a in found], "]", more, width, depth)
        if block == DICT:
            found, more = self.entries(word, 100, name == "IntDict")
            return self.join(("IntDict(" if name == "IntDict" else "Dict("), [(key, args[0] if args else "?", a) for key, a in found], ")", more, width, depth, True)
        if name == "List" and name in self.types:
            found, more = self.items(word, kind, 100)
            return self.join("[", [(None, args[0], a) for a in found], "]", more, width, depth)
        value = self.constructor(word, kind)
        if value is None:
            return self.unknown(word)
        ctor, fields = value
        return self.join(ctor + "(", fields, ")", False, width, depth) if fields else ctor

    def unknown(self, word):
        """A value whose type is not known. Only the kind of its block says something."""
        if word & 1:
            return str(signed(word) >> 1)
        kind, tag, n = self.head(word)
        if kind in (TEXT, VIEW):
            return self.text(word)
        if kind == BIG:
            return self.integer(word)
        if kind == FLOAT:
            return self.real(word)
        return "<function>" if kind == CLOSURE else "<value>"

    def join(self, start, parts, end, more, width, depth, named=False):
        if parts and depth == 0:
            return start + "…" + end
        shown, room = [], width - len(start) - len(end)
        for key, kind, address in parts:
            if room <= 0:
                more = True
                break
            value = self.show(self.word(address), kind, room, depth - 1)
            shown.append(key + ": " + value if named else value)
            room -= len(shown[-1]) + 2
        return start + ", ".join(shown + (["…"] if more else [])) + end


def signed(word):
    return word - (1 << 64) if word >> 63 else word


def word_of(value):
    error = lldb.SBError()
    word = value.GetNonSyntheticValue().GetData().GetUnsignedInt64(error, 0)
    if not error.Success():
        raise Unreadable()
    return word


def reader(value):
    return Reader(value.GetTarget(), value.GetProcess())


def summary(value, _):
    try:
        return reader(value).show(word_of(value), value.GetTypeName())
    except Unreadable:
        return "<not set>"


class Children:
    """The fields of a constructor, or the elements of a list, an array or a dictionary."""

    def __init__(self, value, _):
        self.value = value
        self.parts = []
        self.program = None

    def update(self):
        self.parts = []
        kind = self.value.GetTypeName()
        try:
            word = word_of(self.value)
            read = reader(self.value)
            self.program = read.program
            name, args = split(kind)
            if word == NONE or arrow(kind) or name in ("BigInt", "String", "BigUInt", "Unit", "Bool"):
                pass
            elif not word & 1 and read.head(word)[0] == SHARED:
                self.parts = [("value", args[0] if args else "?", word + 8)]
            elif not word & 1 and read.head(word)[0] == ARRAY:
                found, _ = read.array(word, ELEMENTS)
                self.parts = [("[%d]" % i, args[0] if args else "?", a) for i, a in enumerate(found)]
            elif not word & 1 and read.head(word)[0] == DICT:
                found, _ = read.entries(word, ELEMENTS, name == "IntDict")
                self.parts = [("[%s]" % key, args[0] if args else "?", a) for key, a in found]
            elif name == "List" and name in read.types:
                found, _ = read.items(word, kind, ELEMENTS)
                self.parts = [("[%d]" % i, args[0], a) for i, a in enumerate(found)]
            else:
                found = read.constructor(word, kind)
                self.parts = found[1] if found else []
        except Unreadable:
            pass
        return False

    def has_children(self):
        return bool(self.parts)

    def num_children(self):
        return len(self.parts)

    def get_child_index(self, name):
        return next((i for i, p in enumerate(self.parts) if p[0] == name), -1)

    def get_child_at_index(self, index):
        if not 0 <= index < len(self.parts):
            return None
        name, kind, address = self.parts[index]
        types = self.program.typedefs
        known = types.get(kind) or types.get("?")
        return self.value.CreateValueFromAddress(name, address, known) if known else None


def is_tautic(kind, _):
    """Whether a type comes from a Tautic program and not from C code beside it."""
    known = program(lldb.debugger.GetSelectedTarget()) if kind.IsTypedefType() else None
    return bool(known and kind.GetName() in known.typedefs)


def __lldb_init_module(debugger, _):
    for command in (
        "type summary add --python-function {0}.summary --recognizer-function {0}.is_tautic",
        "type synthetic add --python-class {0}.Children --recognizer-function {0}.is_tautic",
    ):
        debugger.HandleCommand(command.format(__name__) + " -w tautic")
    debugger.HandleCommand("type category enable tautic")
