#!/usr/bin/env python3
"""The move of fictionet-sdk to its layout of 2026-12-03 (amlalabs/fictionet-sdk-build#231),
run once on 7b499cb1ca and kept here so the move can be read and rerun on an older head.

    python3 move.py <sdk worktree> [<table folder>]

Run on a clean checkout of the candidate. It moves files, renames packages and edits paths;
it changes no Lean statement, proof, definition or declaration name. It stages the result
(`git add -A`) and leaves the commit to the caller. With a table folder it also writes
`paths.tsv` (every tracked file that moves or is deleted), `packages.tsv` (every Lake package:
old folder, old name, new folder, new name) and `crates.tsv` (Cargo renames).

Everything is a rule over paths, so a newer candidate moves the same way. The few edits that
match exact text (xtask's code, the facade) stop the script when the text is not found.
"""
import os
import re
import subprocess
import sys
from collections import defaultdict
from posixpath import dirname, basename, join, normpath, relpath

ROOT = os.path.abspath(sys.argv[1])
TABLES = os.path.abspath(sys.argv[2]) if len(sys.argv) > 2 else None


def die(message):
    sys.exit(f"move.py: {message}")


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], check=True, capture_output=True, text=True).stdout


def read(path):
    with open(join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def write(path, text):
    full = join(ROOT, path)
    os.makedirs(dirname(full), exist_ok=True)
    with open(full, "w", encoding="utf-8") as f:
        f.write(text)


if git("status", "--porcelain"):
    die("the worktree is not clean")
for marker in ("Cargo.toml", "lakefile.lean", "core/Cargo.toml", "rfc"):
    if not os.path.exists(join(ROOT, marker)):
        die(f"{ROOT} is not an unmoved fictionet-sdk tree (no {marker})")

FILES = [f for f in git("ls-files", "-z").split("\0") if f]
FILESET = set(FILES)
DIRS = {dirname(f) for f in FILES}
for f in FILES:
    d = dirname(f)
    while d:
        DIRS.add(d)
        d = dirname(d)


def exists(path):
    return path in FILESET or path in DIRS


# ---------------------------------------------------------------------------
# 1. Where every path goes.

# Folder moves, old -> new. The longest matching prefix wins.
PREFIX = {
    # Shared specs that rfc/ packages import: into rfc/ (rule 2, rfc/ closed). The specs no
    # RFC spec imports (admission, entropy, rtt) stay with core, which the acceptance checker
    # unfolds and never trusts as an RFC spec.
    "core/verification/address-spec": "rfc/addresses",
    "core/verification/byte-stream-spec": "rfc/byte-stream",
    "core/verification/crypto-spec": "rfc/crypto",
    "core/verification/serial-spec": "rfc/serial",
    "core/verification/timers-spec": "rfc/timers",
    "codec/verification/prelude": "rfc/prelude",
    # Lean programs that are neither spec nor proof.
    "core/verification/rfc-acceptance": "tools/lean/acceptance",
    "core/verification/rfc-requirements": "tools/lean/requirements",
    "xtask/lemmas": "tools/lean/lemmas",
    "xtask/review-doc": "tools/lean/review-doc",
    "xtask/Axioms.lean": "tools/lean/axioms/Axioms.lean",
    "xtask/Lake.lean": "tools/lean/axioms/Lake.lean",
    "xtask/mutants/Closure.lean": "tools/lean/mutants/Closure.lean",
    # The stack's consequences belong to the stack.
    "core/verification/stack-consequences": "stack/verification/consequences",
    # base/: what every other crate is made of.
    "core": "base/core",
    "core-examples": "base/core-examples",
    "codec": "base/codec",
    "pz": "base/pz",
    "simd": "base/simd",
    "crypto": "base/crypto",
    "packets": "base/packet-pool",
    # The wire between hosts (owner 2026-12-03: network/ becomes wire/).
    "network": "wire",
    # tools/
    "xtask": "tools/xtask",
    "difftest": "tools/difftest",
    "bench-support": "tools/bench/support",
    "checksum-bench": "tools/bench/checksum",
    # stack-bench and stack-compose fold into stack/ (one crate shape).
    "stack-bench/benches": "stack/benches",
    "stack-compose/tests": "stack/tests",
    "stack-compose/src/lib.rs": "stack/src/compose.rs",
}

# Tracked files that go away. Each is checked below to hold nothing that is lost.
DELETED_PREFIX = [
    "core/verification/verus/",  # models core/src/mem.rs, which no longer exists
    "engines/src/",  # fictionet-engines: one doc comment; engines/* are the crates
]
DELETED = {
    "engines/Cargo.toml",
    "stack-bench/Cargo.toml",  # merged into stack/Cargo.toml
    "stack-bench/src/lib.rs",  # a doc comment naming benches/direct.rs
    "stack-compose/Cargo.toml",  # merged into stack/Cargo.toml
    "core/verification/rfc-form/lakefile.lean",  # one lakefile per layer replaces it
}

# The crates and their Aeneas modules (as xtask names them).
CRATES = {}  # old folder -> crate name without "fictionet-"
for f in FILES:
    if basename(f) == "Cargo.toml" and f != "Cargo.toml":
        m = re.search(r'^name = "fictionet-([^"]+)"', read(f), re.M)
        if m:
            CRATES[dirname(f)] = m.group(1)


def aeneas_module(name):
    return "".join(w[:1].upper() + w[1:] for w in ("fictionet_" + name.replace("-", "_")).split("_"))


# rfc-form, split by layer: by name, then a file that imports another layer's reading goes
# with the layer above (link < ip < udp, tcp).
FORM = "core/verification/rfc-form"
LAYER_ORDER = {"link": 0, "ip": 1, "udp": 2, "tcp": 2}


def form_layer_by_name(stem):
    for prefix, layer in (
        ("RfcFormTcp", "tcp"),
        ("RfcFormUdp", "udp"),
        ("RfcFormLink", "link"),
        ("RfcFormIp", "ip"),
        ("IpHost", "ip"),
        ("RfcFormRouter", "ip"),
    ):
        if stem.startswith(prefix):
            return layer
    return None


IMPORT = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$")


def imports(text):
    out = []
    for line in text.splitlines():
        m = IMPORT.match(line)
        if m:
            out.extend(t for t in m.group(1).split() if not t.startswith("--"))
    return out


FORM_FILES = sorted(f for f in FILES if f.startswith(FORM + "/") and f not in DELETED)
FORM_LAYER = {}
for f in FORM_FILES:
    if not f.endswith(".lean") or "/" in f[len(FORM) + 1 :]:
        die(f"{f}: rfc-form holds only flat .lean files; place this one by hand")
    stem = basename(f)[:-5]
    layer = form_layer_by_name(stem)
    if layer is None:
        die(f"{f}: no layer for this rfc-form file; add its prefix to form_layer_by_name")
    FORM_LAYER[stem] = layer
FORM_IMPORTS = {basename(f)[:-5]: [i for i in imports(read(f)) if i in FORM_LAYER] for f in FORM_FILES}
changed = True
while changed:
    changed = False
    for stem, used in FORM_IMPORTS.items():
        for other in used:
            mine, theirs = FORM_LAYER[stem], FORM_LAYER[other]
            if mine != theirs and LAYER_ORDER[theirs] >= LAYER_ORDER[mine]:
                if LAYER_ORDER[theirs] == LAYER_ORDER[mine]:
                    die(f"{stem} reads both {mine} and {theirs}; it cannot go with one layer")
                FORM_LAYER[stem] = theirs
                changed = True
FORM_LAYERS = sorted(set(FORM_LAYER.values()))


def generated_path(path):
    """The new place of an Aeneas output file, or None."""
    for folder, name in CRATES.items():
        head = folder + "/verification/"
        if path.startswith(head):
            rest = path[len(head) :]
            module = aeneas_module(name)
            if rest == module + ".lean" or rest == module or rest.startswith(module + "/"):
                return map_prefix(folder) + "/verification/generated/" + rest
    return None


def map_prefix(path):
    best = None
    for old in PREFIX:
        if path == old or path.startswith(old + "/"):
            if best is None or len(old) > len(best):
                best = old
    if best is None:
        return path
    return PREFIX[best] + path[len(best) :]


def new_path(path):
    """Where a path of the old tree goes (file or folder), for any path, tracked or not."""
    path = path.rstrip("/")
    if path == FORM:
        return "layers/*/verification/rfc-form"
    if path.startswith(FORM + "/"):
        rest = path[len(FORM) + 1 :]
        stem = rest[:-5] if rest.endswith(".lean") else rest
        layer = FORM_LAYER.get(stem) or form_layer_by_name(stem) or "*"
        return f"layers/{layer}/verification/rfc-form/{rest}"
    m = re.fullmatch(r"scripts/([^/]+)/design\.md", path)
    if m:
        return f"docs/design/{m.group(1)}.md"
    if path in ("stack-bench", "stack-compose"):
        return "stack"
    return generated_path(path) or map_prefix(path)


MOVES = {}  # old file -> new file, or None when deleted
for f in FILES:
    if f in DELETED or any(f.startswith(p) for p in DELETED_PREFIX):
        MOVES[f] = None
        continue
    if f.startswith("scripts/") and not re.fullmatch(r"scripts/[^/]+/design\.md", f):
        die(f"{f}: scripts/ held only design notes; place this file by hand")
    if f.startswith(("stack-bench/", "stack-compose/")) and map_prefix(f) == f:
        die(f"{f}: no place in stack/ for this file; add a rule")
    target = new_path(f)
    if target != f:
        MOVES[f] = target

# What is deleted holds nothing that is lost.
for f in FILES:
    if f.startswith("core/verification/verus/") and f != "core/verification/verus/ledger.rs":
        die(f"{f}: verus/ holds more than ledger.rs")
    if f.startswith("engines/src/") and f != "engines/src/lib.rs":
        die(f"{f}: the fictionet-engines crate holds more than its doc comment")
if re.search(r"^\s*(pub|mod|fn|use|struct|enum|impl|macro_rules)\b", read("engines/src/lib.rs"), re.M):
    die("engines/src/lib.rs holds code; the fictionet-engines crate is not empty")
if not re.fullmatch(r"(\s*//![^\n]*\n)*\s*", read("stack-bench/src/lib.rs")):
    die("stack-bench/src/lib.rs holds more than a doc comment")

NEW_FILES = {MOVES.get(f, f) for f in FILES if MOVES.get(f, f) is not None}
collisions = [f for f in FILES if f not in MOVES and f in {v for v in MOVES.values() if v}]
if collisions or len(NEW_FILES) != len([f for f in FILES if MOVES.get(f, f) is not None]):
    die(f"two files would share a path: {collisions[:10]}")
OLD_OF = {MOVES.get(f, f): f for f in FILES if MOVES.get(f, f) is not None}

# ---------------------------------------------------------------------------
# 2. Package names. Lake: rfc<Proto> for rfc/<proto>; a crate's package is the crate's name in
# camel case (fictionet-layer-tcp: layerTcp), a package inside it adds its folder
# (layerTcpRfcForm); tools<Name> for tools/lean/<name>. Cargo: fictionet-packets becomes
# fictionet-packet-pool. fictionet-network keeps its name: Aeneas names the translation after
# the crate, and 20 proof files cite fictionet_network declarations.

CRATE_RENAMES = {"fictionet-packets": "fictionet-packet-pool"}
LAKE_CRATE_NAME = {"wire": "wire"}  # the Lake package follows the folder


def camel(words, first_lower=True):
    parts = [p for w in words for p in re.split(r"[-/_]", w) if p]
    out = "".join(p[:1].upper() + p[1:] for p in parts)
    return out[:1].lower() + out[1:] if first_lower else out


NEW_CRATES = {map_prefix(folder): name for folder, name in CRATES.items()}


def lake_name(folder):
    if folder == "":
        return "fictionet"
    if folder.startswith("rfc/"):
        return camel(["rfc", folder[4:]])
    if folder.startswith("tools/lean/"):
        return camel(["tools", folder[len("tools/lean/") :]])
    crate, sep, sub = folder.partition("/verification")
    if sep and crate in NEW_CRATES:
        name = LAKE_CRATE_NAME.get(crate) or camel([NEW_CRATES[crate]])
        return name + camel([sub], first_lower=False)
    die(f"{folder}: no Lake package name rule for this folder")


OLD_PACKAGES = {}  # old folder -> old name
for f in FILES:
    if basename(f) == "lakefile.lean" and f != FORM + "/lakefile.lean":
        m = re.search(r"^package\s+(\S+)", read(f), re.M)
        if not m:
            die(f"{f} declares no package")
        OLD_PACKAGES[dirname(f)] = m.group(1)
NEW_PACKAGE_DIRS = {dirname(f) for f in NEW_FILES if basename(f) == "lakefile.lean"}
NEW_PACKAGE_DIRS |= {f"layers/{layer}/verification/rfc-form" for layer in FORM_LAYERS}
NEW_NAMES = {d: lake_name(d) for d in NEW_PACKAGE_DIRS}
NEW_NAMES[""] = "fictionet"
dupes = [n for n in set(NEW_NAMES.values()) if list(NEW_NAMES.values()).count(n) > 1]
if dupes:
    die(f"two packages would share a Lake name: {dupes}")
OLD_NAME_TO_NEW = {OLD_PACKAGES[d]: NEW_NAMES[new_path(d) if d else ""] for d in OLD_PACKAGES}

# ---------------------------------------------------------------------------
# 3. Edits that read the old tree: merge stack-bench and stack-compose into stack.

STACK = read("stack/Cargo.toml")


def section(text, name):
    m = re.search(rf"^\[{re.escape(name)}\]\n(.*?)(?=^\[|\Z)", text, re.M | re.S)
    return m.group(1) if m else ""


def dep_lines(body):
    return [l for l in body.splitlines() if re.match(r"^[A-Za-z0-9_-]+\s*=", l)]


stack_deps = {l.split("=")[0].strip() for l in dep_lines(section(STACK, "dependencies"))}
if "[dev-dependencies]" in STACK or "[[bench]]" in STACK:
    die("stack/Cargo.toml already has dev-dependencies or benches; merge by hand")
dev = {}
for crate in ("stack-compose", "stack-bench"):
    for line in dep_lines(section(read(f"{crate}/Cargo.toml"), "dev-dependencies")):
        key = line.split("=")[0].strip()
        if key in stack_deps:
            continue
        if key in dev and dev[key] != line:
            die(f"{key}: stack-bench and stack-compose ask for it differently")
        dev[key] = line
bench = re.findall(r"^\[\[bench\]\]\n(?:[^\[\n].*\n?)*", read("stack-bench/Cargo.toml"), re.M)
STACK = (
    STACK.rstrip("\n")
    + "\n\n# The separability tests (tests/swap.rs, and the compile_fail examples in src/compose.rs)\n"
    + "# and the direct benchmark against smoltcp (benches/direct.rs).\n[dev-dependencies]\n"
    + "\n".join(dev[k] for k in sorted(dev))
    + "\n\n"
    + "".join(b.rstrip("\n") + "\n" for b in bench)
)
write("stack/Cargo.toml", STACK)

# ---------------------------------------------------------------------------
# 4. Move.

for old, new in sorted(MOVES.items()):
    if new is None:
        os.remove(join(ROOT, old))
    else:
        os.makedirs(dirname(join(ROOT, new)), exist_ok=True)
        os.rename(join(ROOT, old), join(ROOT, new))
for d in sorted(DIRS, key=lambda d: -d.count("/")):
    full = join(ROOT, d)
    if os.path.isdir(full) and not os.listdir(full):
        os.rmdir(full)

# stack/src/compose.rs: the compile_fail examples, compiled only when rustdoc collects tests,
# so the translated crate is unchanged.
LIB = read("stack/src/lib.rs")
compose = read("stack/src/compose.rs").replace("#![no_std]\n", "", 1)
write("stack/src/compose.rs", compose)
m = re.match(r"(?:#!\[.*\]\n|//!.*\n)+", LIB)
if not m:
    die("stack/src/lib.rs does not start with crate attributes and docs")
LIB = (
    LIB[: m.end()]
    + "\n/// Separability: layers joined in the wrong order do not compile.\n#[cfg(doctest)]\nmod compose;\n"
    + LIB[m.end() :]
)
write("stack/src/lib.rs", LIB)

# ---------------------------------------------------------------------------
# 5. Lake.

# Modules of the new tree, by package.
def owner(path, dirs):
    d = dirname(path)
    while True:
        if d in dirs:
            return d
        if not d:
            return None
        d = dirname(d)


ALL_PACKAGE_DIRS = NEW_PACKAGE_DIRS | {""}
MODULE_PACKAGE = {}
for f in NEW_FILES:
    if not f.endswith(".lean") or basename(f) == "lakefile.lean":
        continue
    pkg = owner(f, ALL_PACKAGE_DIRS)
    if pkg is None or pkg == "":
        continue
    rel = f[len(pkg) + 1 :]
    if rel == "Acceptance.lean":
        continue
    if rel.startswith("generated/"):
        rel = rel[len("generated/") :]
    MODULE_PACKAGE[rel[:-5].replace("/", ".")] = pkg


PACKAGE_FILES = defaultdict(list)
for f in NEW_FILES:
    if f.endswith(".lean") and basename(f) != "lakefile.lean":
        PACKAGE_FILES[owner(f, ALL_PACKAGE_DIRS)].append(f)


def requires_of(pkg, files):
    """The packages whose modules these files import directly."""
    found = set()
    for f in files:
        for module in imports(read(f)):
            dep = MODULE_PACKAGE.get(module)
            if dep is not None and dep != pkg:
                found.add(dep)
    return found


REQUIRE = re.compile(r'^require[ \t]+(\S+)[ \t]+from[ \t]+"([^"]*)"[ \t]*$', re.M)


def rewrite_requires(text, old_dir, new_dir, form_requires):
    def one(m):
        name, path = m.group(1), m.group(2)
        target_old = normpath(join(old_dir, path))
        if target_old == ".":
            target_old = ""
        if target_old == FORM:
            return "\n".join(
                f'require {NEW_NAMES[d]} from "{relpath(d, new_dir or ".")}"' for d in sorted(form_requires)
            ) or f"-- (no rfc-form reading used here; {name} was required)"
        if target_old not in OLD_PACKAGES:
            die(f"{old_dir}/lakefile.lean requires {path}, which is no package")
        target_new = new_path(target_old) if target_old else ""
        return f'require {NEW_NAMES[target_new]} from "{relpath(target_new or ".", new_dir or ".")}"'

    return REQUIRE.sub(one, text)


GEN_LIB = (
    '\n-- The Aeneas translation, written by `cargo xtask aeneas` only.\n'
    '{default}lean_lib {module} where\n  srcDir := "generated"\n'
)


def move_generated_root(text, module, where):
    """Build the Aeneas module from generated/: its own library with srcDir."""
    lib = re.search(rf"^((?:@\[default_target\]\s*)?lean_lib\s+{module})(\s+where)?[ \t]*$", text, re.M)
    if lib:
        if lib.group(2):
            return text[: lib.end()] + '\n  srcDir := "generated"' + text[lib.end() :]
        return text[: lib.end()] + ' where\n  srcDir := "generated"' + text[lib.end() :]
    for pattern in (rf"`{module},[ \t]*\n?[ \t]*", rf",\s*`{module}(?=\s*\])", rf"`{module}\s+"):
        m = re.search(pattern, text)
        if m:
            before = text[: m.start()]
            head = before.rfind("lean_lib")
            default = "@[default_target]" in before[max(0, before.rfind("\n", 0, head - 1)) : head]
            text = text[: m.start()] + text[m.end() :]
            return text.rstrip("\n") + "\n" + GEN_LIB.format(
                default="@[default_target] " if default else "", module=module
            )
    die(f"{where}: lists no {module} to build from generated/")


LAKEFILE_EDITS = []
form_files_by_layer = defaultdict(list)
for f in NEW_FILES:
    if f.startswith("layers/") and "/verification/rfc-form/" in f:
        form_files_by_layer[f.split("/")[1]].append(f)

for new in sorted(f for f in NEW_FILES if basename(f) == "lakefile.lean"):
    old = OLD_OF[new]
    old_dir, new_dir = dirname(old), dirname(new)
    text = read(new)
    pkg_files = PACKAGE_FILES[new_dir]
    form_requires = {
        d for d in requires_of(new_dir, pkg_files) if "/verification/rfc-form" in d
    }
    if new_dir == "":
        # The root requires every package of the tree.
        local = [l for l in text.splitlines() if REQUIRE.match(l) and " from git " not in l]
        lines = text.split("\n")
        first = next(i for i, l in enumerate(lines) if l in local)
        lines = [l for l in lines if l not in local]
        lines[first:first] = [
            f'require {NEW_NAMES[d]} from "{d}"' for d in sorted(NEW_PACKAGE_DIRS) if d
        ]
        text = "\n".join(lines)
    else:
        text = rewrite_requires(text, old_dir, new_dir, form_requires)
    oldname = OLD_PACKAGES[old_dir] if old_dir in OLD_PACKAGES else "fictionet"
    newname = NEW_NAMES[new_dir]
    text = re.sub(rf"^package\s+{re.escape(oldname)}\b", f"package {newname}", text, count=1, flags=re.M)
    text = re.sub(rf"\b{re.escape(oldname)}Modules\b", f"{newname}Modules", text)
    for o, n in OLD_NAME_TO_NEW.items():  # `lake build <package>/<target>` in comments
        text = re.sub(rf"(?<![\w@]){re.escape(o)}(?=/\w)", n, text)
    crate = new_dir[: -len("/verification")] if new_dir.endswith("/verification") else None
    if crate in NEW_CRATES and any(f.startswith(f"{new_dir}/generated/") for f in NEW_FILES):
        text = move_generated_root(text, aeneas_module(NEW_CRATES[crate]), new)
    write(new, text)
    LAKEFILE_EDITS.append(new)

# One lakefile per layer for the RFC readings.
FORM_HEADER = (
    "import Lake\nopen Lake DSL\n\n"
    "-- {Layer}'s RFC spec read as core's `Rfc` (`RfcRefines.lean`), as the RFC spec is, and the\n"
    "-- witnesses of that reading. Nothing in it reads the layer's proofs.\n"
)
old_form_text = subprocess.run(
    ["git", "-C", ROOT, "show", f"HEAD:{FORM}/lakefile.lean"], check=True, capture_output=True, text=True
).stdout
form_options = re.search(r"^package\s+\S+\s+where\n((?:  .*\n)+)", old_form_text, re.M)
form_roots = re.findall(r"`([A-Za-z0-9_.]+)", old_form_text.split("roots", 1)[1])
for layer in FORM_LAYERS:
    d = f"layers/{layer}/verification/rfc-form"
    files = sorted(form_files_by_layer[layer])
    deps = requires_of(d, files)
    text = FORM_HEADER.format(Layer={"ip": "IP", "tcp": "TCP", "udp": "UDP", "link": "Link"}[layer])
    text += "".join(f'require {NEW_NAMES[x]} from "{relpath(x or ".", d)}"\n' for x in sorted(deps))
    text += f"\npackage {NEW_NAMES[d]}"
    text += " where\n" + form_options.group(1) if form_options else "\n"
    roots = [r for r in form_roots if FORM_LAYER.get(r) == layer]
    roots += sorted(set(basename(f)[:-5] for f in files) - set(roots) - set(form_roots))
    text += f"\n@[default_target] lean_lib {NEW_NAMES[d]}Modules where\n  roots := #[\n"
    text += ",\n".join(f"    `{r}" for r in roots) + "]\n"
    write(f"{d}/lakefile.lean", text)
    LAKEFILE_EDITS.append(f"{d}/lakefile.lean")
if "" not in [dirname(f) for f in LAKEFILE_EDITS]:
    die("the root lakefile was not rewritten")
# The root requires the new rfc-form packages too: it lists NEW_PACKAGE_DIRS, which has them.

# The Aeneas output names its source files by path.
SOURCE = re.compile(r"(?<=')([A-Za-z0-9_-]+(?:/[A-Za-z0-9_.-]+)+)(?=')")
for f in NEW_FILES:
    if "/verification/generated/" in f and f.endswith(".lean"):
        text = read(f)
        new = SOURCE.sub(lambda m: map_prefix(m.group(1)) if exists(m.group(1)) else m.group(1), text)
        if new != text:
            write(f, new)

# ---------------------------------------------------------------------------
# 6. Cargo.

TOP = read("Cargo.toml")
members = re.search(r"^members = \[\n(.*?)^\]", TOP, re.M | re.S)
old_members = re.findall(r'"([^"]+)"', members.group(1))
new_members = []
for m_ in old_members:
    if m_ in ("stack-bench", "stack-compose", "engines"):
        continue
    if m_.startswith("engines/"):
        m_ = "engines/*"
    m_ = map_prefix(m_)
    if m_ not in new_members:
        new_members.append(m_)
RANK = ["base", "protocols", "interfaces", "layers", "engines", "stack", "net", "wire", "fictionet", "tools"]
new_members.sort(key=lambda p: (RANK.index(p.split("/")[0]) if p.split("/")[0] in RANK else 99, p))
TOP = TOP[: members.start(1)] + "".join(f'    "{m_}",\n' for m_ in new_members) + TOP[members.end(1) :]
for old, new in CRATE_RENAMES.items():
    TOP = re.sub(rf"\b{re.escape(old)}\b(?!-)", new, TOP)
write("Cargo.toml", TOP)

for f in sorted(NEW_FILES):
    if basename(f) != "Cargo.toml" or f == "Cargo.toml":
        continue
    text = read(f)
    for old, new in CRATE_RENAMES.items():
        text = re.sub(rf"(?<![\w-]){re.escape(old)}(?![\w-])", new, text)
    write(f, text)

for f in sorted(NEW_FILES):
    if not f.endswith(".rs"):
        continue
    text = read(f)
    new = text
    for old, new_name in CRATE_RENAMES.items():
        new = re.sub(rf"\b{old.replace('-', '_')}\b", new_name.replace("-", "_"), new)
    if new != text:
        write(f, new)


def replace_exact(path, old, new, count=1):
    text = read(path)
    if text.count(old) < 1 or (count and text.count(old) != count):
        die(f"{path}: expected {count or 'some'} of {old!r}, found {text.count(old)}")
    write(path, text.replace(old, new))


# The facade: no fictionet-engines; the pool under its new name.
replace_exact("fictionet/Cargo.toml", 'fictionet-engines = { path = "../engines" }\n', "")
replace_exact("fictionet/src/lib.rs", "pub use fictionet_engines as engines;\n", "")
replace_exact("fictionet/src/lib.rs", "pub use fictionet_packet_pool as packets;", "pub use fictionet_packet_pool as packet_pool;")
text = read("fictionet/src/lib.rs")
text = re.sub(r",?\s*the protocol engines under \[`engines`\]", "", text)
text = text.replace("[`packets`]", "[`packet_pool`]")
if "[`engines`]" in text:
    die("fictionet/src/lib.rs still links engines")
write("fictionet/src/lib.rs", text)
text = read("fictionet/Cargo.toml")
write("fictionet/Cargo.toml", text.replace("the codec, crypto, engines and", "the codec, crypto and"))

# ---------------------------------------------------------------------------
# 7. Paths in text: docs, manifests, scripts, Rust. Lean sources keep their bytes (their
# comments may name old paths; a comment edit would rebuild the tree).

TOP_WORDS = sorted(
    {p.split("/")[0] for p in PREFIX} | {"scripts", "stack-bench", "stack-compose"}, key=len, reverse=True
)
ROOTED = re.compile(r"(?:(?<![\w./$@-])|(?<=<sdk>/)|(?<=\$0/))((?:%s)(?:/[\w.*@-]+)+/?)" % "|".join(map(re.escape, TOP_WORDS)))
RELATIVE = re.compile(r"(?<![\w./-])((?:\.\./)+[\w.@-]+(?:/[\w.@-]+)*/?)")


def crate_dir(old_file):
    d = dirname(old_file)
    while d:
        if d + "/Cargo.toml" in FILESET:
            return d
        d = dirname(d)
    return ""


def rewrite_rooted(text, new_file, old_file):
    layer = re.match(r"layers/([^/]+)/", new_file)
    here = dirname(old_file)

    def one(m):
        token = m.group(1)
        if here and exists(normpath(join(here, token.rstrip("/")))):
            return token  # a path relative to the file, not to the root
        known = token.rstrip("/")
        while known and not exists(known):
            known = dirname(known)
        if known != token.rstrip("/") and "/" not in known:
            return token  # e.g. lwIP's core/udp.c: no path of this tree below the top folder
        slash = "/" if token.endswith("/") else ""
        mapped = new_path(token.rstrip("/"))
        if layer and mapped.startswith("layers/*/"):
            mapped = f"layers/{layer.group(1)}/" + mapped[len("layers/*/") :]
        return mapped + slash if mapped != token.rstrip("/") else token

    return ROOTED.sub(one, text)


def rewrite_relative(text, old_file, new_file, rust):
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if rust:
            if re.search(r"include(_str|_bytes)?!\(|#\[path", line):
                bases = [dirname(old_file)]
            elif "CARGO_MANIFEST_DIR" in "\n".join(lines[max(0, i - 2) : i + 1]):
                bases = [crate_dir(old_file)]
            else:
                continue
        else:
            bases = [dirname(old_file)]

        def one(m):
            token = m.group(1)
            for base in bases:
                target = normpath(join(base, token.rstrip("/")))
                if target.startswith("..") or not exists(target):
                    continue
                new_base = dirname(new_file) if base == dirname(old_file) else map_prefix(base)
                new_target = new_path(target)
                if "*" in new_target:
                    return token
                out = relpath(new_target or ".", new_base or ".")
                return out + ("/" if token.endswith("/") else "")
            return token

        lines[i] = RELATIVE.sub(one, line)
    return "\n".join(lines)


TEXT = re.compile(r"(\.md|\.rs|\.sh|\.toml|\.txt|\.json|\.yml|\.yaml|lakefile\.lean|\.gitignore)$")
for f in sorted(NEW_FILES):
    old = OLD_OF[f]
    if not TEXT.search(f) or f == "Cargo.lock" or f.startswith("rfc/texts/") and not f.endswith(".md"):
        continue
    if "/verification/generated/" in f:
        continue
    text = read(f)
    new = rewrite_rooted(text, f, old)
    if basename(f) != "lakefile.lean":
        new = rewrite_relative(new, old, f, f.endswith(".rs"))
    if new != text:
        write(f, new)

# A path written for a crate two folders down, which no rule above can resolve.
replace_exact(
    "tools/bench/support/src/lib.rs",
    'fictionet-bench-support = { path = "../../bench-support" }',
    'fictionet-bench-support = { path = "../../tools/bench/support" }',
)

# ---------------------------------------------------------------------------
# 8. xtask: where the translations are, where Aeneas writes, and the Lean tools.

X = "tools/xtask/src/main.rs"
text = read(X)
block = re.search(r"let mut folders: Vec<PathBuf> = \[\n(.*?)\]", text, re.S)
if not block:
    die(f"{X}: the fixed translation folders are not where they were")
text = text[: block.start(1)] + re.sub(r'"([^"]+)"', lambda m: f'"{map_prefix(m.group(1))}"', block.group(1)) + text[block.end(1) :]
write(X, text)
replace_exact(
    X,
    '.join("verification")\n                    .join(module(&translation.name));',
    '.join("verification")\n                    .join("generated")\n                    .join(module(&translation.name));',
)
replace_exact(
    X,
    'let folder = run.root.join(&translation.folder).join("verification");',
    'let folder = run.root.join(&translation.folder).join("verification/generated");',
)
replace_exact(
    X,
    'let folder = run.root.join(&run.folders[used]).join("verification");',
    'let folder = run.root.join(&run.folders[used]).join("verification/generated");',
)
replace_exact(
    X,
    '!folder.starts_with("xtask")',
    '!folder.starts_with("tools/lean/lemmas")\n                && !folder.starts_with("tools/lean/review-doc")',
)
replace_exact(
    X,
    "The packages under `xtask/`",
    "The packages under `tools/lean/lemmas` and `tools/lean/review-doc`",
)
# The Lake inputs digest covers the package's folder; generated/ is inside it.
replace_exact(
    X,
    """                !lakefile.contains("srcDir"),
                "{} sets srcDir, which the build cache does not follow",""",
    """                !lakefile.replace("srcDir := \\"generated\\"", "").contains("srcDir"),
                "{} sets a srcDir outside its folder, which the build cache does not follow",""",
)
replace_exact(
    X,
    """                modules.push(
                    relative
                        .join(name)
                        .with_extension("")
                        .components()""",
    """                // The Aeneas output under `generated/` is a source folder of its own.
                let module = relative.join(name).with_extension("");
                let module = module.strip_prefix("generated").unwrap_or(&module);
                modules.push(
                    module
                        .components()""",
)
# The tooling `verify --since` checks itself for: xtask and the Lean tools it held.
replace_exact(
    X,
    '.any(|file| file.starts_with(b"xtask/")))',
    """.any(|file| {
            [
                &b"tools/xtask/"[..],
                b"tools/lean/axioms/",
                b"tools/lean/lemmas/",
                b"tools/lean/mutants/",
                b"tools/lean/review-doc/",
            ]
            .iter()
            .any(|folder| file.starts_with(folder))
        }))""",
)
replace_exact(X, 'Path::new(env!("CARGO_MANIFEST_DIR")).join("..");', 'Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");')
text = read(X)
text, n = re.subn(
    r'Path::new\(env!\("CARGO_MANIFEST_DIR"\)\)(\s*)\.parent\(\)',
    r'Path::new(env!("CARGO_MANIFEST_DIR"))\1.parent()\1.and_then(Path::parent)',
    text,
)
if n < 2:
    die(f"{X}: the workspace root is no longer found from CARGO_MANIFEST_DIR's parent")
# The workspace fixture of the tests lays out the new tree.
for old, new in (
    ('("core", "core", "", "pub fn zero', '("base/core", "core", "", "pub fn zero'),
    ('("simd", "simd", "", "pub fn zero', '("base/simd", "simd", "", "pub fn zero'),
    ('            (\n                "codec",\n                "codec",', '            (\n                "base/codec",\n                "codec",'),
    ('"fictionet-codec = { path = \\"../../codec\\" }\\n",', '"fictionet-codec = { path = \\"../../base/codec\\" }\\n",'),
    ('"require spec from \\"../../../codec/verification/spec\\"\\n"', '"require spec from \\"../../../base/codec/verification/spec\\"\\n"'),
    ('[("proto-a", "protocols/a"), ("codec", "codec")]', '[("proto-a", "protocols/a"), ("codec", "base/codec")]'),
    ('folders: HashMap::from([("core".to_owned(), PathBuf::from("core"))])', 'folders: HashMap::from([("core".to_owned(), PathBuf::from("base/core"))])'),
    ('members = [\\"core\\", \\"codec\\", \\"simd\\", \\"protocols/consumer\\"]', 'members = [\\"base/core\\", \\"base/codec\\", \\"base/simd\\", \\"protocols/consumer\\"]'),
):
    if text.count(old) != 1:
        die(f"{X}: the test fixture changed ({old[:40]!r})")
    text = text.replace(old, new)
# The tests' translations are delivered under generated/ (not the pz modules, `...Pz.lean`).
text = re.sub(r"(?<=/verification/)(Fictionet[A-Za-z0-9]*?)(?<!Pz)(?=[/.])", r"generated/\1", text)
write(X, text)

M = "tools/xtask/src/mutants.rs"
replace_exact(
    M,
    '.join("verification")\n                .join(root.trim_end_matches(".lean"))',
    '.join("verification/generated")\n                .join(root.trim_end_matches(".lean"))',
)
if "$0/tools/lean/acceptance/acceptance.sh" not in read(M):
    die(f"{M}: the acceptance script's path was not rewritten")

Q = "tools/xtask/src/rfc_quotes/mod.rs"
folders = ['"rfc"'] + [f'"layers/{l}/verification/rfc-form"' for l in FORM_LAYERS]
text = read(Q)
text, n = re.subn(
    r'const DEFAULT_FOLDERS: \[&str; \d+\] = \[[^\]]*\];',
    f"const DEFAULT_FOLDERS: [&str; {len(folders)}] = [{', '.join(folders)}];",
    text,
)
if n != 1:
    die(f"{Q}: DEFAULT_FOLDERS is not where it was")
write(Q, text)

# The Lean tools that read the layout: the acceptance checker's framework folders (all of
# core/verification before) and the translation's sources under generated/, and the place of
# the acceptance test that xtask's Lake driver looks for.
A = "tools/lean/acceptance/RfcAcceptance.lean"
replace_exact(
    A,
    """  /-- A hand-written module of `core/verification` or a package under it
  (`rfc-form`): the forms and the readings, unfolded and checked, never
  trusted. -/""",
    """  /-- A hand-written module of the framework (`frameworkFolders`): the forms
  and the readings, unfolded and checked, never trusted. -/""",
)
replace_exact(
    A,
    """def within (path folder : String) : Bool :=
  path == folder || path.startsWith (folder ++ "/")
""",
    """def within (path folder : String) : Bool :=
  path == folder || path.startsWith (folder ++ "/")

/-- The hand-written framework, relative to the SDK's top folder: core's
proofs and the specs below them, each layer's RFC forms, the stack's
consequences, and the acceptance and requirement tools. -/
def frameworkFolders : List String :=
  ["base/core/verification", "layers/link/verification/rfc-form",
    "layers/ip/verification/rfc-form", "layers/udp/verification/rfc-form",
    "layers/tcp/verification/rfc-form", "stack/verification/consequences",
    "tools/lean/acceptance", "tools/lean/requirements"]
""",
)
replace_exact(
    A,
    """    else if within p.folder (ctx.root ++ "/core/verification") then pure .framework""",
    """    else if frameworkFolders.any (fun f => within p.folder (ctx.root ++ "/" ++ f)) then
      pure .framework""",
)
replace_exact(
    A,
    """  let folder ← real (outputs.dropSuffix suffix).toString
  return some { folder, source := modToFilePath folder module "lean", olean }""",
    """  let folder ← real (outputs.dropSuffix suffix).toString
  -- The Aeneas translation's sources are in the package's `generated` folder.
  let source := modToFilePath folder module "lean"
  let aeneasSource := modToFilePath ((folder : System.FilePath) / "generated") module "lean"
  let source := if (← source.pathExists) || !(← aeneasSource.pathExists) then source
    else aeneasSource
  return some { folder, source, olean }""",
)
# Core's acceptance examples pin the checker's messages, which name the package's folder.
C = "base/core/verification/Acceptance.lean"
replace_exact(
    C,
    "the statement mentions no function of the Aeneas translation in core/verification\n",
    "the statement mentions no function of the Aeneas translation in base/core/verification\n",
)
replace_exact(
    C,
    "declared in the acceptance file's own package (core/verification), not",
    "declared in the acceptance file's own package (base/core/verification), not",
)
L = "tools/lean/axioms/Lake.lean"
replace_exact(
    L,
    "/-- The folder of the RFC acceptance test, `core/verification/rfc-acceptance`,",
    "/-- The folder of the RFC acceptance test, `tools/lean/acceptance`,",
)
replace_exact(
    L,
    'let test := dir / "core" / "verification" / "rfc-acceptance"',
    'let test := dir / "tools" / "lean" / "acceptance"',
)

# ---------------------------------------------------------------------------
# 9. Format the Rust files this script edited, where the old file was formatted.


def rustfmt(text):
    out = subprocess.run(
        ["rustfmt", "--edition", "2024", "--config-path", join(ROOT, "rustfmt.toml"), "--emit", "stdout"],
        input=text, capture_output=True, text=True, cwd=ROOT,
    )
    return out.stdout if out.returncode == 0 else None


for f in sorted(NEW_FILES):
    old = OLD_OF[f]
    if not f.endswith(".rs") or old not in FILESET:
        continue
    before = git("show", f"HEAD:{old}")
    now = read(f)
    if now != before and rustfmt(before) == before:
        formatted = rustfmt(now)
        if formatted is None:
            die(f"{f}: rustfmt fails on the edited file")
        write(f, formatted)

# Cargo.lock follows the renamed and removed crates.
if subprocess.run(["cargo", "metadata", "--offline", "--format-version", "1"], cwd=ROOT, capture_output=True).returncode:
    subprocess.run(["cargo", "metadata", "--format-version", "1"], cwd=ROOT, capture_output=True, check=True)

# ---------------------------------------------------------------------------
# 10. Stage, and the tables.

subprocess.run(["git", "-C", ROOT, "add", "-A"], check=True)
if TABLES:
    os.makedirs(TABLES, exist_ok=True)
    with open(join(TABLES, "paths.tsv"), "w") as t:
        t.write("old\tnew\n")
        for old, new in sorted(MOVES.items()):
            t.write(f"{old}\t{new if new else '(deleted)'}\n")
        for layer in FORM_LAYERS:
            t.write(f"(new)\tlayers/{layer}/verification/rfc-form/lakefile.lean\n")
    with open(join(TABLES, "packages.tsv"), "w") as t:
        t.write("old folder\told name\tnew folder\tnew name\n")
        for d in sorted(OLD_PACKAGES):
            nd = new_path(d) if d else ""
            t.write(f"{d or '.'}\t{OLD_PACKAGES[d]}\t{nd or '.'}\t{NEW_NAMES[nd]}\n")
        t.write(f"{FORM}\trfcForm\t(split)\t" + ", ".join(NEW_NAMES[f'layers/{l}/verification/rfc-form'] for l in FORM_LAYERS) + "\n")
    with open(join(TABLES, "crates.tsv"), "w") as t:
        t.write("old crate\told folder\tnew crate\tnew folder\n")
        for folder, name in sorted(CRATES.items()):
            crate = "fictionet-" + name
            nf = map_prefix(folder)
            if folder in ("engines",):
                t.write(f"{crate}\t{folder}\t(deleted)\t\n")
            elif folder in ("stack-bench", "stack-compose"):
                t.write(f"{crate}\t{folder}\t(folded into fictionet-stack)\tstack\n")
            elif nf != folder or crate in CRATE_RENAMES:
                t.write(f"{crate}\t{folder}\t{CRATE_RENAMES.get(crate, crate)}\t{nf}\n")
print(f"moved {sum(1 for v in MOVES.values() if v)} files, deleted {sum(1 for v in MOVES.values() if v is None)}")
print(f"rfc-form: " + ", ".join(f"{s}->{l}" for s, l in sorted(FORM_LAYER.items()) if l != form_layer_by_name(s)) + " (by import)")
