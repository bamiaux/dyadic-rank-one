"""Generate the optional native runner from the existing RAM #guard scripts.

Guard expressions are copied unchanged. The module header is consolidated,
runtime imports are retained, and paired meta imports are omitted. The generic
proof suite runs separately in Lean.
"""
from pathlib import Path
from tempfile import NamedTemporaryFile

SUITES = (
    ("execution", "RamRegression", 78),
    ("solver", "RamSolverRegression", 28),
    ("solver_reject", "RamSolverRejectRegression", 5),
)


def header_command(line):
    text = line.strip()
    if text == "module":
        return ("module", None)
    for prefix in ("public meta import ", "meta import "):
        if text.startswith(prefix):
            return ("meta", text[len(prefix):])
    for prefix in ("public import ", "import "):
        if text.startswith(prefix):
            return ("runtime", text)
    if text in ("import", "public import", "meta import", "public meta import"):
        raise ValueError(f"unsupported Lean module preamble: {line}")
    if text.startswith("module "):
        raise ValueError(f"unsupported Lean module preamble: {line}")
    return None


def generate():
    imports = {}
    runtime_modules = set()
    meta_modules = set()
    body = []
    actions = ["def main : IO Unit := do"]
    for suite, namespace, expected in SUITES:
        path = Path(f"scripts/ram_{suite}_regression.lean")
        count = 0
        inside = False
        module_count = 0
        in_preamble = True
        for line_no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            command = header_command(line)
            if command is not None:
                if not in_preamble:
                    raise ValueError(f"{path}:{line_no}: module import after declarations")
                kind, value = command
                if kind == "module":
                    module_count += 1
                    if module_count != 1:
                        raise ValueError(f"{path}:{line_no}: expected one leading module command")
                    continue
                if module_count != 1:
                    raise ValueError(f"{path}:{line_no}: import before module command")
                if kind == "meta":
                    modules = value.split()
                else:
                    prefix = "public import " if value.startswith("public import ") else "import "
                    modules = value[len(prefix):].split()
                if not modules:
                    raise ValueError(f"{path}:{line_no}: empty import command")
                if kind == "meta":
                    meta_modules.update(modules)
                else:
                    imports[value] = None
                    runtime_modules.update(modules)
                continue
            if in_preamble and not line.strip():
                continue
            if in_preamble:
                in_preamble = False
                if module_count != 1:
                    raise ValueError(f"{path}:{line_no}: expected one leading module command")
            if line == f"namespace {namespace}":
                inside = True
            if line == f"end {namespace}":
                inside = False
            if line.startswith("#guard ") and inside:
                name = f"checkLine{line_no}"
                line = f"def {name} : Bool := " + line[len("#guard "):]
                actions.append(f'  unless {namespace}.{name} do throw '
                               f'(IO.userError "{path}:{line_no}: #guard failed")')
                count += 1
            elif line.lstrip().startswith("#"):
                raise ValueError(f"{path}:{line_no}: unsupported command")
            body.append(line)
        if module_count != 1 or inside or count != expected:
            raise ValueError(f"{path}: review native runner (found {count} of {expected} guards)")
        body.append("")
    missing_runtime = meta_modules - runtime_modules
    if missing_runtime:
        raise ValueError(f"meta imports lack matching runtime imports: {sorted(missing_runtime)}")
    return "\n".join(["module", *imports, "", "public section", *body, *actions, ""])


if __name__ == "__main__":
    target = Path(".lake/ram-native/RamNative.lean")
    source = generate()
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_text(encoding="utf-8") != source:
        with NamedTemporaryFile("w", dir=target.parent, encoding="utf-8", delete=False) as tmp:
            tmp.write(source)
        Path(tmp.name).replace(target)
