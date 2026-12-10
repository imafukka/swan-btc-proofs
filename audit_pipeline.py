"""Compile the paper's Lean modules and report the axioms of every public theorem."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = [('BitcoinPipeline', 'SHA256.Swan.BitcoinPipeline'), ('Lag2Compression', 'SHA256.Swan.BitcoinPipeline')]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    with tempfile.TemporaryDirectory() as work:
        build = Path(work)
        shutil.copyfile(ROOT / "lean-toolchain", build / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=str(build))
        names = []
        for module, namespace in MODULES:
            source = ROOT / (module + ".lean")
            shutil.copyfile(source, build / source.name)
            subprocess.run(["lean", "-o", module + ".olean", source.name],
                           cwd=build, env=env, check=True)
            declarations = re.findall(r"^theorem\s+(\w+)", source.read_text(), re.M)
            if not declarations:
                raise RuntimeError(f"No public theorems found in {module}")
            names.extend(f"{namespace}.{decl}" for decl in declarations)

        commands = ["import " + module for module, _ in MODULES]
        commands.extend("#print axioms " + name for name in names)
        (build / "Audit.lean").write_text("\n".join(commands) + "\n")
        report = subprocess.check_output(["lean", "Audit.lean"], cwd=build, env=env, text=True)
        print(report, end="")
        results = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
        if [name for name, _ in results] != names:
            raise RuntimeError("Incomplete axiom report")
        for name, deps in results:
            extra = {a.strip() for a in deps.split(",") if a.strip()} - ALLOWED
            if extra:
                raise RuntimeError(f"{name} uses additional axioms: {sorted(extra)}")
        print(f"Checked {len(names)} public theorems.")


if __name__ == "__main__":
    main()
