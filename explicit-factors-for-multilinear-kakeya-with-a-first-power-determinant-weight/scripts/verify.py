#!/usr/bin/env python3
"""Replay a committed Lean project twice. Requires Python 3.11+, Git and the pinned Lean."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tomllib

TOOLCHAIN = "leanprover/lean4:v4.38.0-rc2"
MATHLIB = "b388042a3844422c2f0c29bb40a8c3c0595befce"
PACKAGES_SHA256 = "46601d1f3d9e352cd69ad2e377d47aa7ac955117bf947a796c138808fa7bfe1f"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KERNELS = {"Lean default", "Lean paranoid", "con-leche", "con-ron"}
COMPARERS = {"comparator", "con-leche"}
STEPS = ("resolve_dependencies", "build_challenge", "export_challenge",
         "build_solution", "export_solution", "check_axioms")
NAME = r"(?:[^\W\d]|_)[\w']*(?:\.(?:[^\W\d]|_)[\w']*)*"
AXIOM_LINE = re.compile(
    rf"'(?P<name>{NAME})' (?:does not depend on any axioms|"
    r"depends on axioms:\s*\[(?P<list>[^\[\]]*)\])"
)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def strict_json(text):
    def object_of(items):
        result = {}
        for key, val in items:
            require(key not in result, f"duplicate JSON key {key}")
            result[key] = val
        return result

    def invalid(number):
        raise ValueError(f"invalid JSON number {number}")

    return json.loads(text, object_pairs_hook=object_of, parse_constant=invalid)


def canonical_hash(obj):
    data = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check_config(cfg, *, echoed=False):
    require(isinstance(cfg, dict), "expected Comparator configuration")
    fields = {"challenge_module", "solution_module", "theorem_names",
              "definition_names", "permitted_axioms"}
    if echoed:
        fields |= {"external_kernels", "enable_nanoda"}
        require(cfg.get("external_kernels") is None and cfg.get("enable_nanoda") in (None, False),
                "unexpected external checker configuration")
    require(not (cfg.keys() - fields), "unexpected Comparator setting")
    require(cfg.get("challenge_module") == "Challenge" and cfg.get("solution_module") == "Solution",
            "expected Challenge and Solution modules")
    require(cfg.get("definition_names") in (None, []), "definition holes are unsupported")
    names = cfg.get("theorem_names")
    require(isinstance(names, list) and names and all(
        isinstance(n, str) and re.fullmatch(NAME, n) for n in names),
        "expected nonempty list of ordinary Lean theorem identifiers")
    require(len(names) == len(set(names)), "duplicate theorem names")
    axioms = cfg.get("permitted_axioms")
    require(isinstance(axioms, list) and len(axioms) == len(set(axioms))
            and set(axioms) <= STANDARD, "invalid permitted_axioms")
    return names, set(axioms)


def check_axioms(text, config):
    names, allowed = check_config(config)
    found = {}
    pos = 0
    for match in AXIOM_LINE.finditer(text):
        require(not text[pos:match.start()].strip(), "unexpected text in axiom report")
        name = match["name"]
        require(name in names and name not in found, f"unexpected or repeated #print result: {name}")
        items = [x.strip() for x in match["list"].split(",")] if match["list"] is not None else []
        require(len(items) == len(set(items)) and set(items) <= allowed,
                f"unexpected axioms for {name}: {items}")
        found[name] = items
        pos = match.end()
    require(not text[pos:].strip(), "malformed axiom report")
    require(set(found) == set(names), f"missing #print results: {sorted(set(names)-set(found))}")
    return found


def check_comparator(raw, config):
    top = strict_json(raw)
    require(isinstance(top, dict) and top.get("judgement") == "accepted", "Comparator rejected")
    require(top.get("sandboxed") is True, "Comparator did not confirm sandboxing")
    report = top.get("report")
    require(isinstance(report, dict), "missing Comparator report")
    require(check_config(report.get("config"), echoed=True) == check_config(config),
            "Comparator echoed different targets or axioms")

    def success(step, name, proc=False):
        require(isinstance(step, dict) and step.get("judgement") == "success",
                f"missing or unsuccessful step: {name}")
        output = step.get("output")
        require(isinstance(output, dict), f"missing output: {name}")
        if proc or "proc" in output:
            pair = output.get("proc")
            require(isinstance(pair, dict) and all(isinstance(pair.get(k), str)
                    for k in ("stdout", "stderr")), f"missing process output: {name}")
        else:
            require(isinstance(output.get("str"), dict) and
                    isinstance(output["str"].get("string"), str), f"invalid step output: {name}")
        # Lake 4.38 records a kernel's success only after exit 0. It normally
        # publishes no per-child exit code. Reject any conflicting explicit code.
        for obj in (step, output, output.get("proc", {})):
            for key in ("exitCode", "exit_code", "returncode"):
                if key in obj:
                    require(type(obj[key]) is int and obj[key] == 0, f"nonzero exit: {name}")

    for key in STEPS:
        success(report.get(key), key)
    for group, expected in (("compare_statements", COMPARERS), ("kernel_reports", KERNELS)):
        table = report.get(group)
        require(isinstance(table, dict) and set(table) == expected, f"wrong entries in {group}")
        for name, step in table.items():
            success(step, f"{group}/{name}", proc=name != "comparator")
    return {"version": top.get("version"), "judgement": top["judgement"], "sandboxed": True,
            "steps": {k: report[k]["judgement"] for k in STEPS},
            **{g: {n: s["judgement"] for n, s in report[g].items()}
               for g in ("compare_statements", "kernel_reports")}}


def lean_code(text):
    """Skip line comments, nested block comments and ordinary string literals."""
    pieces = []
    pos = 0
    token = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"', re.S)
    block = re.compile(r"/-|-/" )
    while (m := token.search(text, pos)) is not None:
        pieces.extend([text[pos:m.start()], " "])
        pos = m.end()
        if m[0] == "/-":
            depth = 1
            while depth:
                n = block.search(text, pos)
                require(n is not None, "unterminated Lean block comment")
                depth += 1 if n[0] == "/-" else -1
                pos = n.end()
    return "".join(pieces) + text[pos:]


def check_source(filename, raw):
    text = raw.decode("utf-8")
    count = len(text.splitlines())
    require(count <= 10_000, f"over 10,000 lines: {filename}")
    code = lean_code(text)
    require(re.match(r"\s*module\b", code), f"missing module header: {filename}")
    # 'axioms' after '#print' is a query, not an axiom declaration.
    code = re.sub(r"#print\s+axioms\b", "", code)
    banned = r"\b(?:axioms?|admit|sorryAx|mkSorry|mkLabeledSorry|admitGoal)\b"
    require(not re.search(banned, code), f"axiom or admission in {filename}")
    if filename == "Challenge.lean":
        require(count <= 1000 and len(raw) <= 100 * 1024, "Challenge exceeds size limits")
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", code)
        require([x.strip() for x in imports] == ["Mathlib"], "unexpected Challenge imports")
    else:
        require(not re.search(r"\bsorry\b", code), f"placeholder in {filename}")
        require(not re.search(r"\bimport\s+(?:all\s+)?Challenge\b", code),
                f"Challenge imported by {filename}")
    return count


def preflight(path, files):
    required = {"scripts/verify.py", "Solution.lean", "Challenge.lean", "lakefile.toml",
                "lake-manifest.json", "lean-toolchain", "comparator.json"}
    require(required <= files.keys() and "lakefile.lean" not in files,
            "missing release files or conflicting lakefile")
    require((path / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain drift")
    manifest = strict_json((path / "lake-manifest.json").read_bytes())
    require(manifest["packagesDir"] == ".lake/packages" and manifest["lakeDir"] == ".lake",
            "unexpected Lake output paths")
    require(canonical_hash(manifest["packages"]) == PACKAGES_SHA256, "dependency manifest drift")
    lake = tomllib.loads((path / "lakefile.toml").read_text(encoding="utf-8"))
    require(lake["name"] == manifest["name"] and lake["require"] == [
        {"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git",
         "rev": MATHLIB}], "lakefile dependency drift")
    require({"Solution", "Challenge"} <= set(lake["defaultTargets"]), "missing default target")
    cfg = strict_json((path / "comparator.json").read_bytes())
    check_config(cfg)
    counts = {f: check_source(f, (path / f).read_bytes()) for f in files if f.endswith(".lean")}
    return cfg, counts


def now():
    return datetime.now(timezone.utc).isoformat()


def save(path, data):
    tmp = path.with_suffix(".new")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


class Journal:
    def __init__(self, output):
        self.output = output
        self.state = {"started_utc": now(), "status": "running", "commands": []}
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(
            ("GIT_", "ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
             "LAKE_", "COMPARATOR_", "LEAN_ABORT_ON_PANIC"))}
        self.env["GIT_OPTIONAL_LOCKS"] = "0"
        self.flush()

    def flush(self):
        save(self.output / "summary.json", self.state)

    def run(self, cwd, label, *args, stdin_path=None):
        out = self.output / (label + ".stdout")
        err = self.output / (label + ".stderr")
        entry = {"command": list(args), "cwd": str(cwd), "started_utc": now(),
                 "stdout": out.name, "stderr": err.name, "exit_code": None}
        if stdin_path is not None:
            entry["stdin"] = str(stdin_path)
            entry["stdin_sha256"] = digest(Path(stdin_path))
        self.state["commands"].append(entry)
        self.flush()
        print(label, flush=True)
        try:
            with out.open("xb") as stdout, err.open("xb") as stderr:
                if stdin_path is None:
                    result = subprocess.run(args, cwd=cwd, env=self.env, stdin=subprocess.DEVNULL,
                                            stdout=stdout, stderr=stderr, check=False)
                else:
                    with Path(stdin_path).open("rb") as request:
                        result = subprocess.run(args, cwd=cwd, env=self.env, stdin=request,
                                                stdout=stdout, stderr=stderr, check=False)
                entry["exit_code"] = result.returncode
        finally:
            entry["finished_utc"] = now()
            for stream in (out, err):
                if stream.is_file():
                    entry[stream.suffix[1:] + "_sha256"] = digest(stream)
            self.flush()
        if result.returncode:
            raise subprocess.CalledProcessError(result.returncode, args)
        return out


def export(journal, repo, treeish, dest, tree):
    """Extract regular blobs only, then bind each to its Git object ID."""
    dest.mkdir()
    archive = journal.run(repo, dest.name + "-archive", "git", "archive", "--format=tar", treeish)
    hashes = {}
    with tarfile.open(archive, "r:") as tar:
        for entry in tar:
            rel = PurePosixPath(entry.name)
            require(not rel.is_absolute() and ".." not in rel.parts and
                    not {".git", ".lake"}.intersection(rel.parts), f"invalid path {entry.name}")
            path = dest / rel
            if entry.isdir():
                path.mkdir(parents=True, exist_ok=True)
                continue
            require(entry.isfile() and entry.name in tree, f"invalid archive entry {entry.name}")
            require(not entry.name.endswith((".olean", ".ilean", ".olean.private", ".olean.server")),
                    f"precompiled artifact {entry.name}")
            path.parent.mkdir(parents=True, exist_ok=True)
            data = tar.extractfile(entry).read()
            expected = tree[entry.name]
            algo = "sha1" if len(expected) == 40 else "sha256"
            actual = hashlib.new(algo, f"blob {len(data)}\0".encode() + data).hexdigest()
            require(expected == actual, f"archive differs from commit: {entry.name}")
            with path.open("xb") as f:
                f.write(data)
            path.chmod(0o755 if entry.mode & 0o111 else 0o644)
            hashes[entry.name] = hashlib.sha256(data).hexdigest()
    require(hashes.keys() == tree.keys(), "incomplete archive")
    return hashes


def recheck(path, expected):
    for rel, sha in expected.items():
        p = path / rel
        require(p.is_file() and not p.is_symlink() and digest(p) == sha, f"source changed: {rel}")
    for root, dirs, files in os.walk(path):
        if Path(root) == path and ".lake" in dirs:
            dirs.remove(".lake")
        for file in files:
            rel = str((Path(root) / file).relative_to(path))
            if file.endswith(".lean"):
                require(rel in expected, f"unexpected Lean file: {rel}")


def declared_guards(path):
    """Resolve exact public theorem/lemma declarations, including nested namespaces."""
    scope = []
    declarations = {}
    for i, line in enumerate(path.read_text().splitlines(), 1):
        ns = re.match(r"^namespace\s+([^\s]+)", line)
        if ns:
            scope.append(ns[1])
        fin = re.match(r"^end\s+([^\s]+)", line)
        if fin and scope and fin[1] == scope[-1]:
            scope.pop()
        m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([^ :({\[]+)", line)
        if m:
            require(scope, f"unnamespaced theorem: {path.name}:{i}")
            declarations[i] = ".".join([*scope, m[1]])
    return declarations


def audit_source(project, files, config):
    """Check every new public declaration, both exact inherited matrix modules,
    and the entire original author audit occurrence ledger."""
    names = list(config["theorem_names"])
    modules = ["Solution", "R529"]
    groups = strict_json((project / "scripts/auxiliary.json").read_bytes())
    actual = set()
    for group in groups:
        module, rel = group["module"], group["source"]
        require(rel == module.replace(".", "/") + ".lean" and rel in files
                and len(group["names"]) == len(group["lines"]), "invalid guard group")
        modules.append(module)
        declarations = declared_guards(project / rel)
        for name, line in zip(group["names"], group["lines"]):
            require(re.fullmatch(NAME, name) and 0 < line, "invalid guard location")
            if group["kind"] == "new":
                require(declarations.get(line) == name,
                        f"new guard mismatches original declaration: {rel}:{line}")
            else:
                require(group["kind"] == "inherited" and files[rel] == group["source_sha256"],
                        f"changed inherited guard location: {rel}:{line}")
            require((rel,line,name) not in actual, "repeated guard record")
            actual.add((rel,line,name))
            names.append(name)
    for rel in files:
        if rel.startswith(("R529/", "R450/")) and rel.endswith(".lean"):
            for i,name in declared_guards(project / rel).items():
                require((rel,i,name) in actual, f"missing theorem audit: {rel}:{i}")
    ledger = strict_json((project / "scripts/author-guard-ledger.json").read_bytes())
    require(len(ledger) == 481 and len({(r["source"], r["line"], r["name"]) for r in ledger}) == 481,
            "original author audit occurrence count mismatch")
    require(all(r["name"] in names for r in ledger), "missing original named audit")
    modules = list(dict.fromkeys(modules))
    names = list(dict.fromkeys(names))
    source = "".join(f"import {m}\n" for m in modules)
    source += "".join(f"#check {n}\n" for n in names)
    return source, modules, names


def check_axiom_batch(raw, names, allowed):
    """Strict official collect-axioms JSON; exact one result per resolved name."""
    rows = strict_json(raw)
    require(isinstance(rows, list) and len(rows) == len(names), "wrong batch guard count")
    found = {}
    for name, values in zip(names, rows):
        require(isinstance(values, list) and all(isinstance(x,str) for x in values)
                and len(values) == len(set(values)) and set(values) <= set(allowed),
                f"forbidden or malformed axioms for {name}: {values}")
        found[name] = values
    require(len(found) == len(names), "duplicate name in batch")
    return found


def check_dependencies(j, path, prefix):
    packages = strict_json((path / "lake-manifest.json").read_bytes())["packages"]
    require(canonical_hash(packages) == PACKAGES_SHA256, "dependency manifest changed")
    locked = {}
    for package in packages:
        name = package["name"]
        dep = path / ".lake" / "packages" / name
        head = j.run(dep, prefix + "-rev-" + name, "git", "rev-parse", "HEAD").read_text().strip()
        require(head == package["rev"], f"wrong revision for {name}")
        require(not j.run(dep, prefix + "-diff-" + name, "git", "status", "--porcelain",
                          "--untracked-files=no").stat().st_size, f"modified dependency {name}")
        locked[name] = head
    require(locked["mathlib"] == MATHLIB, "wrong mathlib build")
    require(not any((path / ".lake" / "build").rglob("*.olean*")), "prebuilt project objects")
    return locked


def verify_historical_guards(project, files, found):
    """Check the original guarded axiom lists against actual full-environment reports."""
    if "scripts/auxiliary.json" not in files:
        return 0
    checked = 0
    for group in strict_json((project / "scripts/auxiliary.json").read_bytes()):
        for guard in group.get("expected_axioms", []):
            name = guard["name"]
            require(name in group["names"] and found.get(name) == guard["axioms"],
                    f"historical axiom guard failed for {name}")
            checked += 1
    return checked


def verify(journal, project, repo):
    j = journal
    state = j.state
    rel = project.relative_to(repo).as_posix()
    commit = j.run(repo, "commit", "git", "rev-parse", "--verify", "HEAD^{commit}").read_text().strip()
    treeish = commit if rel == "." else f"{commit}:{rel}"
    state.update(commit=commit, project=rel, treeish=treeish, platform=sys.platform,
                 toolchain=TOOLCHAIN, mathlib=MATHLIB)
    clean = ("git", "status", "--porcelain=v1", "-z", "--untracked-files=all", "--", ".")
    require(not j.run(project, "status-before", *clean).stat().st_size, "dirty project")
    listing = j.run(repo, "tree", "git", "ls-tree", "-rz", treeish).read_bytes()
    tree = {}
    for item in listing.rstrip(b"\0").split(b"\0"):
        info, name = item.decode("utf-8").split("\t", 1)
        mode, kind, oid = info.split()
        require(mode in ("100644", "100755") and kind == "blob", f"unsupported Git entry: {name}")
        tree[name] = oid
    first, second = j.output / "build", j.output / "comparison"
    files = export(j, repo, treeish, first, tree)
    require(files == export(j, repo, treeish, second, tree), "inconsistent Git exports")
    require(digest(Path(__file__).resolve()) == files["scripts/verify.py"], "verifier drift")
    save(j.output / "sources.json", files)
    state["files_sha256"] = canonical_hash(files)
    state["pins_sha256"] = {k: files[k] for k in
                            ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json")}
    config, counts = preflight(first, files)
    save(j.output / "module-lines.json", counts)
    state.update(module_count=len(counts), max_lines=max(counts.values()),
                 theorem_names=config["theorem_names"])
    require(sys.platform in ("linux", "darwin") and os.geteuid() != 0,
            "run unprivileged on Linux or macOS")
    sandbox = "bwrap" if sys.platform == "linux" else "sandbox-exec"
    require(shutil.which(sandbox, path=j.env.get("PATH")), f"missing sandbox: {sandbox}")
    version = j.run(first, "lean-version", "lean", "--version").read_text()
    require(re.search(r"\bversion 4\.38\.0-rc2(?:\b|,)", version), "unexpected Lean version")
    j.run(first, "lake-version", "lake", "--version")
    j.run(first, "cache", "lake", "exe", "cache", "get")
    state["build_pins"] = check_dependencies(j, first, "build")
    j.run(first, "build", "lake", "build")
    # Audits may import the root library without being imported by it.
    j.run(first, "all-modules", "lake", "build", *sorted(counts))
    recheck(first, files)
    audit = j.output / "Audit.lean"
    source, modules, names = audit_source(first, files, config)
    audit.write_text(source, encoding="utf-8")
    state["audit_sha256"] = digest(audit)
    j.run(first, "audit-name-check", "lake", "env", "lean", str(audit))
    search_path = j.run(first, "audit-search-path", "lake", "env", "printenv", "LEAN_PATH").read_text().strip().split(os.pathsep)
    prefix = Path(j.run(first, "audit-lean-prefix", "lean", "--print-prefix").read_text().strip())
    search_path.append(str(prefix / "lib/lean"))
    request = j.output / "axioms-request.json"
    request.write_text(json.dumps({"imports":[{"module":m,"importAll":False,"isExported":True,"isMeta":False} for m in modules],
        "searchPath":list(dict.fromkeys(search_path)), "consts":names}, ensure_ascii=False, separators=(",",":")) + "\n", encoding="utf-8")
    # The pinned official command imports the private data; it shares its exact
    # axiom-traversal cache across all constants. Nothing is built or downloaded.
    result = Journal.run(j, first, "axioms-batch", "lake", "collect-axioms",
                         str(audit), "--no-build", "--no-cache", stdin_path=request)
    found = check_axiom_batch(result.read_bytes(), names, config["permitted_axioms"])
    state["historical_guards"] = verify_historical_guards(first, files, found)
    save(j.output / "axioms.json", found)
    state["axioms_checked"] = len(config["theorem_names"])
    state["auxiliary_checked"] = len(found) - state["axioms_checked"]
    state["all_unique_guards"] = len(found)
    state["inherited_guard_occurrences"] = sum(len(g["names"]) for g in strict_json((first/"scripts/auxiliary.json").read_bytes()) if g["kind"]=="inherited")
    recheck(first, files)
    recheck(second, files)
    require(not os.path.lexists(second / ".lake"), "Comparator requires a fresh project")
    j.run(second, "comparison-cache", "lake", "exe", "cache", "get")
    state["comparison_pins"] = check_dependencies(j, second, "comparison")
    recheck(second, files)
    # Lake's macOS sandbox hides home directories. Resolve Git in the installed
    # system tools before looking in user-specific PATH entries.
    if sys.platform == "darwin":
        standard = ["/opt/homebrew/bin", "/Library/Developer/CommandLineTools/usr/bin",
                    "/usr/bin", "/bin", "/usr/sbin", "/sbin"]
        lake = shutil.which("lake", path=j.env["PATH"])
        require(lake, "Lake not found")
        j.env["PATH"] = os.pathsep.join([str(Path(lake).parent), *standard, j.env["PATH"]])
    raw = j.run(second, "comparator", "lake", "comparator", "--paranoid", "--json")
    state["comparator"] = check_comparator(raw.read_bytes(), config)
    recheck(second, files)
    require(j.run(repo, "commit-after", "git", "rev-parse", "HEAD").read_text().strip() == commit,
            "HEAD changed during verification")
    require(not j.run(project, "status-after", *clean).stat().st_size, "project changed during verification")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("new_output_directory", type=Path)
    options = parser.parse_args()
    project = Path(__file__).resolve().parents[1]
    try:
        repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                    cwd=project, env={k: v for k,v in os.environ.items() if not k.startswith("GIT_")},
                    text=True).strip()).resolve()
        output = options.new_output_directory.expanduser().absolute()
        require(not os.path.lexists(output), "output already exists")
        output = output.resolve()
        require(not output.is_relative_to(repo), "output must be outside the repository")
        output.mkdir(mode=0o700)
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        parser.error(str(e))
    journal = Journal(output)
    status = 0
    try:
        verify(journal, project, repo)
    except subprocess.CalledProcessError as e:
        status = e.returncode if 0 < e.returncode <= 255 else 1
        journal.state["error"] = str(e)
    except (Exception, KeyboardInterrupt) as e:
        status = 130 if isinstance(e, KeyboardInterrupt) else 2
        journal.state["error"] = f"{type(e).__name__}: {e}"
    journal.state.update(status="failed" if status else "accepted", exit_code=status, finished_utc=now())
    journal.flush()
    print(journal.state.get("error", "Verification accepted."), file=sys.stderr if status else sys.stdout)
    print(output / "summary.json")
    return status


if __name__ == "__main__":
    sys.exit(main())
