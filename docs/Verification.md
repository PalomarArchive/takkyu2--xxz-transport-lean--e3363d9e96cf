# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Build log](verification/build.log) ·
[Comparator log](verification/comparator.log) ·
[Checker timestamps](verification/checker.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on this standalone
repository on 2026-12-24 UTC (`19:25:09` to `19:39:13` UTC) on an arm64 macOS
host. A single clean build and declaration audit
([`scripts/verify.sh`](../scripts/verify.sh)) was followed immediately by a
dual-kernel export comparison ([`scripts/compare.sh`](../scripts/compare.sh)),
with each Lean worker restricted to a single thread. The recorded
[`docs/verification/build.log`](verification/build.log) reports the exact file
and byte counts (`197` files, `1,201,000` bytes) and `Inputs SHA256`
(`7d66a652380f9e34e28dcfc553adc34a637400e545628d5f450a58b988df27d6`) present at
both the start and the end of that build; subsequent title alignment in
`README.md`, `CITATION.cff`, `formalization.yaml`, and `docs/Proof.md` updated
the two metadata rows of
[docs/verification/sources.sha256](verification/sources.sha256) (giving the
current `Inputs SHA256` below) while leaving all 175 Lean source files
(`Lean SHA256`), `scripts/verify.sh`, `scripts/compare.sh`, `comparator.json`,
`LICENSE`, and the pinned Lake and toolchain manifests byte-for-byte unchanged,
as confirmed by `python3 -B scripts/check.py --manifest`.

## Observed timings and resource usage

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Independent `Challenge` build | 12.16 s | 6,352 jobs; expected `sorry` warnings only at the 7 statement slots |
| `Solution` and all 170 `XXZ/` modules | 551.71 s | 6,946 jobs; 171 modules built, 0 warnings |
| Module, declaration, and interface audit | 19.16 s | All 48 model declarations and 7 targets match; 5,066 distinct names audited |
| `VERIFY_JOBS=2 ./scripts/verify.sh` (total) | 600.93 s | Exit status 0; peak RSS 3,239,477,248 bytes (3.02 GiB) |
| `./scripts/compare.sh` (total) | 219.26 s | Exit status 0; peak RSS 3,208,019,968 bytes (2.99 GiB); accepted by `con-ron` and Lean |
| Combined local verification | 820.19 s | 13.67 minutes total |

The first three rows are sub-stages inside `scripts/verify.sh` timed by Python's
monotonic clock. Total wall times in rows 4–5 (`600.93 s` and `219.26 s`) use
the wrapper's start/end wall-clock markers, while macOS `/usr/bin/time -l`
reports `600.70 s` and `218.88 s` real time alongside maximum resident set
sizes (RSS); peak RSS measures a single-process high-water mark rather than the
simultaneous sum across concurrent workers or a Linux cgroup limit.

The `con-ron --jobs=2 --verified` replay took approximately **45.09 seconds**
between the start and acceptance markers recorded in
[docs/verification/checker.log](verification/checker.log) (`+111.43 s` to
`+156.52 s`, measured by line receipt timestamps and a monotonic clock from
comparator launch, which may include output buffering), followed by Lean's
default kernel replay in **62.32 seconds** (`+156.52 s` to `+218.84 s`). The
total wall time of `scripts/compare.sh` includes dependency resolution,
environment export for both `Challenge` and `Solution`, and full checking by
both `con-ron` and Lean's default kernel.

## Dependency closures and axioms

Every comparison target depends exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`). The local audit
([`scripts/Interface.lean`](../scripts/Interface.lean)) traversed the full
dependency graph of all 63,627 declarations (including Mathlib and Lean core
dependencies) reachable from the 5,066 distinct local names in `Solution`:

| Target | Total transitive declarations | Project-local declarations |
| --- | ---: | ---: |
| `XXZ.finite_response` | 38,960 | 77 |
| `XXZ.thermal_variance` | 50,176 | 403 |
| `XXZ.thermodynamic_limit` | 58,786 | 814 |
| `XXZ.transport_vanishes` | 61,539 | 3,090 |
| `XXZ.transport` | 62,702 | 4,216 |
| `XXZ.integrated_response` | 41,944 | 46 |
| `XXZ.transport_bounds` | 62,780 | 4,244 |

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) checks the Lean toolchain and
   Mathlib revision pins, canonical Apache-2.0 license text,
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff) consistency,
   [`comparator.json`](../comparator.json) exactness, file-size and line-count
   limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial def`, `implemented_by`, etc.) across all
   Lean files outside `scripts/Interface.lean` and the seven intentional
   placeholders in `Challenge.lean`, and acyclicity and full reachability of
   all 171 modules in the `Solution` import graph. The recorded manifest
   [docs/verification/sources.sha256](verification/sources.sha256) covers all
   188 verification inputs (175 Lean files plus 13 support, metadata, workflow,
   reference-output, and script files). Documentation and log updates do not
   alter this fingerprint.
2. **Single clean build.**
   After confirming that all nine pinned dependency repositories under
   `.lake/packages` are clean and match Mathlib's upstream lockfile,
   `scripts/verify.sh` moves any preexisting `.lake/build` directory outside
   the build path and builds `Challenge` and then `Solution` from an empty
   project build directory. `Challenge` is absent from the transitive import
   closure of `Solution`.
3. **Axiom audit, independent restatement, and downstream checks.**
   In parallel (`VERIFY_JOBS=2`), `scripts/verify.sh` executes:
   * [`Axioms.lean`](../Axioms.lean) on all seven comparison targets;
   * a generated `Restated.lean` file that copies all model definitions and all
     seven theorem statements from `Challenge.lean` into a fresh namespace
     `Restated` and proves each directly by applying the corresponding proved
     theorem from `Solution.lean`;
   * [`scripts/Downstream.lean`](../scripts/Downstream.lean), verifying the
     origin-centered lower bound $\widehat{M}((-w, w)) \ge c_B w^{3 + 32.5 / \lambda}$,
     the arbitrary exponent $3 + \delta$ corollary at sufficiently strong
     disorder, and explicit specialization of `Insulating` and vanishing
     Einstein limits to pure spin and pure energy currents directly from
     `Solution`; and
   * [`scripts/finite_checks.py`](../scripts/finite_checks.py), checking exact
     rational arithmetic on open XXZ chains of lengths $L = 2, 3, 4$
     ($J = 1$, $\Delta = 3/4$)—including the swap-to-Pauli bond identity,
     magnetization conservation, vanishing boundary current, exact polarization
     identity, skew-symmetry, infinite-temperature per-site spectral masses,
     variational scalar equality, and the rational bound on `exponent` at
     $\lambda = 4096$—against [`docs/finite-checks.out`](finite-checks.out).
   Every Lean check reported exclusively `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input and traverses every local kernel declaration. It audited all 5,070
   module entries covering 5,066 distinct local names in `Solution`—comprising
   3,906 distinct theorems (3,910 theorem entries across modules, with the 4
   repeated entries being compiler-generated `.eq_1` equational lemmas for
   `XXZ.lorentz`, `XXZ.F`, `XXZ.pad`, and `XXZ.evolve`, verified to share
   identical constant records), 962 definitions, 64 inductive types, 70
   constructors, and 64 recursors, with zero partial or unsafe declarations—and
   all 59 non-placeholder declarations in `Challenge` (17 theorems and 42
   definitions), confirming body-for-body equality of all 48 named model
   declarations and exact type agreement, statement-dependency checks, and
   permitted-axiom checks for all 7 targets via `Lake.Check.compareAt` and
   `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that the committed
   [`comparator.json`](../comparator.json) contains no `external_kernels` key,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
   invokes `lake comparator`. `con-ron` accepted all 61,354 exported
   declarations (alongside 30 in-process generated `Lean.Syntax` records
   recorded in [comparator.log](verification/comparator.log)), followed by
   acceptance from Lean's default kernel (`Your solution is okay!`). The
   temporary configuration file is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `Lean SHA256` (175 Lean files) | `5a0ef49ea6936c7ae440860abf16bc9e305aed41f4743875e5b6345efd0880e2` |
| `Inputs SHA256` (188 verification inputs) | `8bfcf214cb4243de911062b7f05bca0315ad837f05627d4eddeb98a07740756a` |
| Lean source inventory | 175 files, every file starting with `module`, longest file `Challenge.lean` at 297 physical lines |
| `Challenge.lean` | 297 physical lines, 14,694 bytes; 15 pinned `Mathlib.*` submodule imports |

All nine packages pinned in [`lake-manifest.json`](../lake-manifest.json) were
verified to match their exact Git commits with no tracked modifications and no
untracked `.lean` files. The only `sorry` placeholders anywhere in the project
are the seven intentional target slots in `Challenge.lean`, which produce the
seven expected warnings echoed by both the clean build and Lake Comparator.

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.10 or newer installed, and run all commands from the repository root.
Fetching the Mathlib cache is a one-time preparation step excluded from the
timed runs above.

```bash
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 /usr/bin/time -l ./scripts/verify.sh
/usr/bin/time -l ./scripts/compare.sh
```

On Linux, omit `/usr/bin/time -l` (or use `/usr/bin/time -v`). The offline
command `python3 -B scripts/check.py --manifest` checks all 188 Lean and
support file digests against
[docs/verification/sources.sha256](verification/sources.sha256) without
invoking Lean.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
at commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc/scripts/submission_contract.py),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc/scripts/verify_submission.py)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction, arXiv and MSC2020 classifications, 7 targets with 3 permitted
axioms and no `external_kernels`, verbatim Apache-2.0 `LICENSE` matching
`CITATION.cff` and `formalization.yaml`, 9 pinned packages, and 175 `module`
Lean files with `Challenge.lean` importing only 15 pinned `Mathlib.*`
submodules within both the 1,000-line / 100 KiB hard cap and the preferred
300-line / 32 KiB review surface (297 physical lines, 14,694 bytes).

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```bash
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs
rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "063828e4d5a13cb3a5f7a5f853b3c320e2d980dc"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert all(imp.startswith("Mathlib.") for imp in headers[q].imports)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
print(
    f"{e['files_checked']} Lean modules. Challenge: "
    f"{sr.physical_lines(q.read_text())} lines, {q.stat().st_size} bytes, "
    f"{len(headers[q].imports)} Mathlib imports."
)
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
Linux user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/`, the temporary directory, and
`/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which prints
`WARNING: Sandbox disabled, this run is not trustworthy.` at the top of
[comparator.log](verification/comparator.log)). Local scripts should only be
executed on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc/checker-revisions.json)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas the
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (for example on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
