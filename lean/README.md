# Lean verification

The public entry point is [OpenAIComparisonConcrete.lean](OpenAIComparisonConcrete.lean).
Its main theorem is `HilbertPolya.OpenAIComparison.identification_from_upstream_comparison`.

With Git and Elan installed, run from this directory.

```sh
lake exe cache get
lake build OpenAIComparisonConcrete
```

The toolchain and manifest pin Lean 4.34.1 and Mathlib. The OAI directory contains
the import closure from the existing comparison build, based on OpenAI math commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.
The bundled OAI proof files were copied byte for byte. The [release build](../docs/audit/release-build.json) compiled all 1,344 project modules in an isolated directory with a fresh build tree on Windows. The cache command reused previously downloaded Mathlib artifacts and the dependency checkouts came from local Git clones verified against the manifest. The theorem build took about an hour on the test machine. Allow extra time for downloads and cache extraction on a first run.

## Reproduce the audit

After the build, run the following in `lean/`. The driver prints the axiom reports for the identification and both prime inputs, then writes the declarations reachable from those roots. Choose an unused output filename if you need to preserve a previous export.

**PowerShell**

```powershell
$env:HP_GRAPH = "identification.jsonl"
lake env lean OpenAIIdentificationConstants.lean
python ../scripts/check_release.py --graph identification.jsonl
```

**macOS or Linux**

```sh
HP_GRAPH=identification.jsonl lake env lean OpenAIIdentificationConstants.lean
python3 ../scripts/check_release.py --graph identification.jsonl
```

The optional Python check compares the roots, declaration count and exact file digest with the [recorded result](../docs/audit/kernel-summary.json). A different serialization can change the digest. A match establishes reproducibility of that export, not independent mathematical review.

To check the complete collection of supplied spectral modules, including results beyond the dependencies of the combined statement, run `lake build Spectral`.
