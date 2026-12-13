# AbcBridgeAudit

Formal Lean 4 audit checking Levent Alpöge's `AbcInequalityRationals` (from his December 7, 2026 `statements_only.tar.gz` release) directly against the compiled `OAI.NumberTheory.ABC` and `OAI.NumberTheory.ABC.Effective` modules from `openai/math`, using no `sorry`, new axioms, or `native_decide`.

## Verified Results

All theorems below are checked in [`AbcBridgeAudit.lean`](AbcBridgeAudit.lean) (`SHA-256: 827128AFA653D8DD7C76C1FEA38419C97605B1790D448CD169727C6C62247DF9`) by importing the real `OAI.NumberTheory.ABC.Main` and `OAI.NumberTheory.ABC.Effective.Main` modules and checking `#print axioms`:

1. **`AbcBridgeAudit.tower_lt_cutoff`**
   ```lean
   theorem tower_lt_cutoff (n : ℕ) :
       tower 3 (12 * n + 90) < cutoff (1 / ((n : ℝ) + 1))
   ```
   Proves (via `tower_lt_heightThreshold`) that Alpöge's constant `tower 3 (12 * n + 90) = 2 ^ 2 ^ 2 ^ (12 * n + 90)` is strictly smaller than OpenAI's explicit `OAI.NumberTheory.ABC.Effective.cutoff (1 / ((n : ℝ) + 1))` for every `n : ℕ`. 
   So `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` does not give Alpöge's `AbcInequalityRationals.Statement directly`.

2. **`AbcBridgeAudit.statement_iff_optimum_le_tower`**
   ```lean
   theorem statement_iff_optimum_le_tower :
       AbcInequalityRationals.Statement ↔
         ∀ n : ℕ, optimum (1 / ((n : ℝ) + 1)) ≤ (tower 3 (12 * n + 90) : ℕ)
   ```
   Proves against `OAI.NumberTheory.ABC.Effective.optimal_multiplier` that Alpöge's verbatim `Statement` holds if and only if OpenAI's optimal multiplier `optimum (1 / (n + 1))` is at most `tower 3 (12 * n + 90)` for all `n : ℕ` (with `statement_of_oai_plus_missing_bound` isolating that exact remaining obligation).

All 18 `#print axioms` checks in [`final_lake_build.log`](final_lake_build.log) (13 audit theorems plus `OAI.NumberTheory.ABC.abc`, `abc.variants.lt_constant_mul`, `Effective.explicit_abc_bound`, `Effective.optimal_multiplier`, and `Effective.effective_abc`) depend solely on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or `[propext, Quot.sound]` for `c_pos_of_add`).

## Reproducing the Build

- **Upstream repository & commit:** `https://github.com/openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`
- **Lean toolchain (`lean/lean-toolchain`):** `leanprover/lean4:v4.34.1` (`Lean (version 4.34.1)`)
- **Mathlib pin (`lean/lakefile.lean` / `lean/lake-manifest.json`):** `d13f23b723b8a846827a245b89c10fc7d3f11612` (`d13f23b7`)

Steps from `<workdir>`:

1. Clone `openai/math` into `<workdir>\oai_repo` and check out commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (with `git config core.autocrlf false` on Windows).
2. Activate Lean `v4.34.1`, resolve Lake dependencies inside `<workdir>\oai_repo\lean`, and download the prebuilt Mathlib cache (`lake exe cache get`).
3. Copy `AbcBridgeAudit.lean` (`SHA-256: 827128AFA653D8DD7C76C1FEA38419C97605B1790D448CD169727C6C62247DF9`) to `<workdir>\oai_repo\lean\AbcBridgeAudit.lean`.
4. Add the library target line to `<workdir>\oai_repo\lean\lakefile.lean`:
   ```lean
   lean_lib AbcBridgeAudit where roots := #[`AbcBridgeAudit]
   ```
5. Run the scoped build:
   ```powershell
   lake -d '<workdir>\oai_repo\lean' build OAI.NumberTheory.ABC.Main OAI.NumberTheory.ABC.Effective.Main AbcBridgeAudit
   ```
   The full compiler output and all 18 `#print axioms` checks are saved in [`final_lake_build.log`](final_lake_build.log) (`Build completed successfully (9510 jobs).`; local workspace paths are sanitized to `<workdir>\`).

## Credits

- **Levent Alpöge:** `AbcInequalityRationals` definitions and `Statement` copied verbatim (without `:= sorry`) from his December 7, 2026 `statements_only.tar.gz` tarball (`https://alpo.ge/statements_only.tar.gz`).
- **OpenAI:** `openai/math` (`OAI.NumberTheory.ABC.Main` and `OAI.NumberTheory.ABC.Effective.Main` at `0a7d702ba75db81ba09de7600adeefcd637588c1`).
- **Darcy Thomas (`h2ocoder`):** [`h2ocoder/collatz` PR #47](https://github.com/h2ocoder/collatz/pull/47), which noted earlier that `2 ^ 2 ^ 2 ^ (12 n + 90)` is smaller than `cutoff (1 / (n + 1))` using `Prop`-level transcriptions without rebuilding `OAI`.
- **Mark Prizmic (`markprizmic1-source`):** [`markprizmic1-source/oeis-conjecture-proofs`](https://github.com/markprizmic1-source/oeis-conjecture-proofs), which compiled `OAI.NumberTheory.ABC.Main` for a weakened existential statement and noted OpenAI's effective constant is much larger than Alpöge's.
- **Wojowu:** [MathOverflow answer 519639](https://mathoverflow.net/a/519639) comparing the two towers.
- **Authorship:** Lean written with AI help (Gemini).

Small note: ## About the warnings in the log
The 11 "has local changes" warnings are expected: openai/math's lakefile applies its own `patches/<pkg>-lean4341.patch` files to these packages for Lean v4.34.1. Each package was checked against its pinned rev and its patch file, with no other changes. The NativeCommandError block is PowerShell wrapping Lake's stderr; the build exited with code 0.
