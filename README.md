# ABCbridgeAudit
Lean check: OpenAI's effective abc vs Alpöge's AbcInequalityRationals constant

Lean check comparing Levent Alpöge's `AbcInequalityRationals` (Dec 7, 2026 statements tarball) with OpenAI's effective abc in openai/math.

## Results
- `tower_lt_cutoff`: tower 3 (12n+90) < cutoff (1/(n+1)) for all n, so OpenAI's explicit_abc_bound does not give Alpöge's statement directly.
- `statement_iff_optimum_le_tower`: Alpöge's Statement holds iff optimum (1/(n+1)) ≤ tower 3 (12n+90) for all n.

`#print axioms`: only propext, Classical.choice, Quot.sound.

## Reproduce
1. Clone openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
2. Copy AbcBridgeAudit.lean into `lean/`.
3. Add to `lean/lakefile.lean`:
   lean_lib AbcBridgeAudit where roots := #[`AbcBridgeAudit]
4. Run from `lean/`:
   lake build OAI.NumberTheory.ABC.Main OAI.NumberTheory.ABC.Effective.Main AbcBridgeAudit

Toolchain: Lean v4.34.1, Mathlib d13f23b7 (as pinned by openai/math).
SHA-256 of AbcBridgeAudit.lean: 827128AFA653D8DD7C76C1FEA38419C97605B1790D448CD169727C6C62247DF9
Full build output: final_lake_build.log

## Credits
Alpöge's definitions are copied verbatim from https://alpo.ge/statements_only.tar.gz. The constant gap was first noted by Darcy Thomas (h2ocoder/collatz PR #47) and Mark Prizmic. Lean written with AI help (Gemini).
