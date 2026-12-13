import Mathlib
import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.ABC.Effective.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Bridge Audit: OpenAI `abc` (`OAI.NumberTheory.ABC`) vs. Alpöge `AbcInequalityRationals`

This file imports the real `OAI.NumberTheory.ABC.Main` and `OAI.NumberTheory.ABC.Effective.Main`
modules from `openai/math` (pinned Lean v4.34.1, Mathlib `d13f23b7`) and checks:
1. Alpöge's exact `AbcInequalityRationals` definitions and `Statement` (copied verbatim,
   without `:= sorry`).
2. Direct bridge theorems from OpenAI's proved theorems (`abc.variants.lt_constant_mul`,
   `Effective.explicit_abc_bound`, `Effective.optimal_multiplier`) to Alpöge's predicates
   (`naturalRadical`, `NaturalInequalityAt`, `Statement`) and `OAI.NumberTheory.ABC.Conjecture`.
3. Unconditional equivalence `statement_iff_optimum_le_tower` via OpenAI's `optimal_multiplier`.
4. Formal proof of the exact constant mismatch (`tower 3 (12 * n + 90) < cutoff (1 / (n + 1))`).
-/

/-! ## Part 1: Alpöge's `AbcInequalityRationals` (exact definitions & statement) -/

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

/-! ## Part 2: Definition & Hypothesis Bridge Lemmas against Real OpenAI Theorems -/

namespace AbcBridgeAudit

open AbcInequalityRationals.AbcStatement
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective

/-- Alpöge's `naturalRadical` is definitionally equal to OpenAI's `radical`. -/
theorem naturalRadical_eq_radical (m : ℕ) : naturalRadical m = radical m := by
  rfl

/-- `1 / (n + 1)` is positive in `ℝ` for every `n : ℕ`. -/
theorem eps_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
  positivity

/-- `0 < a`, `0 < b`, `a + b = c` implies `0 < c`. -/
theorem c_pos_of_add {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) : 0 < c := by
  omega

/-- Coprimality of `a` and `b` with `a + b = c` implies pairwise coprimality on `{a, b, c}`. -/
theorem coprime_pairwise_of_add {a b c : ℕ} (hcop : a.Coprime b) (hadd : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : a.Coprime c := by rw [← hadd, Nat.coprime_self_add_right]; exact hcop
  have hbc : b.Coprime c := by rw [← hadd, Nat.add_comm a b, Nat.coprime_self_add_right]; exact hcop.symm
  refine Set.Pairwise.insert ?_ (fun x hx _ => ?_)
  · refine Set.Pairwise.insert (Set.pairwise_singleton _ _) (fun x hx _ => ?_)
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hbc, hbc.symm⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hcop, hcop.symm⟩
    · exact ⟨hac, hac.symm⟩

/-- `NaturalInequalityAt` matches OpenAI's `Effective.multipliers` predicate. -/
theorem naturalInequalityAt_iff_mem_multipliers (δ K : ℝ) :
    NaturalInequalityAt δ K ↔ K ∈ multipliers δ := by
  constructor
  · intro h a b c ⟨ha, hb, hadd, hcop⟩
    rw [← naturalRadical_eq_radical]
    exact h a b c ha hb hcop hadd
  · intro h a b c ha hb hcop hadd
    rw [naturalRadical_eq_radical]
    exact h a b c ⟨ha, hb, hadd, hcop⟩

/-- OpenAI's classical `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` yields an
existential constant `K` for every `ε = 1 / (n + 1)`. -/
theorem oai_classical_gives_exists_K :
    ∀ n : ℕ, ∃ K : ℝ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) K := by
  intro n
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul (1 / ((n : ℝ) + 1)) (eps_pos n)
  refine ⟨K, fun a b c ha hb hcop hadd => ?_⟩
  rw [naturalRadical_eq_radical]
  exact (hK a b c ha hb (c_pos_of_add ha hb hadd) (coprime_pairwise_of_add hcop hadd) hadd).le

/-- OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` implies `OAI.NumberTheory.ABC.Conjecture`. -/
theorem oai_classical_gives_conjecture : OAI.NumberTheory.ABC.Conjecture := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  have h112 := hK 1 1 2 Nat.zero_lt_one Nat.zero_lt_one (by omega)
    (coprime_pairwise_of_add (Nat.coprime_one_left 1) (by omega)) (by omega)
  have hrad_pos : 0 < radical (1 * 1 * 2) := by
    unfold radical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR_pos : (0 : ℝ) < (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) := by
    have : (0 : ℝ) < (radical (1 * 1 * 2) : ℝ) := Nat.cast_pos.mpr hrad_pos
    positivity
  have hK_pos : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr (by omega : 0 < 2)).trans h112) hR_pos.le
  refine ⟨K, hK_pos, fun a b c ha hb hc hadd hcop => ?_⟩
  exact (hK a b c ha hb hc (coprime_pairwise_of_add hcop hadd) hadd).le

/-- OpenAI's `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` yields `NaturalInequalityAt`
with OpenAI's `cutoff` constant for every `n : ℕ`. -/
theorem oai_effective_gives_cutoff_inequality :
    ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (cutoff (1 / ((n : ℝ) + 1)) : ℕ) := by
  intro n a b c ha hb hcop hadd
  rw [naturalRadical_eq_radical]
  exact OAI.NumberTheory.ABC.Effective.explicit_abc_bound
    (1 / ((n : ℝ) + 1)) (eps_pos n) a b c ha hb hadd hcop

/-- OpenAI's `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` directly implies
`OAI.NumberTheory.ABC.Conjecture` with `K = cutoff ε`. -/
theorem oai_effective_gives_conjecture : OAI.NumberTheory.ABC.Conjecture := by
  intro ε hε
  refine ⟨(cutoff ε : ℝ), ?_, fun a b c ha hb _ hadd hcop => ?_⟩
  · unfold cutoff
    positivity
  · exact OAI.NumberTheory.ABC.Effective.explicit_abc_bound ε hε a b c ha hb hadd hcop

/-- Exact characterization against `OAI.NumberTheory.ABC.Effective.optimal_multiplier`:
`AbcInequalityRationals.Statement` holds iff OpenAI's `optimum` is at most Alpöge's
`tower 3 (12 * n + 90)` for every `n : ℕ`. -/
theorem statement_iff_optimum_le_tower :
    AbcInequalityRationals.Statement ↔
      ∀ n : ℕ, optimum (1 / ((n : ℝ) + 1)) ≤ (tower 3 (12 * n + 90) : ℕ) := by
  have hopt := OAI.NumberTheory.ABC.Effective.optimal_multiplier
  constructor
  · intro hS n
    have hmem : ((tower 3 (12 * n + 90) : ℕ) : ℝ) ∈ multipliers (1 / ((n : ℝ) + 1)) :=
      (naturalInequalityAt_iff_mem_multipliers _ _).mp (hS n)
    exact (hopt _ (eps_pos n)).2.2.1.2 hmem
  · intro hle n
    refine (naturalInequalityAt_iff_mem_multipliers _ _).mpr ?_
    have hopt_mem : optimum (1 / ((n : ℝ) + 1)) ∈ multipliers (1 / ((n : ℝ) + 1)) :=
      (hopt _ (eps_pos n)).2.2.1.1
    intro a b c hadm
    have h1 := hopt_mem a b c hadm
    have hrad : (0 : ℝ) ≤ (radical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right (hle n) hrad)

/-! ## Part 3: Formal Proof of the Explicit Constant Gap -/

private lemma eta_inv_eval (n : ℕ) :
    64000 / eta (1 / ((n : ℝ) + 1)) = ((64000 * (n + 3) : ℕ) : ℝ) := by
  unfold eta
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  push_cast
  field_simp
  ring

/-- OpenAI's `heightThreshold` alone already strictly exceeds Alpöge's `tower 3 (12 * n + 90)`
for every `n : ℕ`. -/
theorem tower_lt_heightThreshold (n : ℕ) :
    tower 3 (12 * n + 90) < heightThreshold (eta (1 / ((n : ℝ) + 1))) := by
  have hceil : ⌈64000 / eta (1 / ((n : ℝ) + 1))⌉₊ = 64000 * (n + 3) := by
    rw [eta_inv_eval n, Nat.ceil_natCast]
  have h0 : 12 * n + 90 < ⌈64000 / eta (1 / ((n : ℝ) + 1))⌉₊ := by
    rw [hceil]
    omega
  have h1 : tower 1 (12 * n + 90) < wittLength (eta (1 / ((n : ℝ) + 1))) := by
    change 2 ^ (12 * n + 90) < 2 ^ ⌈64000 / eta (1 / ((n : ℝ) + 1))⌉₊
    exact Nat.pow_lt_pow_right (by decide) h0
  have hw_pos : 0 < wittLength (eta (1 / ((n : ℝ) + 1))) := by
    unfold wittLength; positivity
  have h2 : tower 2 (12 * n + 90) < digitCount (eta (1 / ((n : ℝ) + 1))) := by
    change 2 ^ tower 1 (12 * n + 90) < 2 ^ ((wittLength (eta (1 / ((n : ℝ) + 1)))) ^ 50)
    exact Nat.pow_lt_pow_right (by decide) (h1.trans_le (Nat.le_self_pow (by decide) _))
  have hd_pos : 0 < digitCount (eta (1 / ((n : ℝ) + 1))) := by
    unfold digitCount; positivity
  change 2 ^ tower 2 (12 * n + 90) < 2 ^ ((digitCount (eta (1 / ((n : ℝ) + 1)))) ^ 3)
  exact Nat.pow_lt_pow_right (by decide) (h2.trans_le (Nat.le_self_pow (by decide) _))

/-- OpenAI's `cutoff (1 / (n + 1))` strictly exceeds Alpöge's `tower 3 (12 * n + 90)`
for every `n : ℕ`, so `explicit_abc_bound` yields a strictly weaker bound than Alpöge's `Statement`. -/
theorem tower_lt_cutoff (n : ℕ) :
    tower 3 (12 * n + 90) < cutoff (1 / ((n : ℝ) + 1)) := by
  unfold cutoff
  exact (tower_lt_heightThreshold n).trans (Nat.lt_pow_self (by decide))

/-- Conditional closure: if one additionally had the missing sharpness bound
`optimum (1 / (n + 1)) ≤ tower 3 (12 * n + 90)`, OpenAI's `optimal_multiplier` closes
`AbcInequalityRationals.Statement`. -/
theorem statement_of_oai_plus_missing_bound
    (hmissing : ∀ n : ℕ, optimum (1 / ((n : ℝ) + 1)) ≤ (tower 3 (12 * n + 90) : ℕ)) :
    AbcInequalityRationals.Statement :=
  statement_iff_optimum_le_tower.mpr hmissing

end AbcBridgeAudit

#print axioms AbcBridgeAudit.naturalRadical_eq_radical
#print axioms AbcBridgeAudit.eps_pos
#print axioms AbcBridgeAudit.c_pos_of_add
#print axioms AbcBridgeAudit.coprime_pairwise_of_add
#print axioms AbcBridgeAudit.naturalInequalityAt_iff_mem_multipliers
#print axioms AbcBridgeAudit.oai_classical_gives_exists_K
#print axioms AbcBridgeAudit.oai_classical_gives_conjecture
#print axioms AbcBridgeAudit.oai_effective_gives_cutoff_inequality
#print axioms AbcBridgeAudit.oai_effective_gives_conjecture
#print axioms AbcBridgeAudit.statement_iff_optimum_le_tower
#print axioms AbcBridgeAudit.tower_lt_heightThreshold
#print axioms AbcBridgeAudit.tower_lt_cutoff
#print axioms AbcBridgeAudit.statement_of_oai_plus_missing_bound

#print axioms OAI.NumberTheory.ABC.abc
#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
#print axioms OAI.NumberTheory.ABC.Effective.explicit_abc_bound
#print axioms OAI.NumberTheory.ABC.Effective.optimal_multiplier
#print axioms OAI.NumberTheory.ABC.Effective.effective_abc
