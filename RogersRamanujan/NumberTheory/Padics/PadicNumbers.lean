module

import RogersRamanujan.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-! # `p`-adic numbers
-/

@[expose] public section

namespace Padic
variable (p : ℕ) [Fact p.Prime]

theorem isTopologicallyNilpotent_p_pow_iff
    (p : ℕ) [Fact p.Prime] (n : ℤ) :
    IsTopologicallyNilpotent (p ^ n : ℚ_[p]) ↔ 0 < n := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  grw [isTopologicallyNilpotent_iff_norm_lt_one, Padic.norm_p_zpow,
    zpow_lt_one_iff_right₀ hp, neg_neg_iff_pos]

@[simp] theorem isTopologicallyNilpotent_p (p : ℕ) [Fact p.Prime] :
    IsTopologicallyNilpotent (p : ℚ_[p]) := by
  simpa using isTopologicallyNilpotent_p_pow_iff p 1

end Padic
