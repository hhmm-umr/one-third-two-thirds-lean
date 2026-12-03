import Mathlib
import Conj1323.Basic

/-!
# Statement of the 1/3–2/3 Conjecture

This module records the exact statement of the 1/3–2/3 Conjecture (Kislitsyn 1968, Fredman 1976,
Linial 1984) as a `Prop` matching `FormalConjectures.Wikipedia.conjecture_1_3_to_2_3`, together
with a proved equivalence to `Conj1323.HasBalancedPair`.

The general conjecture remains open; this repository contains no `sorry` and formalizes proved
families, structural reductions, and obstructions for minimal counterexamples.
-/

namespace Conjecture_1_3_to_2_3

/-- Exact statement of the 1/3–2/3 Conjecture matching
`FormalConjectures.Wikipedia.conjecture_1_3_to_2_3`. -/
def Statement : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·)) (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3) (2 / 3)

/-- `Conjecture_1_3_to_2_3.Statement` is equivalent to `Conj1323.HasBalancedPair P` holding for
every finite non-total poset `P : Type`. -/
theorem statement_iff :
    Statement ↔
      ∀ (P : Type) [Finite P] [PartialOrder P],
        ¬ Std.Total (α := P) (· ≤ ·) → Conj1323.HasBalancedPair P := by
  constructor
  · intro h P _ _ hnt
    exact (Conj1323.hasBalancedPair_iff_upstream P (Conj1323.linExtSet P) (fun _ => Iff.rfl)).mpr
      (h P hnt (Conj1323.linExtSet P) (fun _ => Iff.rfl))
  · intro h P _ _ hnt total_ext total_ext_def
    exact (Conj1323.hasBalancedPair_iff_upstream P total_ext total_ext_def).mp (h P hnt)

end Conjecture_1_3_to_2_3
