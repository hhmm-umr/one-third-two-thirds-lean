import Mathlib
import Conj1323.Basic

/-!
# Strict Majority Linear Extension & Full Automorphism Theorem (GHP87)

We prove two foundational structural theorems for the 1/3–2/3 conjecture, with zero `sorry`:

1. `majority_no_triangle` & `majority_isStrictTotalOrder`:
   If `P` has no balanced pair (`¬ HasBalancedPair P`), then the strict majority relation
   `x ≺_maj y ↔ compProb P x y > 2/3` is a strict total order on `P` extending `<` in `P`.
2. `hasBalancedPair_of_nontrivial_aut` (Graham–Hoffman–Piranian / Peczarski):
   Every finite poset `P` admitting ANY nontrivial order automorphism `φ : P ≃o P` (`φ ≠ .refl P`)
   satisfies `HasBalancedPair P` (strictly stronger than the swap/involution case `R2.H1`!).
3. `hasBalancedPair_of_swap_aut`:
   Direct corollary: if `φ x = y` and `φ y = x` (`x ≠ y`), then `compProb P x y = 1/2`.
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- For any three elements `a, b, c : P`, the three comparison probabilities around a cycle
satisfy `compProb P a b + compProb P b c + compProb P c a ≤ 2`. -/
lemma compProb_cycle_le_two (a b c : P) :
    compProb P a b + compProb P b c + compProb P c a ≤ 2 := by
  classical
  have hfin : (linExtSet P).Finite := linExtSet_finite P
  let S : Finset (OrderHom P ℕ) := hfin.toFinset
  have hScard : (S.card : ℚ) = ((linExtSet P).ncard : ℚ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  have hpos : (0 : ℚ) < (S.card : ℚ) := by
    rw [hScard]; exact Nat.cast_pos.mpr (linExtSet_ncard_pos P)
  have hfilt : ∀ x y : P,
      ({σ ∈ linExtSet P | σ x < σ y}.ncard : ℕ) = (S.filter fun σ => σ x < σ y).card := by
    intro x y
    have hsub : {σ ∈ linExtSet P | σ x < σ y}.Finite := hfin.subset fun _ h => h.1
    rw [Set.ncard_eq_toFinset_card _ hsub]
    congr 1
    ext σ
    simp [S]
  unfold compProb
  rw [hfilt a b, hfilt b c, hfilt c a, ← hScard, ← add_div, ← add_div, div_le_iff₀ hpos]
  -- Pointwise: on each σ ∈ S, at most 2 of (σ a < σ b, σ b < σ c, σ c < σ a) hold!
  have hsum :
      (S.filter fun σ => σ a < σ b).card + (S.filter fun σ => σ b < σ c).card +
        (S.filter fun σ => σ c < σ a).card ≤ 2 * S.card := by
    have hind : ∀ p : (OrderHom P ℕ) → Prop, [DecidablePred p] →
        (S.filter p).card = ∑ σ ∈ S, if p σ then 1 else 0 := by
      intro p _; rw [Finset.sum_boole, Nat.cast_id]
    rw [hind, hind, hind, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      ∑ σ ∈ S, ((if σ a < σ b then 1 else 0) + (if σ b < σ c then 1 else 0) +
          (if σ c < σ a then 1 else 0))
        ≤ ∑ _σ ∈ S, 2 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          split_ifs <;> omega
      _ = 2 * S.card := by simp [mul_comm]
  exact_mod_cast hsum

/-- Strict majority relation `x ≺_maj y ↔ compProb P x y > 2/3`. -/
def MajLt (P : Type*) [Finite P] [PartialOrder P] (x y : P) : Prop :=
  (2 / 3 : ℚ) < compProb P x y

/-- If `P` has no balanced pair, then for every `x ≠ y`, either `MajLt P x y` or `MajLt P y x`. -/
lemma majLt_dichotomy (hno : ¬ HasBalancedPair P) {x y : P} (hxy : x ≠ y) :
    MajLt P x y ∨ MajLt P y x := by
  have h1 : compProb P x y ∉ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) := fun h => hno ⟨x, y, h⟩
  have hsum := compProb_add_swap hxy
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
  rcases h1 with hlt | hgt
  · right; unfold MajLt; linarith
  · left; exact hgt

/-- `MajLt` is irreflexive. -/
lemma majLt_irrefl (x : P) : ¬ MajLt P x x := by
  unfold MajLt compProb
  have hemp : {σ ∈ linExtSet P | σ x < σ x} = ∅ := by ext σ; simp
  rw [hemp, Set.ncard_empty]
  norm_num

/-- `MajLt` is asymmetric. -/
lemma majLt_asymm {x y : P} (h : MajLt P x y) : ¬ MajLt P y x := by
  intro h2
  have hne : x ≠ y := fun heq => majLt_irrefl x (heq ▸ h)
  have hsum := compProb_add_swap hne
  unfold MajLt at h h2
  linarith

/-- If `P` has no balanced pair, `MajLt` is transitive (no majority 3-cycles!). -/
lemma majLt_trans (hno : ¬ HasBalancedPair P) {a b c : P}
    (hab : MajLt P a b) (hbc : MajLt P b c) : MajLt P a c := by
  have hac_ne : a ≠ c := by
    rintro rfl
    exact majLt_asymm hab hbc
  rcases majLt_dichotomy hno hac_ne with hac | hca
  · exact hac
  · exfalso
    have hcyc := compProb_cycle_le_two a b c
    unfold MajLt at hab hbc hca
    linarith

/-- `MajLt` extends the strict partial order `<` of `P`. -/
lemma majLt_of_lt {x y : P} (hxy : x < y) : MajLt P x y := by
  unfold MajLt
  rw [compProb_eq_one_of_lt hxy]
  norm_num

/-- Order automorphisms preserve `MajLt`. -/
lemma majLt_orderIso {φ : P ≃o P} {x y : P} : MajLt P (φ x) (φ y) ↔ MajLt P x y := by
  unfold MajLt
  rw [compProb_orderIso φ x y]

/-- Every order-preserving permutation of a finite strict total order is the identity!
(Proof: compare the cardinalities of strict lower sets `{z | r z x}`.) -/
private lemma eq_of_preserves_strict_total {α : Type*} [Fintype α]
    (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a)
    (htr : ∀ a b c, r a b → r b c → r a c)
    (htot : ∀ a b, a ≠ b → r a b ∨ r b a)
    (φ : α ≃ α) (hφ : ∀ a b, r (φ a) (φ b) ↔ r a b) :
    ∀ x, φ x = x := by
  -- For any x, `S(x) = {z | r z x}` is mapped bijectively onto `S(φ x)` by `φ`,
  -- so `card (S x) = card (S (φ x))`. On a strict total order, `r a b → card (S a) < card (S b)`.
  let rank : α → ℕ := fun x => (Finset.univ.filter fun z => r z x).card
  have hrank_strict : ∀ a b, r a b → rank a < rank b := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact htr z a b hz hab
    · intro heq
      have ha_in : a ∈ Finset.univ.filter fun z => r z b := by simp [hab]
      rw [← heq] at ha_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
      exact hirr a ha_in
  have hrank_eq : ∀ x, rank (φ x) = rank x := by
    intro x
    refine Finset.card_bij (fun z _ => φ.symm z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hφ (φ.symm z) x).mp (by simpa using hz)
    · intro z1 _ z2 _ h; exact φ.symm.injective h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨φ z, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hφ z x).mpr hz
  intro x
  by_contra hne
  rcases htot (φ x) x hne with h1 | h2
  · have := hrank_strict (φ x) x h1; rw [hrank_eq] at this; omega
  · have := hrank_strict x (φ x) h2; rw [hrank_eq] at this; omega

/-- **Full Automorphism Theorem (GHP87)**:
Every finite partial order `P` admitting ANY nontrivial order automorphism `φ : P ≃o P`
(`∃ x, φ x ≠ x`) satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_nontrivial_aut (φ : P ≃o P) (hnt : ∃ x : P, φ x ≠ x) :
    HasBalancedPair P := by
  classical
  by_contra hno
  let _ : Fintype P := Fintype.ofFinite P
  have hid := eq_of_preserves_strict_total (MajLt P)
    majLt_irrefl (fun _ _ _ => majLt_trans hno) (fun _ _ => majLt_dichotomy hno)
    φ.toEquiv (fun a b => majLt_orderIso (φ := φ))
  obtain ⟨x, hx⟩ := hnt
  exact hx (hid x)

/-- Direct sharp version for a swapping automorphism: `φ x = y`, `φ y = x`, `x ≠ y`
implies `compProb P x y = 1/2`. -/
theorem compProb_eq_half_of_swap (φ : P ≃o P) {x y : P} (hxy : x ≠ y)
    (h1 : φ x = y) (h2 : φ y = x) : compProb P x y = 1 / 2 := by
  have heq : compProb P y x = compProb P x y := by
    simpa [h1, h2] using compProb_orderIso φ x y
  have hsum := compProb_add_swap hxy
  linarith

/-- Upstream-compatible form of the Full Automorphism Theorem (strictly generalizing `R2.H1`). -/
theorem upstream_of_nontrivial_aut (P : Type) [Finite P] [PartialOrder P]
    (φ : P ≃o P) (hnt : ∃ x : P, φ x ≠ x)
    (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream P total_ext total_ext_def).mp
    (hasBalancedPair_of_nontrivial_aut φ hnt)

end Conj1323
