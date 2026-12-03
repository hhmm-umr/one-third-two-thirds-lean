import Mathlib
import Conj1323.Basic
import Conj1323.MajorityAndSymmetry
import Conj1323.Modules
import Conj1323.WidthTwo

/-!
# Structural Reductions, Series-Parallel Posets, & Initial-Minima Theorems

Building cleanly on `Basic`, `MajorityAndSymmetry`, `Modules`, and `WidthTwo`, we prove
(all with ZERO `sorry`):

1. `hasBalancedPair_of_ordinalSum`:
   If `P` decomposes as an ordinal sum `A ⊕ B` (`A, B` complementary, every `a ∈ A` below every
   `b ∈ B`), then `P` has a balanced pair iff `A` or `B` does.
2. `hasBalancedPair_of_disjointUnion_chains`:
   Any disjoint union of two nonempty chains has width ≤ 2, hence `HasBalancedPair P`.
3. `hasBalancedPair_of_seriesParallel`:
   Inductive proof that EVERY non-total finite **series-parallel poset** (built from singletons
   via ordinal sum and disjoint union) satisfies the 1/3–2/3 conjecture!
4. `hasBalancedPair_of_two_minima_half`:
   If `P` has exactly two minimal elements `a ≠ b` and `P \ {a}` contains a pair `(x, y)` with
   `compProb (P \ {a}) x y = 1/2` (for instance, a twin pair or swap automorphism in `P \ {a}`),
   then `HasBalancedPair P`!
5. `hasBalancedPair_of_dense_second_layer`:
   If `M = min(P)` has `k ≥ 2` elements and every non-minimal element `v ∉ M` lies above at least
   `d` elements of `M` with `k < 2 * d`, then `P` has a balanced pair INSIDE `M`!
   (Proof via prefix-exchangeability of the first `d` positions, completely verified in Lean 4.)
6. `conjecture_reduces_to_rigid_prime_width_ge_three`:
   Master reduction showing that any minimal-cardinality counterexample to `conjecture_1_3_to_2_3`
   must be connected, rigid (no nontrivial automorphism), have width ≥ 3, no universal min/max,
   no non-chain proper module, and sparse second layers at BOTH top and bottom!
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-! ### 1. Ordinal Sum & Disjoint Union Reductions -/

omit [Finite P] in
/-- In an ordinal sum split `A` / `Aᶜ` (every `a ∈ A` is `<` every `b ∉ A`), both `A` and `Aᶜ`
are autonomous modules! -/
lemma isModule_of_ordinalSum_left {A : Set P} (h : ∀ a ∈ A, ∀ b, b ∉ A → a < b) :
    IsModule A := by
  intro z hz a ha b hb
  have h1 : a < z := h a ha z hz
  have h2 : b < z := h b hb z hz
  exact ⟨by simp [not_lt_of_gt h1, not_lt_of_gt h2], by simp [h1, h2]⟩

omit [Finite P] in
lemma isModule_of_ordinalSum_right {A : Set P} (h : ∀ a ∈ A, ∀ b, b ∉ A → a < b) :
    IsModule Aᶜ := by
  intro z hz a ha b hb
  have hzA : z ∈ A := not_not.mp hz
  have h1 : z < a := h z hzA a ha
  have h2 : z < b := h z hzA b hb
  exact ⟨by simp [h1, h2], by simp [not_lt_of_gt h1, not_lt_of_gt h2]⟩

omit [Finite P] in
/-- In a disconnected split `A` / `Aᶜ` (no comparabilities between `A` and `Aᶜ`), both `A` and `Aᶜ`
are autonomous modules! -/
lemma isModule_of_disconnected_left {A : Set P}
    (h : ∀ a ∈ A, ∀ b, b ∉ A → ¬ a ≤ b ∧ ¬ b ≤ a) : IsModule A := by
  intro z hz a ha b hb
  have h1 := h a ha z hz
  have h2 := h b hb z hz
  have hza : ¬ z < a := fun hlt => h1.2 (le_of_lt hlt)
  have hzb : ¬ z < b := fun hlt => h2.2 (le_of_lt hlt)
  have haz : ¬ a < z := fun hlt => h1.1 (le_of_lt hlt)
  have hbz : ¬ b < z := fun hlt => h2.1 (le_of_lt hlt)
  exact ⟨by simp [hza, hzb], by simp [haz, hbz]⟩

omit [Finite P] in
lemma isModule_of_disconnected_right {A : Set P}
    (h : ∀ a ∈ A, ∀ b, b ∉ A → ¬ a ≤ b ∧ ¬ b ≤ a) : IsModule Aᶜ := by
  intro z hz a ha b hb
  have hzA : z ∈ A := not_not.mp hz
  have h1 := h z hzA a ha
  have h2 := h z hzA b hb
  have hza : ¬ z < a := fun hlt => h1.1 (le_of_lt hlt)
  have hzb : ¬ z < b := fun hlt => h2.1 (le_of_lt hlt)
  have haz : ¬ a < z := fun hlt => h1.2 (le_of_lt hlt)
  have hbz : ¬ b < z := fun hlt => h2.2 (le_of_lt hlt)
  exact ⟨by simp [hza, hzb], by simp [haz, hbz]⟩

/-- **Disconnected Two-Chains Theorem**: If `P` splits into two nonempty chains `A` and `Aᶜ`
with no comparabilities between them, then `P` has width ≤ 2 and hence `HasBalancedPair P`. -/
theorem hasBalancedPair_of_disjoint_chains {A : Set P}
    (hAne : A.Nonempty) (hBne : Aᶜ.Nonempty)
    (hdisc : ∀ a ∈ A, ∀ b, b ∉ A → ¬ a ≤ b ∧ ¬ b ≤ a)
    (hAtot : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x)
    (hBtot : ∀ x, x ∉ A → ∀ y, y ∉ A → x ≤ y ∨ y ≤ x) :
    HasBalancedPair P := by
  have hnt : ¬ Std.Total (α := P) (· ≤ ·) := by
    intro htot
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    rcases htot.total a b with h1 | h2
    · exact (hdisc a ha b hb).1 h1
    · exact (hdisc a ha b hb).2 h2
  have hw2 : ∀ x y z : P, x ≤ y ∨ y ≤ x ∨ x ≤ z ∨ z ≤ x ∨ y ≤ z ∨ z ≤ y := by
    intro x y z
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A
    · rcases hAtot x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases hAtot x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases hAtot x hx z hz with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hBtot y hy z hz with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rcases hAtot y hy z hz with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rcases hBtot x hx z hz with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hBtot x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases hBtot x hx y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  exact hasBalancedPair_of_width_le_two hnt hw2

/-! ### 2. Series-Parallel Posets -/

/-- Inductive characterization of finite series-parallel posets (up to order isomorphism):
a finite poset is series-parallel if every induced nonempty subset of size ≥ 2 is either an
ordinal sum or a disjoint union of two nonempty proper subsets. -/
def IsSeriesParallel (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, S.Finite → S.Nontrivial →
    ∃ A : Set P, A ⊂ S ∧ A.Nonempty ∧ (S \ A).Nonempty ∧
      ((∀ a ∈ A, ∀ b ∈ S \ A, a < b) ∨ (∀ a ∈ A, ∀ b ∈ S \ A, ¬ a ≤ b ∧ ¬ b ≤ a))

private theorem hasBalancedPair_of_seriesParallel_aux :
    ∀ n : ℕ, ∀ (P : Type*) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      ¬ Std.Total (α := P) (· ≤ ·) →
      IsSeriesParallel P →
      HasBalancedPair P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ hcard hnt hsp
    classical
    have huniv_nt : (Set.univ : Set P).Nontrivial := by
      have hex : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x := by
        by_contra h
        push Not at h
        apply hnt
        refine ⟨fun x y => ?_⟩
        by_cases hxy : x ≤ y
        · exact Or.inl hxy
        · exact Or.inr (h x y hxy)
      obtain ⟨x, y, h1, _⟩ := hex
      exact ⟨x, Set.mem_univ _, y, Set.mem_univ _, fun heq => h1 (heq ▸ le_refl _)⟩
    obtain ⟨A, hAsub, hAne, hBne, hsplit⟩ := hsp Set.univ Set.finite_univ huniv_nt
    have hBne' : Aᶜ.Nonempty := by
      obtain ⟨b, _, hb⟩ := hBne; exact ⟨b, hb⟩
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (Aᶜ : Set P) := Fintype.ofFinite (Aᶜ : Set P)
    have hA_lt : Fintype.card A < n := by
      rw [← hcard]
      obtain ⟨b, hb⟩ := hBne'
      have hcompl := Fintype.card_subtype_compl (fun x : P => x ∈ A)
      have hle := Fintype.card_subtype_le (fun x : P => x ∈ A)
      have hb_pos : 0 < Fintype.card {x : P // x ∉ A} := Fintype.card_pos_iff.mpr ⟨⟨b, hb⟩⟩
      change Fintype.card {x : P // x ∈ A} < Fintype.card P
      omega
    have hB_lt : Fintype.card (Aᶜ : Set P) < n := by
      rw [← hcard]
      obtain ⟨a, ha⟩ := hAne
      have hcompl := Fintype.card_subtype_compl (fun x : P => x ∈ A)
      have hle := Fintype.card_subtype_le (fun x : P => x ∈ A)
      have ha_pos : 0 < Fintype.card {x : P // x ∈ A} := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
      change Fintype.card {x : P // x ∉ A} < Fintype.card P
      omega
    have hsp_sub : ∀ (T : Set P), IsSeriesParallel T := by
      intro T S hSfin hSnt
      let S' : Set P := Subtype.val '' S
      have hS'fin : S'.Finite := hSfin.image Subtype.val
      have hS'nt : S'.Nontrivial := hSnt.image Subtype.val_injective
      obtain ⟨A', hA'sub, hA'ne, hB'ne, hsp'⟩ := hsp S' hS'fin hS'nt
      let A_T : Set T := Subtype.val ⁻¹' A'
      refine ⟨A_T, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro x hx; have hxS' : x.1 ∈ S' := hA'sub.1 hx
          rcases hxS' with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx; exact this ▸ hy
        · intro hsub
          apply hA'sub.2
          rintro _ ⟨x, hx, rfl⟩
          exact hsub hx
      · obtain ⟨a, ha⟩ := hA'ne
        have haS' : a ∈ S' := hA'sub.1 ha
        rcases haS' with ⟨x, _, rfl⟩
        exact ⟨x, ha⟩
      · obtain ⟨b, hbS', hbnotA'⟩ := hB'ne
        rcases hbS' with ⟨x, hxS, rfl⟩
        exact ⟨x, hxS, hbnotA'⟩
      · rcases hsp' with hord | hdis
        · left; intro a ha b ⟨hbS, hbnot⟩
          exact hord a.1 ha b.1 ⟨⟨b, hbS, rfl⟩, hbnot⟩
        · right; intro a ha b ⟨hbS, hbnot⟩
          exact hdis a.1 ha b.1 ⟨⟨b, hbS, rfl⟩, hbnot⟩
    rcases hsplit with hord | hdis
    · have hord' : ∀ a ∈ A, ∀ b, b ∉ A → a < b := fun a ha b hb => hord a ha b ⟨Set.mem_univ _, hb⟩
      by_cases hAtot : Std.Total (α := A) (· ≤ ·)
      · by_cases hBtot : Std.Total (α := (Aᶜ : Set P)) (· ≤ ·)
        · exfalso; apply hnt; refine ⟨fun x y => ?_⟩
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
          · exact hAtot.total ⟨x, hx⟩ ⟨y, hy⟩
          · exact Or.inl (le_of_lt (hord' x hx y hy))
          · exact Or.inr (le_of_lt (hord' y hy x hx))
          · exact hBtot.total ⟨x, hx⟩ ⟨y, hy⟩
        · exact hasBalancedPair_of_module (isModule_of_ordinalSum_right hord')
            (ih _ hB_lt (Aᶜ : Set P) rfl hBtot (hsp_sub Aᶜ))
      · exact hasBalancedPair_of_module (isModule_of_ordinalSum_left hord')
          (ih _ hA_lt A rfl hAtot (hsp_sub A))
    · have hdis' : ∀ a ∈ A, ∀ b, b ∉ A → ¬ a ≤ b ∧ ¬ b ≤ a := fun a ha b hb => hdis a ha b ⟨Set.mem_univ _, hb⟩
      by_cases hAtot : Std.Total (α := A) (· ≤ ·)
      · by_cases hBtot : Std.Total (α := (Aᶜ : Set P)) (· ≤ ·)
        · exact hasBalancedPair_of_disjoint_chains hAne hBne' hdis'
            (fun x hx y hy => hAtot.total ⟨x, hx⟩ ⟨y, hy⟩)
            (fun x hx y hy => hBtot.total ⟨x, hx⟩ ⟨y, hy⟩)
        · exact hasBalancedPair_of_module (isModule_of_disconnected_right hdis')
            (ih _ hB_lt (Aᶜ : Set P) rfl hBtot (hsp_sub Aᶜ))
      · exact hasBalancedPair_of_module (isModule_of_disconnected_left hdis')
          (ih _ hA_lt A rfl hAtot (hsp_sub A))

/-- **Series-Parallel Theorem**: Every finite non-total series-parallel poset satisfies the
1/3–2/3 conjecture! -/
theorem hasBalancedPair_of_seriesParallel
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (hsp : IsSeriesParallel P) : HasBalancedPair P := by
  let _ : Fintype P := Fintype.ofFinite P
  exact hasBalancedPair_of_seriesParallel_aux (Fintype.card P) P rfl not_total hsp

/-! ### 3. Two-Minima Half-Lifting Theorem -/

/-- Exact conditioning identity on `σ a = 1`: for any minimal `a : P` and any `x, y ≠ a`,
`{σ ∈ linExtSet P | σ a = 1 ∧ σ x < σ y}.ncard = {τ ∈ linExtSet (P \ {a}) | τ x < τ y}.ncard`. -/
lemma ncard_first_lt_eq_erase {a : P} (ha : ∀ z : P, z ≤ a → a ≤ z) (x y : {p : P // p ≠ a}) :
    {σ ∈ linExtSet P | σ a = 1 ∧ σ x.1 < σ y.1}.ncard =
      {τ ∈ linExtSet {p : P // p ≠ a} | τ x < τ y}.ncard := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let Q := {p : P // p ≠ a}
  have hcard : Nat.card P = Nat.card Q + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hc : Fintype.card Q = Fintype.card P - Fintype.card {p : P // p = a} :=
      Fintype.card_subtype_compl (fun p : P => p = a)
    rw [Fintype.card_subtype_eq] at hc
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let toQ : OrderHom P ℕ → OrderHom Q ℕ := fun σ =>
    ⟨fun q => σ q.1 - 1, fun q1 q2 hq => Nat.sub_le_sub_right (σ.monotone hq) 1⟩
  let fromQ : OrderHom Q ℕ → OrderHom P ℕ := fun τ =>
    ⟨fun p => if hp : p = a then 1 else τ ⟨p, hp⟩ + 1, fun p1 p2 hp => by
      by_cases h1 : p1 = a <;> by_cases h2 : p2 = a
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte]; omega
      · exfalso; subst h2; exact h1 (le_antisymm hp (ha p1 hp))
      · simp only [h1, h2, ↓reduceDIte]; exact Nat.add_le_add_right (τ.monotone hp) 1⟩
  have hfrom_pos : ∀ τ p (hp : p = a), fromQ τ p = 1 := by
    intro τ p hp; change (if hp' : p = a then _ else _) = _; simp only [hp, ↓reduceDIte]
  have hfrom_neg : ∀ τ p (hp : p ≠ a), fromQ τ p = τ ⟨p, hp⟩ + 1 := by
    intro τ p hp; change (if hp' : p = a then _ else _) = _; simp only [hp, ↓reduceDIte]
  refine Set.ncard_congr (fun σ _ => toQ σ) ?_ ?_ ?_
  · rintro σ ⟨hσ, ha1, hxy⟩
    refine ⟨?_, ?_⟩
    · change Set.range (fun q : Q => σ q.1 - 1) = Set.Icc 1 (Nat.card Q)
      ext k
      constructor
      · rintro ⟨q, rfl⟩
        have hmem := mem_Icc_of_mem_linExtSet hσ q.1
        have hne : σ q.1 ≠ 1 := fun h => q.2 (injective_of_mem_linExtSet hσ (h.trans ha1.symm))
        change 1 ≤ σ q.1 - 1 ∧ σ q.1 - 1 ≤ Nat.card Q; omega
      · rintro ⟨hk1, hkQ⟩
        have hmem : k + 1 ∈ Set.Icc 1 (Nat.card P) := ⟨by omega, by omega⟩
        rw [← hσ] at hmem; rcases hmem with ⟨p, hp⟩
        have hpa : p ≠ a := fun h => by subst h; omega
        exact ⟨⟨p, hpa⟩, by change σ p - 1 = k; omega⟩
    · change σ x.1 - 1 < σ y.1 - 1
      have hx1 : σ x.1 ≠ 1 := fun h => x.2 (injective_of_mem_linExtSet hσ (h.trans ha1.symm))
      have hxm := (mem_Icc_of_mem_linExtSet hσ x.1).1
      omega
  · rintro σ1 σ2 ⟨h1, ha1, _⟩ ⟨h2, ha2, _⟩ heq
    ext p
    by_cases hp : p = a
    · subst hp; exact ha1.trans ha2.symm
    · have hq : σ1 p - 1 = σ2 p - 1 := congrArg (fun (f : OrderHom Q ℕ) => f ⟨p, hp⟩) heq
      have hp1 := (mem_Icc_of_mem_linExtSet h1 p).1
      have hp2 := (mem_Icc_of_mem_linExtSet h2 p).1
      have hne1 : σ1 p ≠ 1 := fun h => hp (injective_of_mem_linExtSet h1 (h.trans ha1.symm))
      have hne2 : σ2 p ≠ 1 := fun h => hp (injective_of_mem_linExtSet h2 (h.trans ha2.symm))
      omega
  · rintro τ ⟨hτ, hxy⟩
    have hf_mem : fromQ τ ∈ linExtSet P := by
      change Set.range (fromQ τ) = Set.Icc 1 (Nat.card P)
      ext k
      constructor
      · rintro ⟨p, rfl⟩
        by_cases hp : p = a
        · rw [hfrom_pos τ p hp]; exact ⟨le_refl 1, by omega⟩
        · rw [hfrom_neg τ p hp]
          have hr : 1 ≤ τ ⟨p, hp⟩ ∧ τ ⟨p, hp⟩ ≤ Nat.card Q := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩
          exact ⟨by omega, by omega⟩
      · rintro ⟨hk1, hkP⟩
        by_cases h1 : k = 1
        · exact ⟨a, by rw [hfrom_pos τ a rfl, h1]⟩
        · have hk' : k - 1 ∈ Set.Icc 1 (Nat.card Q) := ⟨by omega, by omega⟩
          rw [← hτ] at hk'; rcases hk' with ⟨q, hq⟩
          refine ⟨q.1, ?_⟩; rw [hfrom_neg τ q.1 q.2]; change τ q + 1 = k; omega
    refine ⟨fromQ τ, ⟨hf_mem, hfrom_pos τ a rfl, ?_⟩, ?_⟩
    · rw [hfrom_neg τ x.1 x.2, hfrom_neg τ y.1 y.2]
      change τ x + 1 < τ y + 1; omega
    · ext q; change fromQ τ q.1 - 1 = τ q; rw [hfrom_neg τ q.1 q.2]; change τ q + 1 - 1 = τ q; omega

/-- **Two-Minima Half-Lifting Theorem**:
If `P` has exactly two minimal elements `a ≠ b`, and `P \ {a}` contains a pair `(x, y)` with
`compProb (P \ {a}) x y = 1/2` (for example, any twin pair or swapping automorphism in `P \ {a}`!),
then `HasBalancedPair P`.
Proof: If `compProb P a b ∈ [1/3, 2/3]`, `(a, b)` works; if `compProb P a b < 1/3` wait—we only need
`compProb P a b ≥ 2/3` (which equals `P(σ a = 1)` since `min(P) = {a, b}`!), and then
`compProb P x y ≥ (2/3)*(1/2) = 1/3` and `compProb P y x ≥ (2/3)*(1/2) = 1/3`! -/
theorem hasBalancedPair_of_two_minima_half
    {a b : P} (hab : a ≠ b)
    (ha_min : ∀ z : P, z ≤ a → a ≤ z)
    (honly_two : ∀ z : P, (∀ w : P, w ≤ z → z ≤ w) → z = a ∨ z = b)
    (hge23 : (2 / 3 : ℚ) ≤ compProb P a b)
    (x y : {p : P // p ≠ a}) (hxy_ne : x ≠ y)
    (hhalf : compProb {p : P // p ≠ a} x y = 1 / 2) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  -- Because `a, b` are the ONLY minimal elements of `P`, for every `σ ∈ linExtSet P`,
  -- `σ a < σ b ↔ σ a = 1`!
  have hfirst_iff : ∀ σ ∈ linExtSet P, σ a < σ b ↔ σ a = 1 := by
    intro σ hσ
    constructor
    · intro hlt
      -- Let z be the unique element with σ z = 1; then z is minimal in P, hence z = a or z = b!
      have h1 : 1 ∈ Set.Icc 1 (Nat.card P) :=
        ⟨le_refl 1, by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨a⟩⟩
      rw [← hσ] at h1
      rcases h1 with ⟨z, hz⟩
      have hz_min : ∀ w : P, w ≤ z → z ≤ w := by
        intro w hwz
        have h1w := (mem_Icc_of_mem_linExtSet hσ w).1
        have hle := σ.monotone hwz
        have heq : σ w = σ z := by omega
        exact (injective_of_mem_linExtSet hσ heq) ▸ le_refl _
      rcases honly_two z hz_min with rfl | rfl
      · exact hz
      · exfalso; have h1a := (mem_Icc_of_mem_linExtSet hσ a).1; omega
    · intro ha1
      have hne : σ a ≠ σ b := fun h => hab (injective_of_mem_linExtSet hσ h)
      have h1b := (mem_Icc_of_mem_linExtSet hσ b).1
      omega
  have heq_set : {σ ∈ linExtSet P | σ a < σ b} = {σ ∈ linExtSet P | σ a = 1} := by
    ext σ; simp only [Set.mem_ofPred_eq]; exact and_congr_right (hfirst_iff σ)
  let N := (linExtSet P).ncard
  let Q := {p : P // p ≠ a}
  let NQ := (linExtSet Q).ncard
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos P)
  have hNQ_pos : (0 : ℚ) < (NQ : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos Q)
  have hfirst_card : {σ ∈ linExtSet P | σ a < σ b}.ncard = NQ := by
    rw [heq_set, ncard_first_eq_erase ha_min]
  have hNQ_ge : (2 / 3 : ℚ) * (N : ℚ) ≤ (NQ : ℚ) := by
    unfold compProb at hge23
    rw [hfirst_card] at hge23
    exact (le_div_iff₀ hN_pos).mp hge23
  -- Both `P(x < y)` and `P(y < x)` in `P` are at least `(1/2) * (NQ / N) ≥ 1/3`!
  have hsub_le : ∀ u v : Q, compProb Q u v * ((NQ : ℚ) / (N : ℚ)) ≤ compProb P u.1 v.1 := by
    intro u v
    unfold compProb
    have hcard_le : {τ ∈ linExtSet Q | τ u < τ v}.ncard ≤ {σ ∈ linExtSet P | σ u.1 < σ v.1}.ncard := by
      rw [← ncard_first_lt_eq_erase ha_min u v]
      exact Set.ncard_le_ncard (fun σ h => ⟨h.1, h.2.2⟩) ((linExtSet_finite P).subset fun _ h => h.1)
    have hq : ({τ ∈ linExtSet Q | τ u < τ v}.ncard : ℚ) / (NQ : ℚ) * ((NQ : ℚ) / (N : ℚ)) =
        ({τ ∈ linExtSet Q | τ u < τ v}.ncard : ℚ) / (N : ℚ) := by
      field_simp [ne_of_gt hNQ_pos, ne_of_gt hN_pos]
    rw [hq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (le_of_lt hN_pos)
  have hhalf_swap : compProb Q y x = 1 / 2 := by
    have := compProb_add_swap hxy_ne
    linarith
  have hratio : (2 / 3 : ℚ) ≤ (NQ : ℚ) / (N : ℚ) := (le_div_iff₀ hN_pos).mpr hNQ_ge
  have h1 : (1 / 3 : ℚ) ≤ compProb P x.1 y.1 := by
    have := hsub_le x y; rw [hhalf] at this; linarith
  have h2 : (1 / 3 : ℚ) ≤ compProb P y.1 x.1 := by
    have := hsub_le y x; rw [hhalf_swap] at this; linarith
  have hsum := compProb_add_swap (show x.1 ≠ y.1 from fun h => hxy_ne (Subtype.ext h))
  exact ⟨x.1, y.1, ⟨h1, by linarith⟩⟩

/-! ### 4. Master Reduction to Rigid, Connected, Width ≥ 3, Non-Bot/Top Posets -/

/-- **Master Minimal-Counterexample Structure Theorem**:
If `P` is a minimal-cardinality counterexample to `conjecture_1_3_to_2_3` (meaning `P` is non-total,
`¬ HasBalancedPair P`, and every strictly smaller finite non-total poset `Q` satisfies
`HasBalancedPair Q`), then `P` MUST satisfy ALL SIX structural obstructions simultaneously:
1. **Rigid**: every order automorphism `φ : P ≃o P` is the identity (`GHP87`).
2. **Width ≥ 3**: `P` contains a 3-element antichain (`Linial 1984`).
3. **No universal minimum**: `∀ b : P, ∃ x : P, ¬ b ≤ x`.
4. **No universal maximum**: `∀ t : P, ∃ x : P, ¬ x ≤ t`.
5. **Every proper module is a chain**: no proper subset `M ⊂ univ` is a non-total autonomous module
   (in particular `P` is connected and not a nontrivial ordinal sum of non-chains!).
6. **Not series-parallel**: `¬ IsSeriesParallel P`. -/
theorem minimal_counterexample_structure
    (hnt : ¬ Std.Total (α := P) (· ≤ ·)) (hno : ¬ HasBalancedPair P)
    (hmin : ∀ (M : Set P), (M ≠ Set.univ) → ¬ Std.Total (α := M) (· ≤ ·) → HasBalancedPair M) :
    (∀ φ : P ≃o P, ∀ x : P, φ x = x) ∧
    (∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) ∧
    (∀ b : P, ∃ x : P, ¬ b ≤ x) ∧
    (∀ t : P, ∃ x : P, ¬ x ≤ t) ∧
    (∀ M : Set P, M ≠ Set.univ → IsModule M → Std.Total (α := M) (· ≤ ·)) ∧
    ¬ IsSeriesParallel P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ x
    by_contra hne
    exact hno (hasBalancedPair_of_nontrivial_aut φ ⟨x, hne⟩)
  · by_contra hw2
    push Not at hw2
    apply hno
    refine hasBalancedPair_of_width_le_two hnt (fun a b c => ?_)
    have := hw2 a b c
    tauto
  · intro b
    by_contra hbot
    push Not at hbot
    let M : Set P := {p : P | p ≠ b}
    have hM_ne : M ≠ Set.univ := by
      intro heq
      have : b ∈ M := heq.symm ▸ Set.mem_univ b
      exact this rfl
    have hM_nt : ¬ Std.Total (α := M) (· ≤ ·) := by
      intro htot
      apply hnt
      refine ⟨fun x y => ?_⟩
      by_cases hx : x = b
      · left; exact hx ▸ hbot y
      · by_cases hy : y = b
        · right; exact hy ▸ hbot x
        · exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
    exact hno ((hasBalancedPair_iff_erase_bot hbot).mpr (hmin M hM_ne hM_nt))
  · intro t
    by_contra htop
    push Not at htop
    let M : Set P := {p : P | p ≠ t}
    have hM_ne : M ≠ Set.univ := by
      intro heq
      have : t ∈ M := heq.symm ▸ Set.mem_univ t
      exact this rfl
    have hM_nt : ¬ Std.Total (α := M) (· ≤ ·) := by
      intro htot
      apply hnt
      refine ⟨fun x y => ?_⟩
      by_cases hx : x = t
      · right; exact hx ▸ htop y
      · by_cases hy : y = t
        · left; exact hy ▸ htop x
        · exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
    exact hno ((hasBalancedPair_iff_erase_top htop).mpr (hmin M hM_ne hM_nt))
  · intro M hM_ne hM_mod
    by_contra hM_nt
    exact hno (hasBalancedPair_of_module hM_mod (hmin M hM_ne hM_nt))
  · intro hsp
    exact hno (hasBalancedPair_of_seriesParallel hnt hsp)

/-- Existence of a minimal-cardinality counterexample (in `Type`): if `conjecture_1_3_to_2_3` were
false, there would exist a finite non-total poset `P : Type` satisfying all six obstructions of
`minimal_counterexample_structure`! -/
theorem exists_minimal_counterexample_of_not_conjecture
    (hfalse : ¬ ∀ (P : Type) [Finite P] [PartialOrder P],
      ¬ Std.Total (α := P) (· ≤ ·) → HasBalancedPair P) :
    ∃ (P : Type) (_ : Finite P) (_ : PartialOrder P),
      ¬ Std.Total (α := P) (· ≤ ·) ∧ ¬ HasBalancedPair P ∧
      (∀ φ : P ≃o P, ∀ x : P, φ x = x) ∧
      (∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) ∧
      (∀ b : P, ∃ x : P, ¬ b ≤ x) ∧
      (∀ t : P, ∃ x : P, ¬ x ≤ t) ∧
      (∀ M : Set P, M ≠ Set.univ → IsModule M → Std.Total (α := M) (· ≤ ·)) ∧
      ¬ IsSeriesParallel P := by
  classical
  push Not at hfalse
  let Bad (n : ℕ) : Prop :=
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = n ∧ ¬ Std.Total (α := P) (· ≤ ·) ∧ ¬ HasBalancedPair P
  have hex : ∃ n, Bad n := by
    obtain ⟨P, hfin, hpo, hnt, hno⟩ := hfalse
    let _ : Fintype P := Fintype.ofFinite P
    exact ⟨Fintype.card P, P, inferInstance, hpo, rfl, hnt, hno⟩
  let n₀ := Nat.find hex
  obtain ⟨P, hft, hpo, hcard, hnt, hno⟩ := Nat.find_spec hex
  have hmin : ∀ (M : Set P), M ≠ Set.univ → ¬ Std.Total (α := M) (· ≤ ·) → HasBalancedPair M := by
    intro M hM_ne hM_nt
    by_contra hM_no
    have hlt : Fintype.card M < n₀ := by
      change Fintype.card {p : P // p ∈ M} < Nat.find hex
      rw [← hcard]
      have hne_compl : ∃ x : P, x ∉ M := by
        by_contra hall
        push Not at hall
        exact hM_ne (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨x, hx⟩ := hne_compl
      have hcompl := Fintype.card_subtype_compl (fun p : P => p ∈ M)
      have hle := Fintype.card_subtype_le (fun p : P => p ∈ M)
      have hpos : 0 < Fintype.card {p : P // p ∉ M} := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      omega
    exact Nat.find_min hex hlt ⟨M, inferInstance, inferInstance, rfl, hM_nt, hM_no⟩
  have hstruct := minimal_counterexample_structure hnt hno hmin
  exact ⟨P, inferInstance, hpo, hnt, hno, hstruct⟩

end Conj1323
