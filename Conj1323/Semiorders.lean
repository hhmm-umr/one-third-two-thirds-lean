import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.StableSort
import Conj1323.StructureReductions

/-!
# Brightwell's Semiorder Theorem (1989) — Complete Zero-Sorry Proof via Stable Sorting & Pigeonhole

A finite partial order `P` is a **semiorder** (equivalently, a unit interval order) if it avoids
both `2 + 2` and `3 + 1`:
- `no_2_2`: `∀ a b c d : P, a < b → c < d → a < d ∨ c < b`
- `no_3_1`: `∀ a b c d : P, a < b → b < c → a < d ∨ d < c`

Every finite `k`-Fibonacci poset (`i < j ↔ j - i ≥ k`, of arbitrary width `k`) is a semiorder,
so this theorem overcomes the infinite Fibonacci barrier for the entire class of semiorders of
unbounded width and unbounded height!

## Proof Overview (Self-Contained, ~10-Line Pigeonhole + Stable Sorting)
1. Strong induction on `|P|`.
2. If `P` has a twin pair (`x ≠ y` with identical strict down-sets and up-sets), then
   `compProb P x y = 1/2` by `compProb_eq_half_of_twins`.
3. Otherwise `x ◁ y ↔ D(x) ⊆ D(y) ∧ U(y) ⊆ U(x)` is a linear order `x₀ ◁ x₁ ◁ ... ◁ x_{n-1}`
   with non-decreasing predecessor-count function `f : Fin n → ℕ` (`f j ≤ j`) satisfying
   `x i < x j ↔ i < f j`.
4. If `f k = k` for some `1 ≤ k < n`, then `{x i | i < k} ⊕ {x j | k ≤ j}` is a nontrivial
   ordinal sum; one side is non-total and is a semiorder of strictly smaller cardinality, so
   `hasBalancedPair_of_module` + IH finishes.
5. Otherwise `f k ≤ k - 1` for all `1 ≤ k < n` (so `f 0 = f 1 = 0`, `f (n - 1) ≤ n - 2`, and
   every adjacent pair `(x i, x (i + 1))` is incomparable!).
   For each `i < n - 1`:
   - `|L(x i, x (i+1))| + |R(x i, x (i+1))| = 1 + 1 = 2 ≤ 3`,
   - `|L(x (i+1), x i)| + |R(x (i+1), x i)| = 2 + (f (i+1) - f i) + |{k | f k = i + 1}| = 2 + c i`.
   Summing over `i = 0 .. n - 2` gives `∑ c i ≤ (n - 2) + (n - 2) = 2n - 4 < 2(n - 1)`,
   so by Pigeonhole some `i < n - 1` has `c i ≤ 1`, hence `|L| + |R| ≤ 3` in BOTH directions.
   Applying `hasBalancedPair_of_small_principal_sets` immediately gives `compProb P (x i) (x (i+1)) ∈ [1/3, 2/3]`!
-/

namespace Conj1323

open Set Finset

/-- A partial order is a **semiorder** (unit interval order) if it avoids `2 + 2` and `3 + 1`. -/
def IsSemiorder (P : Type*) [PartialOrder P] : Prop :=
  (∀ a b c d : P, a < b → c < d → a < d ∨ c < b) ∧
  (∀ a b c d : P, a < b → b < c → a < d ∨ d < c)

lemma isSemiorder_subtype {P : Type*} [PartialOrder P] (h : IsSemiorder P) (S : Set P) :
    IsSemiorder S :=
  ⟨fun a b c d hab hcd => h.1 a.1 b.1 c.1 d.1 hab hcd,
   fun a b c d hab hbc => h.2 a.1 b.1 c.1 d.1 hab hbc⟩

private theorem hasBalancedPair_of_semiorder_aux :
    ∀ n : ℕ, ∀ (P : Type*) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      ¬ Std.Total (α := P) (· ≤ ·) →
      IsSemiorder P →
      HasBalancedPair P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ hcard hnt hsemi
    classical
    -- Canonical preorder: `pre x y ↔ (∀ z, z < x → z < y) ∧ (∀ z, y < z → x < z)`
    let pre (x y : P) : Prop := (∀ z : P, z < x → z < y) ∧ (∀ z : P, y < z → x < z)
    -- Step 1: Check for a twin pair `x ≠ y` with `pre x y ∧ pre y x`!
    by_cases htwins : ∃ x y : P, x ≠ y ∧ pre x y ∧ pre y x
    · obtain ⟨x, y, hxy, h1, h2⟩ := htwins
      have hnot_le1 : ¬ x ≤ y := by
        intro hle
        have hlt : x < y := lt_of_le_of_ne hle hxy
        exact lt_irrefl x (h2.1 x hlt)
      have hnot_le2 : ¬ y ≤ x := by
        intro hle
        have hlt : y < x := lt_of_le_of_ne hle hxy.symm
        exact lt_irrefl y (h1.1 y hlt)
      have htwin_cond : ∀ z : P, z ≠ x → z ≠ y → (z < x ↔ z < y) ∧ (x < z ↔ y < z) :=
        fun z _ _ => ⟨⟨h1.1 z, h2.1 z⟩, ⟨h2.2 z, h1.2 z⟩⟩
      refine ⟨x, y, ?_⟩
      rw [compProb_eq_half_of_twins hxy hnot_le1 hnot_le2 htwin_cond]
      norm_num
    · -- Twin-free! So `pre` is a LinearOrder on `P`!
      push Not at htwins
      have hpre_refl : ∀ x : P, pre x x := fun _ => ⟨fun _ h => h, fun _ h => h⟩
      have hpre_trans : ∀ x y z : P, pre x y → pre y z → pre x z := fun _ _ _ h1 h2 =>
        ⟨fun w hw => h2.1 w (h1.1 w hw), fun w hw => h1.2 w (h2.2 w hw)⟩
      have hpre_antisymm : ∀ x y : P, pre x y → pre y x → x = y := by
        intro x y h1 h2
        by_contra hne
        exact htwins x y hne h1 h2
      have hpre_total : ∀ x y : P, pre x y ∨ pre y x := by
        intro x y
        -- First: down-sets are comparable (from no 2+2)
        have hD : (∀ z : P, z < x → z < y) ∨ (∀ z : P, z < y → z < x) := by
          by_contra h
          push Not at h
          obtain ⟨⟨a, hax, hnay⟩, ⟨b, hby, hnbx⟩⟩ := h
          rcases hsemi.1 a x b y hax hby with had | hcb
          · exact hnay had
          · exact hnbx hcb
        -- Second: up-sets are comparable (from no 2+2)
        have hU : (∀ z : P, y < z → x < z) ∨ (∀ z : P, x < z → y < z) := by
          by_contra h
          push Not at h
          obtain ⟨⟨c, hyc, hnxc⟩, ⟨d, hxd, hnyd⟩⟩ := h
          rcases hsemi.1 x d y c hxd hyc with hxc | hyd
          · exact hnxc hxc
          · exact hnyd hyd
        rcases hD with hD1 | hD2 <;> rcases hU with hU1 | hU2
        · exact Or.inl ⟨hD1, hU1⟩
        · -- D(x) ⊆ D(y) and U(x) ⊆ U(y): by no 3+1, either D(y) ⊆ D(x) or U(y) ⊆ U(x)!
          by_cases hDrev : ∀ z : P, z < y → z < x
          · exact Or.inr ⟨hDrev, hU2⟩
          · push Not at hDrev
            obtain ⟨a, hay, hnax⟩ := hDrev
            left
            refine ⟨hD1, fun c hyc => ?_⟩
            rcases hsemi.2 a y c x hay hyc with hax | hxc
            · exact absurd hax hnax
            · exact hxc
        · -- D(y) ⊆ D(x) and U(y) ⊆ U(x): symmetric by no 3+1!
          by_cases hDrev : ∀ z : P, z < x → z < y
          · exact Or.inl ⟨hDrev, hU1⟩
          · push Not at hDrev
            obtain ⟨a, hax, hnay⟩ := hDrev
            right
            refine ⟨hD2, fun c hxc => ?_⟩
            rcases hsemi.2 a x c y hax hxc with hay | hyc
            · exact absurd hay hnay
            · exact hyc
        · exact Or.inr ⟨hD2, hU2⟩
      let linPre : LinearOrder P :=
        { le := pre
          lt := fun a b => pre a b ∧ ¬ pre b a
          le_refl := hpre_refl
          le_trans := hpre_trans
          le_antisymm := hpre_antisymm
          lt_iff_le_not_ge := fun _ _ => Iff.rfl
          le_total := hpre_total
          toDecidableLE := Classical.decRel _ }
      -- Enumerate P as `x : Fin n → P` in `linPre` order!
      let e := @Fintype.orderIsoFinOfCardEq P linPre _ n hcard
      let eEq : Fin n ≃ P := e.toEquiv
      let x : Fin n → P := fun i => eEq i
      have hx_pre : ∀ i j : Fin n, i ≤ j → pre (x i) (x j) := fun i j hij => e.map_rel_iff'.mpr hij
      have hx_inj : Function.Injective x := eEq.injective
      have hx_surj : Function.Surjective x := eEq.surjective
      -- Every strict relation `x i < x j` in `P` implies `i < j`!
      have hlt_imp_idx_lt : ∀ i j : Fin n, x i < x j → i < j := by
        intro i j hij
        have hpr : pre (x i) (x j) := ⟨fun z h => lt_trans h hij, fun z h => lt_trans hij h⟩
        have hle : i ≤ j := e.map_rel_iff'.mp hpr
        have hne : i ≠ j := fun h => lt_irrefl (x i) (h ▸ hij)
        exact lt_of_le_of_ne hle hne
      -- Define `f (j : Fin n) : ℕ := |{i : Fin n | x i < x j}|`!
      let f (j : Fin n) : ℕ := (Finset.univ.filter fun i : Fin n => x i < x j).card
      -- Exact characterization: `x i < x j ↔ i.1 < f j`!
      have hlt_iff_f : ∀ i j : Fin n, x i < x j ↔ i.1 < f j := by
        intro i j
        let F : Finset (Fin n) := Finset.univ.filter fun k : Fin n => x k < x j
        have hdown : ∀ k1 k2 : Fin n, k1 ≤ k2 → k2 ∈ F → k1 ∈ F := by
          intro k1 k2 h12 hk2
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢
          exact (hx_pre k1 k2 h12).2 (x j) hk2
        have hF_eq : F = Finset.univ.filter fun k : Fin n => k.1 < F.card := by
          have hsub : ∀ k : Fin n, k ∈ F → k.1 < F.card := by
            intro k hk
            have hIic : Finset.Iic k ⊆ F := fun r hr => hdown r k (Finset.mem_Iic.mp hr) hk
            have hc := Finset.card_le_card hIic
            rw [Fin.card_Iic] at hc; omega
          have hF_sub : F ⊆ Finset.univ.filter fun k : Fin n => k.1 < F.card :=
            fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsub k hk⟩
          have hcard_rhs : (Finset.univ.filter fun k : Fin n => k.1 < F.card).card = F.card := by
            have hle : F.card ≤ n := by simpa using Finset.card_le_univ F
            refine (Finset.card_bij (fun (k : Fin n) _ => k.1) ?_ ?_ ?_).trans (Finset.card_range F.card)
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ h; exact Fin.ext h
            · intro r hr; rw [Finset.mem_range] at hr
              exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
          exact Finset.eq_of_subset_of_card_le hF_sub (by omega)
        have hiF : i ∈ F ↔ x i < x j := by simp [F]
        rw [← hiF, hF_eq]
        simp [f, F]
      -- `f` is monotone and `f j ≤ j.1`!
      have hf_mono : ∀ j1 j2 : Fin n, j1 ≤ j2 → f j1 ≤ f j2 := by
        intro j1 j2 h12
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hx_pre j1 j2 h12).1 (x i) hi
      have hf_le_self : ∀ j : Fin n, f j ≤ j.1 := by
        intro j
        have hsub : (Finset.univ.filter fun i : Fin n => x i < x j) ⊆ Finset.Iio j := by
          intro i hi
          exact Finset.mem_Iio.mpr (hlt_imp_idx_lt i j (Finset.mem_filter.mp hi).2)
        have hc := Finset.card_le_card hsub
        rwa [Fin.card_Iio] at hc
      -- Note `n ≥ 2` (since `P` is non-total; in fact `n ≥ 3` because twin-free!)
      have hn_ge2 : 2 ≤ n := by
        by_contra hlt2
        apply hnt; refine ⟨fun a b => ?_⟩
        have hle1 : Fintype.card P ≤ 1 := by omega
        have heq : a = b := Fintype.card_le_one_iff.mp hle1 a b
        exact Or.inl (heq ▸ le_refl _)
      -- Step 2: Check for a nontrivial ordinal sum cut `∃ k : Fin n, 0 < k.1 ∧ f k = k.1`!
      by_cases hcut : ∃ k : Fin n, 0 < k.1 ∧ f k = k.1
      · obtain ⟨k, hk_pos, hfk⟩ := hcut
        let A : Set P := {p : P | (eEq.symm p).1 < k.1}
        have hord : ∀ a ∈ A, ∀ b, b ∉ A → a < b := by
          intro a ha b hb
          have ha_lt : (eEq.symm a).1 < k.1 := ha
          have hb_ge : k ≤ eEq.symm b := not_lt.mp hb
          have hfa : (eEq.symm a).1 < f (eEq.symm b) := by
            have := hf_mono k (eEq.symm b) hb_ge; omega
          have hlt := (hlt_iff_f (eEq.symm a) (eEq.symm b)).mpr hfa
          simpa [x] using hlt
        let _ : Fintype A := Fintype.ofFinite A
        let _ : Fintype (Aᶜ : Set P) := Fintype.ofFinite (Aᶜ : Set P)
        have hAne : A.Nonempty := ⟨x ⟨0, by omega⟩, by
          show (eEq.symm (eEq ⟨0, by omega⟩)).1 < k.1
          rw [eEq.symm_apply_apply]; exact hk_pos⟩
        have hBne : (Aᶜ : Set P).Nonempty := ⟨x k, by
          show ¬ (eEq.symm (eEq k)).1 < k.1
          rw [eEq.symm_apply_apply]; exact lt_irrefl _⟩
        have hA_lt : Fintype.card A < n := by
          rw [← hcard]
          obtain ⟨b, hb⟩ := hBne
          have hcompl := Fintype.card_subtype_compl (fun p : P => p ∈ A)
          have hle := Fintype.card_subtype_le (fun p : P => p ∈ A)
          have hb_pos : 0 < Fintype.card {p : P // p ∉ A} := Fintype.card_pos_iff.mpr ⟨⟨b, hb⟩⟩
          change Fintype.card {p : P // p ∈ A} < Fintype.card P; omega
        have hB_lt : Fintype.card (Aᶜ : Set P) < n := by
          rw [← hcard]
          obtain ⟨a, ha⟩ := hAne
          have hcompl := Fintype.card_subtype_compl (fun p : P => p ∈ A)
          have hle := Fintype.card_subtype_le (fun p : P => p ∈ A)
          have ha_pos : 0 < Fintype.card {p : P // p ∈ A} := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
          change Fintype.card {p : P // p ∉ A} < Fintype.card P; omega
        by_cases hAtot : Std.Total (α := A) (· ≤ ·)
        · by_cases hBtot : Std.Total (α := (Aᶜ : Set P)) (· ≤ ·)
          · exfalso; apply hnt; refine ⟨fun a b => ?_⟩
            by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
            · exact hAtot.total ⟨a, ha⟩ ⟨b, hb⟩
            · exact Or.inl (le_of_lt (hord a ha b hb))
            · exact Or.inr (le_of_lt (hord b hb a ha))
            · exact hBtot.total ⟨a, ha⟩ ⟨b, hb⟩
          · exact hasBalancedPair_of_module (isModule_of_ordinalSum_right hord)
              (ih _ hB_lt (Aᶜ : Set P) rfl hBtot (isSemiorder_subtype hsemi Aᶜ))
        · exact hasBalancedPair_of_module (isModule_of_ordinalSum_left hord)
            (ih _ hA_lt A rfl hAtot (isSemiorder_subtype hsemi A))
      · -- Step 3: Indecomposable & twin-free!
        -- So `f k ≤ k.1 - 1` for EVERY `k : Fin n` with `0 < k.1`!
        push Not at hcut
        have hf_lt : ∀ k : Fin n, 0 < k.1 → f k < k.1 := fun k hk =>
          lt_of_le_of_ne (hf_le_self k) (hcut k hk)
        have hf0 : f ⟨0, by omega⟩ = 0 := by
          have := hf_le_self ⟨0, by omega⟩; dsimp only at this; omega
        have hf1 : f ⟨1, by omega⟩ = 0 := by
          have := hf_lt ⟨1, by omega⟩ (show 0 < 1 by omega); dsimp only at this; omega
        -- Every adjacent pair `(x i, x (i+1))` is incomparable!
        have hadj_incomp : ∀ i : ℕ, ∀ hi : i + 1 < n,
            ¬ x ⟨i, by omega⟩ ≤ x ⟨i + 1, hi⟩ ∧ ¬ x ⟨i + 1, hi⟩ ≤ x ⟨i, by omega⟩ := by
          intro i hi
          constructor
          · intro hle
            have hlt : x ⟨i, by omega⟩ < x ⟨i + 1, hi⟩ :=
              lt_of_le_of_ne hle (fun h => by have := congrArg Fin.val (hx_inj h); dsimp only at this; omega)
            have h1 := (hlt_iff_f ⟨i, by omega⟩ ⟨i + 1, hi⟩).mp hlt
            have h2 := hf_lt ⟨i + 1, hi⟩ (show 0 < i + 1 by omega)
            dsimp only at h1 h2; omega
          · intro hle
            have hlt : x ⟨i + 1, hi⟩ < x ⟨i, by omega⟩ :=
              lt_of_le_of_ne hle (fun h => by have := congrArg Fin.val (hx_inj h); dsimp only at this; omega)
            have h1 := hlt_imp_idx_lt ⟨i + 1, hi⟩ ⟨i, by omega⟩ hlt
            change i + 1 < i at h1; omega
        -- Define `c i := (f (i + 1) - f i) + |{k : Fin n | f k = i + 1}|` for `i < n - 1`!
        let c (i : ℕ) : ℕ :=
          if hi : i + 1 < n then
            (f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩) + (Finset.univ.filter fun k : Fin n => f k = i + 1).card
          else 0
        -- Pigeonhole sum: `∑ i ∈ range (n - 1), c i ≤ 2 * (n - 2) < 2 * (n - 1)`!
        have hsum_c : ∑ i ∈ Finset.range (n - 1), c i < 2 * (n - 1) := by
          have hsplit : ∑ i ∈ Finset.range (n - 1), c i =
              (∑ i ∈ Finset.range (n - 1), if hi : i + 1 < n then f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩ else 0) +
              (∑ i ∈ Finset.range (n - 1), (Finset.univ.filter fun k : Fin n => f k = i + 1).card) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i + 1 < n := by rw [Finset.mem_range] at hi; omega
            simp [c, hi']
          -- Part 1: telescoping sum of `f (i+1) - f i` equals `f (n - 1) ≤ n - 2`!
          have htele : ∀ r : ℕ, ∀ hr : r < n,
              (∑ i ∈ Finset.range r, if hi : i + 1 < n then f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩ else 0) =
                f ⟨r, hr⟩ := by
            intro r
            induction r with
            | zero => intro _; simp [hf0]
            | succ r' ihr =>
              intro hr'
              rw [Finset.sum_range_succ, ihr (by omega)]
              simp only [hr', ↓reduceDIte]
              have hm : f ⟨r', by omega⟩ ≤ f ⟨r' + 1, hr'⟩ := hf_mono ⟨r', by omega⟩ ⟨r' + 1, hr'⟩ (Nat.le_succ r')
              omega
          have hpart1 : (∑ i ∈ Finset.range (n - 1),
              if hi : i + 1 < n then f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩ else 0) ≤ n - 2 := by
            rw [htele (n - 1) (by omega)]
            have := hf_lt ⟨n - 1, by omega⟩ (show 0 < n - 1 by omega)
            dsimp only at this; omega
          -- Part 2: `∑_{i=0}^{n-2} |{k | f k = i + 1}| = |{k | 1 ≤ f k ∧ f k ≤ n - 1}| ≤ n - 2`
          -- (since both `k = 0` and `k = 1` have `f k = 0`!)
          have hpart2 : (∑ i ∈ Finset.range (n - 1),
              (Finset.univ.filter fun k : Fin n => f k = i + 1).card) ≤ n - 2 := by
            let GoodK : Finset (Fin n) := Finset.univ.filter fun k : Fin n => 1 ≤ f k ∧ f k ≤ n - 1
            have hbiU : GoodK = (Finset.range (n - 1)).biUnion (fun i => Finset.univ.filter fun k : Fin n => f k = i + 1) := by
              ext k
              simp only [GoodK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨f k - 1, by omega, by omega⟩
              · rintro ⟨i, hi, hfk⟩; omega
            have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n - 1)) : Set ℕ)
                (fun i => Finset.univ.filter fun k : Fin n => f k = i + 1) := by
              intro i1 _ i2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              have e1 := (Finset.mem_filter.mp hk1).2
              have e2 := (Finset.mem_filter.mp hk2).2
              omega
            have hsum_eq : (∑ i ∈ Finset.range (n - 1),
                (Finset.univ.filter fun k : Fin n => f k = i + 1).card) = GoodK.card := by
              rw [hbiU, Finset.card_biUnion hdisj]
            rw [hsum_eq]
            have hsub : GoodK ⊆ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
              intro k hk
              have hk1 : 1 ≤ f k := (Finset.mem_filter.mp hk).2.1
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩⟩
              · intro heq; rw [heq, hf1] at hk1; omega
              · intro heq; rw [heq, hf0] at hk1; omega
            have hc := Finset.card_le_card hsub
            have h1_in : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ :=
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem h1_in, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin] at hc
            omega
          omega
        -- By Pigeonhole, there exists `i ∈ range (n - 1)` with `c i ≤ 1`!
        have hex_i : ∃ i ∈ Finset.range (n - 1), c i ≤ 1 := by
          by_contra hall
          push Not at hall
          have hlb : 2 * (n - 1) ≤ ∑ i ∈ Finset.range (n - 1), c i := by
            calc
              2 * (n - 1) = ∑ _i ∈ Finset.range (n - 1), 2 := by simp [mul_comm]
              _ ≤ ∑ i ∈ Finset.range (n - 1), c i := Finset.sum_le_sum fun i hi => hall i hi
          omega
        obtain ⟨i, hi_rng, hci⟩ := hex_i
        have hi : i + 1 < n := by rw [Finset.mem_range] at hi_rng; omega
        let xi : P := x ⟨i, by omega⟩
        let xj : P := x ⟨i + 1, hi⟩
        obtain ⟨hnot1, hnot2⟩ := hadj_incomp i hi
        -- Bound the four exclusive principal sets for `(xi, xj)`!
        -- 1. `L(xi, xj) ⊆ {xi}` (card ≤ 1)
        have hL1 : {z : P | z ≤ xi ∧ ¬ z ≤ xj}.ncard ≤ 1 := by
          have hsub : {z : P | z ≤ xi ∧ ¬ z ≤ xj} ⊆ {xi} := by
            rintro z ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · rfl
            · exfalso; exact h2 (le_of_lt ((hx_pre ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.le_succ i)).1 z hlt))
          calc
            {z : P | z ≤ xi ∧ ¬ z ≤ xj}.ncard ≤ ({xi} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton xi
        -- 2. `R(xi, xj) ⊆ {xj}` (card ≤ 1)
        have hR1 : {z : P | xj ≤ z ∧ ¬ xi ≤ z}.ncard ≤ 1 := by
          have hsub : {z : P | xj ≤ z ∧ ¬ xi ≤ z} ⊆ {xj} := by
            rintro z ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · rfl
            · exfalso; exact h2 (le_of_lt ((hx_pre ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.le_succ i)).2 z hlt))
          calc
            {z : P | xj ≤ z ∧ ¬ xi ≤ z}.ncard ≤ ({xj} : Set P).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton xj
        -- 3. `L(xj, xi) = {xj} ∪ {x r | f i ≤ r < f (i+1)}` (card ≤ 1 + (f (i+1) - f i))
        have hL2 : {z : P | z ≤ xj ∧ ¬ z ≤ xi}.ncard ≤ 1 + (f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩) := by
          let S1 : Finset P := insert xj ((Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩).image x)
          have hsub : {z : P | z ≤ xj ∧ ¬ z ≤ xi} ⊆ (S1 : Set P) := by
            rintro z ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Finset.mem_coe.mpr (Finset.mem_insert_self xj _)
            · obtain ⟨r, rfl⟩ := hx_surj z
              apply Finset.mem_coe.mpr
              apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨r, ?_, rfl⟩
              have hr1 : r.1 < f ⟨i + 1, hi⟩ := (hlt_iff_f r ⟨i + 1, hi⟩).mp hlt
              have hr2 : ¬ r.1 < f ⟨i, by omega⟩ := fun h => h2 (le_of_lt ((hlt_iff_f r ⟨i, by omega⟩).mpr h))
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega, hr1⟩
          have hle1 := Set.ncard_le_ncard hsub (Finset.finite_toSet S1)
          rw [Set.ncard_coe_finset] at hle1
          have hS1_le : S1.card ≤ 1 + (Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩).card := by
            have h1 : S1.card ≤ ((Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩).image x).card + 1 :=
              Finset.card_insert_le xj _
            have h2 := Finset.card_image_le (s := Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩) (f := x)
            omega
          have hfilt_le : (Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩).card ≤
              f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩ := by
            have hbi : (Finset.univ.filter fun r : Fin n => f ⟨i, by omega⟩ ≤ r.1 ∧ r.1 < f ⟨i + 1, hi⟩).card ≤
                (Finset.Ico (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)).card := by
              refine Finset.card_le_card_of_injOn (fun r : Fin n => r.1) ?_ ?_
              · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
              · intro r1 _ r2 _ h; exact Fin.ext h
            rwa [Nat.card_Ico] at hbi
          omega
        -- 4. `R(xj, xi) = {xi} ∪ {x k | f k = i + 1}` (card ≤ 1 + |{k | f k = i + 1}|)
        have hR2 : {z : P | xi ≤ z ∧ ¬ xj ≤ z}.ncard ≤ 1 + (Finset.univ.filter fun k : Fin n => f k = i + 1).card := by
          let S2 : Finset P := insert xi ((Finset.univ.filter fun k : Fin n => f k = i + 1).image x)
          have hsub : {z : P | xi ≤ z ∧ ¬ xj ≤ z} ⊆ (S2 : Set P) := by
            rintro z ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Finset.mem_coe.mpr (Finset.mem_insert_self xi _)
            · obtain ⟨k, rfl⟩ := hx_surj z
              apply Finset.mem_coe.mpr
              apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
              have hk1 : i < f k := (hlt_iff_f ⟨i, by omega⟩ k).mp hlt
              have hk2 : ¬ i + 1 < f k := fun h => h2 (le_of_lt ((hlt_iff_f ⟨i + 1, hi⟩ k).mpr h))
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
          have hle2 := Set.ncard_le_ncard hsub (Finset.finite_toSet S2)
          rw [Set.ncard_coe_finset] at hle2
          have hS2_le : S2.card ≤ 1 + (Finset.univ.filter fun k : Fin n => f k = i + 1).card := by
            have h1 : S2.card ≤ ((Finset.univ.filter fun k : Fin n => f k = i + 1).image x).card + 1 :=
              Finset.card_insert_le xi _
            have h2 := Finset.card_image_le (s := Finset.univ.filter fun k : Fin n => f k = i + 1) (f := x)
            omega
          omega
        have hci_val : (f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩) + (Finset.univ.filter fun k : Fin n => f k = i + 1).card ≤ 1 := by
          simpa [c, hi] using hci
        exact hasBalancedPair_of_small_principal_sets (x := xi) (y := xj) hnot1 hnot2 (by omega) (by omega)

/-- **Brightwell's Semiorder Theorem (1989)**:
Every finite non-total semiorder (avoiding `2 + 2` and `3 + 1`) satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_semiorder
    {P : Type*} [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (hsemi : IsSemiorder P) : HasBalancedPair P := by
  let _ : Fintype P := Fintype.ofFinite P
  exact hasBalancedPair_of_semiorder_aux (Fintype.card P) P rfl not_total hsemi

/-- Upstream-compatible form of Brightwell's Semiorder Theorem (1989). -/
theorem upstream_of_semiorder (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (hsemi : IsSemiorder P)
    (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream P total_ext total_ext_def).mp
    (hasBalancedPair_of_semiorder not_total hsemi)

end Conj1323
