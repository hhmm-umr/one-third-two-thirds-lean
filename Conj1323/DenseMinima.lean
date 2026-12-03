import Mathlib
import Conj1323.Basic
import Conj1323.Modules

/-!
# Dense Second Layer (Initial Minima Exchangeability) & Dual Theorem

We prove with ZERO `sorry` (using pure natural-number weights and a single pair-swap involution):

1. `hasBalancedPair_of_dense_second_layer`:
   Let `M = {x : P | ∀ z, z ≤ x → x ≤ z}` be the set of minimal elements of `P`, with `|M| = k ≥ 2`.
   Suppose every non-minimal element `v ∉ M` lies above at least `d` members of `M`, where `k < 2 * d`.
   Then `P` has a balanced pair **inside `M`**! (Unrestricted height, width, and size of `P \ M`.)

2. `hasBalancedPair_of_dense_penultimate_layer`:
   The exact dual for maximal elements (obtained directly via `hasBalancedPair_dual`).
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- **Dense Second Layer Theorem (Prefix Exchangeability on Minimal Elements)**:
If `M` is the set of minimal elements of `P`, `|M| = k ≥ 2`, and every non-minimal element `v ∉ M`
is above at least `d` elements of `M` with `k < 2 * d`, then `HasBalancedPair P` (with a witness
inside `M`). -/
theorem hasBalancedPair_of_dense_second_layer
    (d : ℕ) (hd_pos : 0 < d)
    (hmin_card : 2 ≤ {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard)
    (hdense : {x : P | ∀ z : P, z ≤ x → x ≤ z}.ncard < 2 * d)
    (hcover : ∀ v : P, ¬ (∀ z : P, z ≤ v → v ≤ z) →
      d ≤ {m : P | (∀ z : P, z ≤ m → m ≤ z) ∧ m < v}.ncard) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let isMin (x : P) : Prop := ∀ z : P, z ≤ x → x ≤ z
  let M : Finset P := Finset.univ.filter isMin
  let k : ℕ := M.card
  have hM_ncard : {x : P | isMin x}.ncard = k := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp [M]
  have hk2 : 2 ≤ k := hM_ncard ▸ hmin_card
  have hkd : k < 2 * d := hM_ncard ▸ hdense
  -- Split on whether `d ≤ k`. If `k < d`, then NO element can be non-minimal, so `P` is an
  -- antichain of size `k ≥ 2`, and any two distinct elements are twins (`compProb = 1/2`)!
  by_cases hd_le_k : d ≤ k
  · -- Main case: `0 < d ≤ k < 2 * d` and `2 ≤ k`.
    have hd_le_P : d ≤ Nat.card P := by
      rw [Nat.card_eq_fintype_card]
      exact le_trans hd_le_k (Finset.card_le_univ M)
    -- Prefix d-subset `S σ = {p | σ p ≤ d}`
    let S (σ : OrderHom P ℕ) : Finset P := Finset.univ.filter fun p : P => σ p ≤ d
    -- Every element of `S σ` is minimal (`S σ ⊆ M`)!
    have hS_sub_M : ∀ σ ∈ linExtSet P, S σ ⊆ M := by
      intro σ hσ v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnotmin
      have hcov : d ≤ {m : P | isMin m ∧ m < v}.ncard := hcover v hnotmin
      let preds : Finset P := Finset.univ.filter fun m : P => isMin m ∧ m < v
      have hpreds_card : d ≤ preds.card := by
        have heq : {m : P | isMin m ∧ m < v}.ncard = preds.card := by
          rw [Set.ncard_eq_toFinset_card']; congr 1; ext m; simp [preds]
        omega
      -- Every `m ∈ preds` maps to `σ m ∈ Finset.Ico 1 (σ v)`, which has size `σ v - 1 < d`!
      have himg_sub : preds.image σ ⊆ Finset.Ico 1 (σ v) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
        have hm_lt : m < v := (Finset.mem_filter.mp hm).2.2
        exact Finset.mem_Ico.mpr ⟨(mem_Icc_of_mem_linExtSet hσ m).1, strictMono_of_mem_linExtSet hσ hm_lt⟩
      have hle1 : preds.card ≤ (Finset.Ico 1 (σ v)).card := by
        rw [← Finset.card_image_of_injective preds (injective_of_mem_linExtSet hσ)]
        exact Finset.card_le_card himg_sub
      rw [Nat.card_Ico] at hle1
      omega
    -- `(S σ).card = d` for every `σ ∈ linExtSet P`!
    have hS_card : ∀ σ ∈ linExtSet P, (S σ).card = d := by
      intro σ hσ
      have hbi : (S σ).card = (Finset.Icc 1 d).card := by
        refine Finset.card_bij (fun p _ => σ p) ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_Icc.mpr ⟨(mem_Icc_of_mem_linExtSet hσ p).1, hp⟩
        · intro p1 _ p2 _ h; exact injective_of_mem_linExtSet hσ h
        · intro r hr
          rw [Finset.mem_Icc] at hr
          have hrP : r ∈ Set.Icc 1 (Nat.card P) := ⟨hr.1, le_trans hr.2 hd_le_P⟩
          rw [← hσ] at hrP
          rcases hrP with ⟨p, hp⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp ▸ hr.2⟩, hp⟩
      rw [hbi, Nat.card_Icc]; omega
    -- Pair-swap involution on `Both(i, j) = {σ ∈ Ext | i ∈ S σ ∧ j ∈ S σ}` for distinct `i, j ∈ M`!
    have hfin : (linExtSet P).Finite := linExtSet_finite P
    let Ext : Finset (OrderHom P ℕ) := hfin.toFinset
    have hN_eq : Ext.card = (linExtSet P).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    have hN_pos : 0 < Ext.card := hN_eq ▸ linExtSet_ncard_pos P
    have hBoth_half : ∀ i ∈ M, ∀ j ∈ M, i ≠ j →
        2 * (Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ ∧ σ j < σ i).card =
          (Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ).card := by
      intro i hi j hj hij
      have hi_min : isMin i := (Finset.mem_filter.mp hi).2
      have hj_min : isMin j := (Finset.mem_filter.mp hj).2
      let Both := Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ
      let L1 := Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ ∧ σ j < σ i
      let L2 := Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ ∧ σ i < σ j
      have hdisj : Disjoint L1 L2 := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2
      have hunion : L1 ∪ L2 = Both := by
        ext σ
        simp only [Finset.mem_union, L1, L2, Both, Finset.mem_filter]
        constructor
        · rintro (⟨hσ, h1, h2, _⟩ | ⟨hσ, h1, h2, _⟩) <;> exact ⟨hσ, h1, h2⟩
        · rintro ⟨hσ, h1, h2⟩
          have hσ_mem : σ ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp hσ
          have hne : σ j ≠ σ i := fun h => hij.symm (injective_of_mem_linExtSet hσ_mem h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hσ, h1, h2, hlt⟩
          · exact Or.inr ⟨hσ, h1, h2, hgt⟩
      -- Swapping `σ i` and `σ j` gives a bijection `L1 ≃ L2`!
      let swapFun (σ : OrderHom P ℕ) (p : P) : ℕ :=
        if p = i then σ j else if p = j then σ i else σ p
      have hswap_mono : ∀ σ ∈ Both, Monotone (swapFun σ) := by
        intro σ hσ x y hxy
        rcases Finset.mem_filter.mp hσ with ⟨hσE, hiS, hjS⟩
        have hσ_mem : σ ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp hσE
        have hsi : σ i ≤ d := (Finset.mem_filter.mp hiS).2
        have hsj : σ j ≤ d := (Finset.mem_filter.mp hjS).2
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_refl _
        · dsimp only [swapFun]
          by_cases hx1 : x = i
          · rw [hx1] at hlt ⊢
            have hy_notM : ¬ isMin y := fun hmy => ne_of_lt hlt (le_antisymm (le_of_lt hlt) (hmy i (le_of_lt hlt)))
            have hy_notS : y ∉ S σ := fun hyS => hy_notM (Finset.mem_filter.mp (hS_sub_M σ hσ_mem hyS)).2
            have hsy : d < σ y := not_le.mp (fun h => hy_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
            have hy1 : y ≠ i := ne_of_gt hlt
            have hy2 : y ≠ j := fun h => hy_notM (h ▸ hj_min)
            simp only [↓reduceIte, hy1, hy2]; omega
          · by_cases hx2 : x = j
            · rw [hx2] at hlt ⊢
              have hy_notM : ¬ isMin y := fun hmy => ne_of_lt hlt (le_antisymm (le_of_lt hlt) (hmy j (le_of_lt hlt)))
              have hy_notS : y ∉ S σ := fun hyS => hy_notM (Finset.mem_filter.mp (hS_sub_M σ hσ_mem hyS)).2
              have hsy : d < σ y := not_le.mp (fun h => hy_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
              have hy1 : y ≠ i := fun h => hy_notM (h ▸ hi_min)
              have hy2 : y ≠ j := ne_of_gt hlt
              simp only [hij.symm, ↓reduceIte, hy1, hy2]; omega
            · by_cases hy1 : y = i
              · exfalso; rw [hy1] at hxy; exact hx1 (le_antisymm hxy (hi_min x hxy))
              · by_cases hy2 : y = j
                · exfalso; rw [hy2] at hxy; exact hx2 (le_antisymm hxy (hj_min x hxy))
                · simp only [hx1, hx2, hy1, hy2, ↓reduceIte]; exact σ.monotone hxy
      have hswap_mem_Ext : ∀ σ (hσ : σ ∈ Both), (⟨swapFun σ, hswap_mono σ hσ⟩ : OrderHom P ℕ) ∈ Ext := by
        intro σ hσ
        have hσ_mem : σ ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hσ).1
        rw [Set.Finite.mem_toFinset]
        change Set.range (swapFun σ) = Set.Icc 1 (Nat.card P)
        rw [← hσ_mem]
        ext r
        constructor
        · rintro ⟨p, rfl⟩
          dsimp only [swapFun]
          by_cases h1 : p = i
          · simp only [h1, ↓reduceIte]; exact ⟨j, rfl⟩
          · by_cases h2 : p = j
            · rw [h2]; simp only [hij.symm, ↓reduceIte]; exact ⟨i, rfl⟩
            · simp only [h1, h2, ↓reduceIte]; exact ⟨p, rfl⟩
        · rintro ⟨p, rfl⟩
          by_cases h1 : p = i
          · rw [h1]; exact ⟨j, by simp [swapFun, hij.symm]⟩
          · by_cases h2 : p = j
            · rw [h2]; exact ⟨i, by simp [swapFun]⟩
            · exact ⟨p, by simp [swapFun, h1, h2]⟩
      have hcard_L1_L2 : L1.card = L2.card := by
        refine Finset.card_bij
          (fun σ hσ => (⟨swapFun σ, hswap_mono σ (by
            rcases Finset.mem_filter.mp hσ with ⟨hE, h1, h2, _⟩
            exact Finset.mem_filter.mpr ⟨hE, h1, h2⟩)⟩ : OrderHom P ℕ))
          ?_ ?_ ?_
        · intro σ hσ
          rcases Finset.mem_filter.mp hσ with ⟨hE, h1, h2, hlt⟩
          have hB : σ ∈ Both := Finset.mem_filter.mpr ⟨hE, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨hswap_mem_Ext σ hB, ?_, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change swapFun σ i ≤ d; simp only [swapFun, ↓reduceIte]; exact (Finset.mem_filter.mp h2).2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change swapFun σ j ≤ d; simp only [swapFun, hij.symm, ↓reduceIte]; exact (Finset.mem_filter.mp h1).2⟩
          · change swapFun σ i < swapFun σ j
            simp only [swapFun, hij.symm, ↓reduceIte]; exact hlt
        · intro σ1 h1 σ2 h2 heq
          ext p
          by_cases hp1 : p = i
          · rw [hp1]
            have := congrArg (fun (f : OrderHom P ℕ) => f j) heq
            change swapFun σ1 j = swapFun σ2 j at this
            simpa [swapFun, hij.symm] using this
          · by_cases hp2 : p = j
            · rw [hp2]
              have := congrArg (fun (f : OrderHom P ℕ) => f i) heq
              change swapFun σ1 i = swapFun σ2 i at this
              simpa [swapFun] using this
            · have := congrArg (fun (f : OrderHom P ℕ) => f p) heq
              change swapFun σ1 p = swapFun σ2 p at this
              simpa [swapFun, hp1, hp2] using this
        · intro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hE, h1, h2, hlt⟩
          have hB : τ ∈ Both := Finset.mem_filter.mpr ⟨hE, h1, h2⟩
          let σ : OrderHom P ℕ := ⟨swapFun τ, hswap_mono τ hB⟩
          have hσ_L1 : σ ∈ L1 := by
            refine Finset.mem_filter.mpr ⟨hswap_mem_Ext τ hB, ?_, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change swapFun τ i ≤ d; simp only [swapFun, ↓reduceIte]; exact (Finset.mem_filter.mp h2).2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change swapFun τ j ≤ d; simp only [swapFun, hij.symm, ↓reduceIte]; exact (Finset.mem_filter.mp h1).2⟩
            · change swapFun τ j < swapFun τ i
              simp only [swapFun, hij.symm, ↓reduceIte]; exact hlt
          refine ⟨σ, hσ_L1, ?_⟩
          ext p
          change swapFun σ p = τ p
          by_cases hp1 : p = i
          · rw [hp1]; simp [swapFun, σ, hij.symm]
          · by_cases hp2 : p = j
            · rw [hp2]; simp [swapFun, σ, hij.symm]
            · simp [swapFun, σ, hp1, hp2]
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hunion, ← hcard_L1_L2] at hu
      change 2 * L1.card = Both.card
      omega
    -- Natural-number weight `w i j σ = if j ∈ S σ then (if i ∈ S σ then 1 else 2) else 0`
    let w (i j : P) (σ : OrderHom P ℕ) : ℕ :=
      if j ∈ S σ then (if i ∈ S σ then 1 else 2) else 0
    let EL (i j : P) : ℕ := ∑ σ ∈ Ext, w i j σ
    let mass (z : P) : ℕ := (Ext.filter fun σ => z ∈ S σ).card
    -- Bound: `EL i j ≤ 2 * |{σ ∈ Ext | σ j < σ i}|` for `i, j ∈ M`, `i ≠ j`!
    have hEL_le : ∀ i ∈ M, ∀ j ∈ M, i ≠ j →
        EL i j ≤ 2 * (Ext.filter fun σ => σ j < σ i).card := by
      intro i hi j hj hij
      let A1 := Ext.filter fun σ => j ∈ S σ ∧ i ∉ S σ
      let A2 := Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ
      have hEL_eq : EL i j = 2 * A1.card + A2.card := by
        unfold EL
        have hsplit : ∀ σ : OrderHom P ℕ,
            w i j σ = (if j ∈ S σ ∧ i ∉ S σ then 2 else 0) + (if i ∈ S σ ∧ j ∈ S σ then 1 else 0) := by
          intro σ; dsimp only [w]; by_cases h1 : i ∈ S σ <;> by_cases h2 : j ∈ S σ <;> simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : (∑ σ ∈ Ext, if j ∈ S σ ∧ i ∉ S σ then 2 else 0) = 2 * A1.card := by
          rw [← Finset.sum_filter]; simp [A1, mul_comm]
        have h2 : (∑ σ ∈ Ext, if i ∈ S σ ∧ j ∈ S σ then 1 else 0) = A2.card := by
          rw [← Finset.sum_filter]; simp [A2]
        rw [h1, h2]
      rw [hEL_eq, ← hBoth_half i hi j hj hij]
      let B2 := Ext.filter fun σ => i ∈ S σ ∧ j ∈ S σ ∧ σ j < σ i
      have hdisj : Disjoint A1 B2 := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
      have hsub : A1 ∪ B2 ⊆ Ext.filter fun σ => σ j < σ i := by
        intro σ hσ
        rcases Finset.mem_union.mp hσ with h1 | h2
        · rcases Finset.mem_filter.mp h1 with ⟨hE, hjS, hiNotS⟩
          refine Finset.mem_filter.mpr ⟨hE, ?_⟩
          have hsj : σ j ≤ d := (Finset.mem_filter.mp hjS).2
          have hsi : d < σ i := not_le.mp (fun h => hiNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          omega
        · rcases Finset.mem_filter.mp h2 with ⟨hE, _, _, hlt⟩
          exact Finset.mem_filter.mpr ⟨hE, hlt⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      change 2 * A1.card + 2 * B2.card ≤ _
      omega
    -- Symmetry identity: `EL i j + 2 * mass i = EL j i + 2 * mass j`!
    have hEL_symm : ∀ i j : P, EL i j + 2 * mass i = EL j i + 2 * mass j := by
      intro i j
      have hm_sum : ∀ z : P, 2 * mass z = ∑ σ ∈ Ext, if z ∈ S σ then 2 else 0 := by
        intro z; simp only [mass, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hm_sum i, hm_sum j]
      unfold EL
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [w]
      by_cases h1 : i ∈ S σ <;> by_cases h2 : j ∈ S σ <;> simp [h1, h2]
    -- Suppose for contradiction `¬ HasBalancedPair P`!
    by_contra hno
    -- For any `u, v ∈ M` with `u ≠ v` and `mass v ≤ mass u`, we get `3 * EL u v < 2 * Ext.card`!
    have hlt_23 : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → mass v ≤ mass u → 3 * EL u v < 2 * Ext.card := by
      intro u hu v hv huv hmass
      have hEL_uv_le : EL u v ≤ EL v u := by
        have := hEL_symm u v; omega
      have hcount_eq : ∀ a b : P,
          ({σ ∈ linExtSet P | σ a < σ b}.ncard : ℕ) = (Ext.filter fun σ => σ a < σ b).card := by
        intro a b
        have hsub_ab : {σ ∈ linExtSet P | σ a < σ b}.Finite := hfin.subset (fun _ h => h.1)
        rw [Set.ncard_eq_toFinset_card _ hsub_ab]
        congr 1; ext σ; simp [Ext]
      -- Since `¬ HasBalancedPair P`, either `compProb P v u < 1/3` or `compProb P u v < 1/3`!
      have hnot_bal : compProb P v u ∉ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) := fun h => hno ⟨v, u, h⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_bal
      have hNq : (0 : ℚ) < (Ext.card : ℚ) := Nat.cast_pos.mpr hN_pos
      rcases hnot_bal with hlt13 | hgt23
      · unfold compProb at hlt13
        rw [hcount_eq v u, ← hN_eq, div_lt_iff₀ hNq] at hlt13
        have hnat : 3 * (Ext.filter fun σ => σ v < σ u).card < Ext.card := by
          have : ((3 * (Ext.filter fun σ => σ v < σ u).card : ℕ) : ℚ) < (Ext.card : ℚ) := by
            push_cast; linarith
          exact_mod_cast this
        have := hEL_le u hu v hv huv
        omega
      · have hsum := compProb_add_swap huv
        have hlt13' : compProb P u v < 1 / 3 := by linarith
        unfold compProb at hlt13'
        rw [hcount_eq u v, ← hN_eq, div_lt_iff₀ hNq] at hlt13'
        have hnat : 3 * (Ext.filter fun σ => σ u < σ v).card < Ext.card := by
          have : ((3 * (Ext.filter fun σ => σ u < σ v).card : ℕ) : ℚ) < (Ext.card : ℚ) := by
            push_cast; linarith
          exact_mod_cast this
        have := hEL_le v hv u hu huv.symm
        omega
    -- Pick `x ∈ M` maximizing `mass`, and `y ∈ M.erase x` maximizing `mass`!
    have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxM, hx_max⟩ := Finset.exists_max_image M mass hM_ne
    have hMx_ne : (M.erase x).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hxM]
      omega
    obtain ⟨y, hyMx, hy_max⟩ := Finset.exists_max_image (M.erase x) mass hMx_ne
    have hyM : y ∈ M := Finset.mem_of_mem_erase hyMx
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hyMx).symm
    let Rest : Finset P := (M.erase x).erase y
    have hRest_card : Rest.card = k - 2 := by
      have hy_in : y ∈ M.erase x := hyMx
      rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hxM]
      change M.card - 1 - 1 = k - 2
      omega
    -- Pointwise lower bound on every `σ ∈ Ext`:
    -- `d * w x y σ + ∑ j ∈ Rest, w y j σ ≥ 2 * (d - 1)`!
    have hpt : ∀ σ ∈ Ext, 2 * (d - 1) ≤ d * w x y σ + ∑ j ∈ Rest, w y j σ := by
      intro σ hσE
      have hσ_mem : σ ∈ linExtSet P := (Set.Finite.mem_toFinset hfin).mp hσE
      have hSsub : S σ ⊆ M := hS_sub_M σ hσ_mem
      have hSc : (S σ).card = d := hS_card σ hσ_mem
      have hsum_Rest : ∑ j ∈ Rest, w y j σ =
          (if y ∈ S σ then 1 else 2) * (Rest ∩ S σ).card := by
        have h1 : ∀ j ∈ Rest, w y j σ = if j ∈ S σ then (if y ∈ S σ then 1 else 2) else 0 :=
          fun _ _ => rfl
        have hfilt_eq : (Rest.filter fun j => j ∈ S σ) = Rest ∩ S σ := by
          ext j; simp [Finset.mem_inter, Finset.mem_filter]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, hfilt_eq, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum_Rest]
      -- Compute `(Rest ∩ S σ).card`!
      have hRest_inter : (Rest ∩ S σ) = ((S σ).erase x).erase y := by
        ext j
        simp only [Rest, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hjy, hjx, _⟩, hjS⟩; exact ⟨hjy, hjx, hjS⟩
        · rintro ⟨hjy, hjx, hjS⟩; exact ⟨⟨hjy, hjx, hSsub hjS⟩, hjS⟩
      rw [hRest_inter]
      dsimp only [w]
      by_cases hxS : x ∈ S σ <;> by_cases hyS : y ∈ S σ
      · have hy_er : y ∈ (S σ).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxS, hSc]
        simp only [hxS, hyS, ↓reduceIte]; omega
      · have hy_not : y ∉ (S σ).erase x := fun h => hyS (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hy_not, Finset.card_erase_of_mem hxS, hSc]
        simp only [hxS, hyS, ↓reduceIte]; omega
      · rw [Finset.erase_eq_of_notMem hxS, Finset.card_erase_of_mem hyS, hSc]
        simp only [hxS, hyS, ↓reduceIte]; omega
      · rw [Finset.erase_eq_of_notMem hxS, Finset.erase_eq_of_notMem hyS, hSc]
        simp only [hxS, hyS, ↓reduceIte]; omega
    -- Sum `hpt` over `σ ∈ Ext`!
    have hsum_lb : 2 * (d - 1) * Ext.card ≤ d * EL x y + ∑ j ∈ Rest, EL y j := by
      calc
        2 * (d - 1) * Ext.card = ∑ _σ ∈ Ext, (2 * (d - 1)) := by simp [mul_comm]
        _ ≤ ∑ σ ∈ Ext, (d * w x y σ + ∑ j ∈ Rest, w y j σ) := Finset.sum_le_sum hpt
        _ = d * EL x y + ∑ j ∈ Rest, EL y j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    -- Upper bound from `hlt_23`!
    have hub_xy : 3 * EL x y < 2 * Ext.card := hlt_23 x hxM y hyM hxy (hx_max y hyM)
    have hub_rest : ∀ j ∈ Rest, 3 * EL y j < 2 * Ext.card := by
      intro j hj
      have hjMx : j ∈ M.erase x := Finset.mem_of_mem_erase hj
      have hjM : j ∈ M := Finset.mem_of_mem_erase hjMx
      have hyj : y ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact hlt_23 y hyM j hjM hyj (hy_max j hjMx)
    have hsum_ub : 3 * (d * EL x y + ∑ j ∈ Rest, EL y j) < 2 * (d + Rest.card) * Ext.card := by
      have h1 : 3 * (d * EL x y) < d * (2 * Ext.card) := by
        have := Nat.mul_lt_mul_of_pos_left hub_xy hd_pos
        linarith
      have h2 : ∑ j ∈ Rest, 3 * EL y j ≤ Rest.card * (2 * Ext.card) := by
        calc
          ∑ j ∈ Rest, 3 * EL y j ≤ ∑ _j ∈ Rest, (2 * Ext.card) :=
            Finset.sum_le_sum fun j hj => le_of_lt (hub_rest j hj)
          _ = Rest.card * (2 * Ext.card) := by simp
      calc
        3 * (d * EL x y + ∑ j ∈ Rest, EL y j)
          = 3 * (d * EL x y) + ∑ j ∈ Rest, 3 * EL y j := by
            rw [mul_add]; congr 1; rw [Finset.mul_sum]
        _ < d * (2 * Ext.card) + Rest.card * (2 * Ext.card) := Nat.add_lt_add_of_lt_of_le h1 h2
        _ = 2 * (d + Rest.card) * Ext.card := by ring
    have hcomb : 3 * (2 * (d - 1) * Ext.card) < 2 * (d + (k - 2)) * Ext.card := by
      rw [← hRest_card]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 hsum_lb) hsum_ub
    have hfin_ineq : 6 * (d - 1) < 2 * (d + (k - 2)) := by
      have hEq : 6 * (d - 1) * Ext.card < 2 * (d + (k - 2)) * Ext.card := by linarith
      exact Nat.lt_of_mul_lt_mul_right hEq
    omega
  · -- Degenerate case `k < d`: every element of `P` is minimal (antichain of size `k ≥ 2`)!
    have hall_min : ∀ v : P, isMin v := by
      intro v
      by_contra hnot
      have hcov : d ≤ {m : P | isMin m ∧ m < v}.ncard := hcover v hnot
      have hsub : {m : P | isMin m ∧ m < v} ⊆ {m : P | isMin m} := fun _ h => h.1
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [hM_ncard] at hle
      omega
    obtain ⟨x, hxM, y, hyM, hxy⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
    have h1 : ¬ x ≤ y := fun h => hxy (le_antisymm h (hall_min y x h))
    have h2 : ¬ y ≤ x := fun h => hxy (le_antisymm (hall_min x y h) h)
    have htwin : ∀ z : P, z ≠ x → z ≠ y → (z < x ↔ z < y) ∧ (x < z ↔ y < z) := by
      intro z hzx hzy
      have hnotlt : ∀ a b : P, ¬ a < b := fun a b hab =>
        ne_of_lt hab (le_antisymm (le_of_lt hab) (hall_min b a (le_of_lt hab)))
      simp [hnotlt]
    refine ⟨x, y, ?_⟩
    rw [compProb_eq_half_of_twins hxy h1 h2 htwin]
    norm_num

/-- **Dual Dense Penultimate Layer Theorem**:
If `T` is the set of maximal elements of `P`, `|T| = k ≥ 2`, and every non-maximal element `v ∉ T`
lies below at least `d` elements of `T` with `k < 2 * d`, then `HasBalancedPair P`! -/
theorem hasBalancedPair_of_dense_penultimate_layer
    (d : ℕ) (hd_pos : 0 < d)
    (hmax_card : 2 ≤ {x : P | ∀ z : P, x ≤ z → z ≤ x}.ncard)
    (hdense : {x : P | ∀ z : P, x ≤ z → z ≤ x}.ncard < 2 * d)
    (hcover : ∀ v : P, ¬ (∀ z : P, v ≤ z → z ≤ v) →
      d ≤ {m : P | (∀ z : P, m ≤ z → z ≤ m) ∧ v < m}.ncard) :
    HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  have heq_set : {x : Pᵒᵈ | ∀ z : Pᵒᵈ, z ≤ x → x ≤ z}.ncard =
      {x : P | ∀ z : P, x ≤ z → z ≤ x}.ncard := by
    refine Set.ncard_congr (fun x _ => OrderDual.ofDual x) ?_ ?_ ?_
    · intro x hx z hxz; exact hx (OrderDual.toDual z) hxz
    · intro x1 x2 _ _ h; exact OrderDual.ofDual.injective h
    · intro x hx; exact ⟨OrderDual.toDual x, fun z hz => hx (OrderDual.ofDual z) hz, rfl⟩
  refine hasBalancedPair_of_dense_second_layer (P := Pᵒᵈ) d hd_pos
    (heq_set ▸ hmax_card) (heq_set ▸ hdense) ?_
  intro v hv
  have hv' : ¬ (∀ z : P, OrderDual.ofDual v ≤ z → z ≤ OrderDual.ofDual v) :=
    fun h => hv (fun z hz => h (OrderDual.ofDual z) hz)
  have hcov := hcover (OrderDual.ofDual v) hv'
  have heq_pred : {m : Pᵒᵈ | (∀ z : Pᵒᵈ, z ≤ m → m ≤ z) ∧ m < v}.ncard =
      {m : P | (∀ z : P, m ≤ z → z ≤ m) ∧ OrderDual.ofDual v < m}.ncard := by
    refine Set.ncard_congr (fun m _ => OrderDual.ofDual m) ?_ ?_ ?_
    · rintro m ⟨hm, hmv⟩; exact ⟨fun z hz => hm (OrderDual.toDual z) hz, hmv⟩
    · intro m1 m2 _ _ h; exact OrderDual.ofDual.injective h
    · rintro m ⟨hm, hvm⟩; exact ⟨OrderDual.toDual m, ⟨fun z hz => hm (OrderDual.ofDual z) hz, hvm⟩, rfl⟩
  rwa [heq_pred]

end Conj1323
