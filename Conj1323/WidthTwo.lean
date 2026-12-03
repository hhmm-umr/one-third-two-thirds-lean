import Mathlib
import Conj1323.Basic
import Conj1323.Modules

/-!
# Single-Chain Non-Upper-Set Theorem & Complete Proof of Linial's Width-2 Theorem (1984)

We prove two theorems with zero `sorry` and without needing Dilworth's theorem:

1. `hasBalancedPair_of_chain_nonUpper` (works in ARBITRARY width!):
   Let `b : P` be a minimal element of `P` such that `A := {x : P | ¬ b ≤ x}` is nonempty
   and totally ordered (`a 0 < a 1 < ... < a (m-1)`).
   Then the slot counts `s j = |Slot j|` satisfy `s 0 ≥ s 1 ≥ ... ≥ s m` via the adjacent
   transposition swapping `a j` and `b`. Hence if `compProb P b (a 0) ≤ 2/3`, there exists `k`
   with `compProb P b (a k) ∈ [1/3, 2/3]`.

2. `hasBalancedPair_of_width_le_two` (Linial 1984, solving upstream `R1.H1`):
   Every finite non-total poset of width at most 2 satisfies `HasBalancedPair P`.
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- **Single-Chain Non-Upper-Set Theorem (Arbitrary Width)**:
If `b : P` is minimal in `P` and `A = {x : P | ¬ b ≤ x}` is a nonempty chain with least element
`a₀ ∈ A` such that `compProb P b a₀ ≤ 2/3`, then `HasBalancedPair P`. -/
theorem hasBalancedPair_of_chain_nonUpper
    {b : P} (hb_min : ∀ z : P, z ≤ b → b ≤ z)
    (hA_ne : ({x : P | ¬ b ≤ x}).Nonempty)
    (hA_chain : ∀ x y : P, ¬ b ≤ x → ¬ b ≤ y → x ≤ y ∨ y ≤ x)
    {a₀ : P} (ha₀_mem : ¬ b ≤ a₀) (ha₀_le : ∀ x : P, ¬ b ≤ x → a₀ ≤ x)
    (hprob : compProb P b a₀ ≤ 2 / 3) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let Aset : Set P := {x : P | ¬ b ≤ x}
  let _ : Fintype Aset := Fintype.ofFinite Aset
  let linA : LinearOrder Aset :=
    { (inferInstance : PartialOrder Aset) with
      le_total := fun x y => hA_chain x.1 y.1 x.2 y.2
      toDecidableLE := Classical.decRel _ }
  let m : ℕ := Fintype.card Aset
  have hm_pos : 0 < m := by
    obtain ⟨x, hx⟩ := hA_ne
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let e : Fin m ≃o Aset := @Fintype.orderIsoFinOfCardEq Aset linA _ m rfl
  let a : Fin m → P := fun i => (e i).1
  have ha_not_ge : ∀ i : Fin m, ¬ b ≤ a i := fun i => (e i).2
  have ha_ne_b : ∀ i : Fin m, a i ≠ b := fun i heq => ha_not_ge i (heq ▸ le_refl b)
  have ha_not_le : ∀ i : Fin m, ¬ a i ≤ b := fun i hle => ha_ne_b i (le_antisymm hle (hb_min _ hle))
  have ha_strictMono : StrictMono a := fun i j hij => e.strictMono hij
  have ha_inj : Function.Injective a := ha_strictMono.injective
  have ha_surj : ∀ x : P, ¬ b ≤ x → ∃ i : Fin m, a i = x := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
  have ha0_eq : a ⟨0, hm_pos⟩ = a₀ := by
    obtain ⟨i0, hi0⟩ := ha_surj a₀ ha₀_mem
    have h1 : a₀ ≤ a ⟨0, hm_pos⟩ := ha₀_le _ (ha_not_ge _)
    have h2 : a ⟨0, hm_pos⟩ ≤ a i0 := ha_strictMono.monotone (show (⟨0, hm_pos⟩ : Fin m) ≤ i0 from Nat.zero_le _)
    exact le_antisymm (hi0 ▸ h2) h1
  let slotCount (σ : OrderHom P ℕ) : ℕ := (Finset.univ.filter fun i : Fin m => σ (a i) < σ b).card
  let Slot (j : ℕ) : Set (OrderHom P ℕ) := {σ ∈ linExtSet P | slotCount σ = j}
  have hslot_le_m : ∀ σ, slotCount σ ≤ m := fun σ => by
    simpa [slotCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => σ (a i) < σ b)
  have hlt_iff : ∀ σ ∈ linExtSet P, ∀ i : Fin m,
      σ (a i) < σ b ↔ i.1 < slotCount σ := by
    intro σ hσ i
    let F : Finset (Fin m) := Finset.univ.filter fun k : Fin m => σ (a k) < σ b
    have hdown : ∀ k1 k2 : Fin m, k1 ≤ k2 → k2 ∈ F → k1 ∈ F := by
      intro k1 k2 h12 hk2
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢
      exact lt_of_le_of_lt (σ.monotone (ha_strictMono.monotone h12)) hk2
    have hF_eq : F = Finset.univ.filter fun k : Fin m => k.1 < F.card := by
      have hsub : ∀ k : Fin m, k ∈ F → k.1 < F.card := by
        intro k hk
        have hIic : Finset.Iic k ⊆ F := fun x hx => hdown x k (Finset.mem_Iic.mp hx) hk
        have hc := Finset.card_le_card hIic
        rw [Fin.card_Iic] at hc
        omega
      have hF_sub : F ⊆ Finset.univ.filter fun k : Fin m => k.1 < F.card := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub k hk
      have hcard_rhs : (Finset.univ.filter fun k : Fin m => k.1 < F.card).card = F.card := by
        have hle : F.card ≤ m := by simpa using Finset.card_le_univ F
        refine (Finset.card_bij (fun (k : Fin m) _ => k.1) ?_ ?_ ?_).trans (Finset.card_range F.card)
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      exact Finset.eq_of_subset_of_card_le hF_sub (by omega)
    have hiF : i ∈ F ↔ σ (a i) < σ b := by simp [F]
    rw [← hiF, hF_eq]
    simp [slotCount, F]
  have hprefix_vals : ∀ σ ∈ linExtSet P, ∀ j : ℕ, slotCount σ = j →
      (∀ i : Fin m, i.1 < j → σ (a i) = i.1 + 1) ∧ σ b = j + 1 := by
    intro σ hσ j hj
    have hpre_eq : (Finset.univ.filter fun z : P => σ z < σ b) =
        (Finset.univ.filter fun i : Fin m => i.1 < j).image a := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        have hnotge : ¬ b ≤ z := fun hbz => not_lt.mpr (σ.monotone hbz) hlt
        obtain ⟨i, rfl⟩ := ha_surj z hnotge
        exact ⟨i, by rwa [← hj, ← hlt_iff σ hσ i], rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (hlt_iff σ hσ i).mpr (hj ▸ hi)
    have hlt_card_eq : ∀ z : P, (Finset.univ.filter fun w : P => σ w < σ z).card + 1 = σ z := by
      intro z
      have hbi : (Finset.univ.filter fun w : P => σ w < σ z).card = (Finset.Ico 1 (σ z)).card := by
        refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_Ico.mpr ⟨(mem_Icc_of_mem_linExtSet hσ w).1, hw⟩
        · intro w1 _ w2 _ h; exact injective_of_mem_linExtSet hσ h
        · intro r hr
          rw [Finset.mem_Ico] at hr
          have hr_in : r ∈ Set.Icc 1 (Nat.card P) :=
            ⟨hr.1, le_trans (le_of_lt hr.2) (mem_Icc_of_mem_linExtSet hσ z).2⟩
          rw [← hσ] at hr_in
          rcases hr_in with ⟨w, hw⟩
          exact ⟨w, by simp [hw, hr.2], hw⟩
      rw [hbi, Nat.card_Ico]
      have h1 := (mem_Icc_of_mem_linExtSet hσ z).1
      omega
    have hsb : σ b = j + 1 := by
      have hc := hlt_card_eq b
      rw [hpre_eq, Finset.card_image_of_injective _ ha_inj] at hc
      have hcard_i : (Finset.univ.filter fun i : Fin m => i.1 < j).card = j := by
        have hle : j ≤ m := hj ▸ hslot_le_m σ
        refine (Finset.card_bij (fun (i : Fin m) _ => i.1) ?_ ?_ ?_).trans (Finset.card_range j)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i1 _ i2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      rw [hcard_i] at hc
      omega
    refine ⟨?_, hsb⟩
    intro i hi
    have hpre_i : (Finset.univ.filter fun z : P => σ z < σ (a i)) =
        (Finset.univ.filter fun k : Fin m => k.1 < i.1).image a := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hlt
        have hltb : σ z < σ b := lt_trans hlt ((hlt_iff σ hσ i).mpr (hj ▸ hi))
        have hnotge : ¬ b ≤ z := fun hbz => not_lt.mpr (σ.monotone hbz) hltb
        obtain ⟨k, rfl⟩ := ha_surj z hnotge
        refine ⟨k, ?_, rfl⟩
        by_contra hge
        exact not_lt.mpr (σ.monotone (ha_strictMono.monotone (show i ≤ k from not_lt.mp hge))) hlt
      · rintro ⟨k, hk, rfl⟩
        exact strictMono_of_mem_linExtSet hσ (ha_strictMono hk)
    have hc := hlt_card_eq (a i)
    rw [hpre_i, Finset.card_image_of_injective _ ha_inj] at hc
    have hcard_k : (Finset.univ.filter fun k : Fin m => k.1 < i.1).card = i.1 := by
      refine (Finset.card_bij (fun (k : Fin m) _ => k.1) ?_ ?_ ?_).trans (Finset.card_range i.1)
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    rw [hcard_k] at hc
    omega
  -- Adjacent transposition `Slot (j + 1) ↪ Slot j` swapping `a j` (at pos j+1) and `b` (at pos j+2)
  have hslot_anti : ∀ j : ℕ, j < m → (Slot (j + 1)).ncard ≤ (Slot j).ncard := by
    intro j hj
    let aj : P := a ⟨j, hj⟩
    have haj_ne_b : aj ≠ b := ha_ne_b ⟨j, hj⟩
    let swapFun : OrderHom P ℕ → P → ℕ := fun σ p =>
      if p = aj then j + 2 else if p = b then j + 1 else σ p
    have hswap_mono : ∀ σ ∈ Slot (j + 1), Monotone (swapFun σ) := by
      rintro σ ⟨hσ, hcnt⟩ x y hxy
      obtain ⟨hpref, hsb⟩ := hprefix_vals σ hσ (j + 1) hcnt
      have hsaj : σ aj = j + 1 := hpref ⟨j, hj⟩ (Nat.lt_succ_self j)
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_refl _
      · dsimp only [swapFun]
        by_cases hx1 : x = aj
        · rw [hx1] at hxy hlt ⊢
          by_cases hy2 : y = b
          · rw [hy2] at hxy; exact absurd hxy (ha_not_le ⟨j, hj⟩)
          · have hy1 : y ≠ aj := ne_of_gt hlt
            simp only [↓reduceIte, hy1, hy2]
            have h1 : j + 1 < σ y := hsaj ▸ strictMono_of_mem_linExtSet hσ hlt
            have hne2 : σ y ≠ j + 2 := fun h => hy2 (injective_of_mem_linExtSet hσ (h.trans hsb.symm))
            omega
        · by_cases hx2 : x = b
          · rw [hx2] at hxy hlt ⊢
            have hy1 : y ≠ aj := fun h => ha_not_ge ⟨j, hj⟩ (show b ≤ aj from h ▸ hxy)
            have hy2 : y ≠ b := ne_of_gt hlt
            simp only [haj_ne_b.symm, ↓reduceIte, hy1, hy2]
            have h1 : j + 2 < σ y := hsb ▸ strictMono_of_mem_linExtSet hσ hlt
            omega
          · by_cases hy1 : y = aj
            · rw [hy1] at hxy hlt ⊢
              simp only [hx1, hx2, ↓reduceIte]
              have h1 : σ x < j + 1 := hsaj ▸ strictMono_of_mem_linExtSet hσ hlt
              omega
            · by_cases hy2 : y = b
              · rw [hy2] at hxy; exfalso; exact hx2 (le_antisymm hxy (hb_min x hxy))
              · simp only [hx1, hx2, hy1, hy2, ↓reduceIte]
                exact σ.monotone hxy
    let swap : (σ : OrderHom P ℕ) → σ ∈ Slot (j + 1) → OrderHom P ℕ :=
      fun σ hσ => ⟨swapFun σ, hswap_mono σ hσ⟩
    have hswap_mem : ∀ σ (hσ : σ ∈ Slot (j + 1)), swap σ hσ ∈ Slot j := by
      intro σ hσ
      obtain ⟨hlin, hcnt⟩ := hσ
      obtain ⟨hpref, hsb⟩ := hprefix_vals σ hlin (j + 1) hcnt
      have hsaj : σ aj = j + 1 := hpref ⟨j, hj⟩ (Nat.lt_succ_self j)
      have hlin' : swap σ ⟨hlin, hcnt⟩ ∈ linExtSet P := by
        change Set.range (swapFun σ) = Set.Icc 1 (Nat.card P)
        rw [← hlin]
        ext k
        constructor
        · rintro ⟨p, rfl⟩
          dsimp only [swapFun]
          by_cases h1 : p = aj
          · simp only [h1, ↓reduceIte]; exact ⟨b, hsb⟩
          · by_cases h2 : p = b
            · simp only [h2, haj_ne_b.symm, ↓reduceIte]; exact ⟨aj, hsaj⟩
            · simp only [h1, h2, ↓reduceIte]; exact ⟨p, rfl⟩
        · rintro ⟨p, rfl⟩
          by_cases h1 : p = aj
          · rw [h1]; refine ⟨b, ?_⟩; simp [swapFun, haj_ne_b.symm, hsaj]
          · by_cases h2 : p = b
            · rw [h2]; refine ⟨aj, ?_⟩; simp [swapFun, hsb]
            · refine ⟨p, ?_⟩; simp [swapFun, h1, h2]
      refine ⟨hlin', ?_⟩
      -- Count elements of A strictly below b in swap σ: exact same as {i | i.1 < j}!
      have hfilt : (Finset.univ.filter fun i : Fin m => swap σ ⟨hlin, hcnt⟩ (a i) < swap σ ⟨hlin, hcnt⟩ b) =
          Finset.univ.filter fun i : Fin m => i.1 < j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsb' : swap σ ⟨hlin, hcnt⟩ b = j + 1 := by
          change swapFun σ b = j + 1; simp [swapFun, haj_ne_b.symm]
        rw [hsb']
        by_cases hij : i.1 = j
        · have heq : a i = aj := by simp [aj, show i = ⟨j, hj⟩ from Fin.ext hij]
          change swapFun σ (a i) < j + 1 ↔ i.1 < j
          rw [heq]; simp [swapFun, hij]
        · have hne_aj : a i ≠ aj := fun h => hij (congrArg Fin.val (ha_inj h))
          change swapFun σ (a i) < j + 1 ↔ i.1 < j
          simp only [swapFun, hne_aj, ha_ne_b i, ↓reduceIte]
          constructor
          · intro hlt
            have hltb : σ (a i) < σ b := by omega
            have hi_lt : i.1 < j + 1 := hcnt ▸ (hlt_iff σ hlin i).mp hltb
            omega
          · intro hi_lt
            have hval := hpref i (by omega)
            omega
      change (Finset.univ.filter fun i : Fin m => swap σ ⟨hlin, hcnt⟩ (a i) < swap σ ⟨hlin, hcnt⟩ b).card = j
      rw [hfilt]
      refine (Finset.card_bij (fun (i : Fin m) _ => i.1) ?_ ?_ ?_).trans (Finset.card_range j)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    have hswap_inj : ∀ σ1 (h1 : σ1 ∈ Slot (j + 1)) σ2 (h2 : σ2 ∈ Slot (j + 1)),
        swap σ1 h1 = swap σ2 h2 → σ1 = σ2 := by
      intro σ1 h1 σ2 h2 heq
      obtain ⟨hpref1, hsb1⟩ := hprefix_vals σ1 h1.1 (j + 1) h1.2
      obtain ⟨hpref2, hsb2⟩ := hprefix_vals σ2 h2.1 (j + 1) h2.2
      ext p
      by_cases hp1 : p = aj
      · subst hp1; exact (hpref1 ⟨j, hj⟩ (Nat.lt_succ_self j)).trans (hpref2 ⟨j, hj⟩ (Nat.lt_succ_self j)).symm
      · by_cases hp2 : p = b
        · subst hp2; exact hsb1.trans hsb2.symm
        · have hval : swapFun σ1 p = swapFun σ2 p := congrArg (fun (f : OrderHom P ℕ) => f p) heq
          simpa [swapFun, hp1, hp2] using hval
    -- Build injection on subtypes to conclude ncard_le_ncard!
    have hfin1 : (Slot (j + 1)).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
    have hfin0 : (Slot j).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
    let _ : Fintype (Slot (j + 1)) := hfin1.fintype
    let _ : Fintype (Slot j) := hfin0.fintype
    rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin0]
    have hinj_coe : Function.Injective (fun x : Slot (j + 1) => (⟨swap x.1 x.2, hswap_mem x.1 x.2⟩ : Slot j)) := by
      intro x y h
      exact Subtype.ext (hswap_inj x.1 x.2 y.1 y.2 (congrArg Subtype.val h))
    have hc := Fintype.card_le_of_injective _ hinj_coe
    simpa [Set.toFinset_card] using hc
  -- Monotonicity: s j ≤ s 0 for all j ≤ m
  have hs_le_s0 : ∀ j : ℕ, j ≤ m → (Slot j).ncard ≤ (Slot 0).ncard := by
    intro j
    induction j with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      exact le_trans (hslot_anti k (by omega)) (ih (by omega))
  -- Total count and partial sums!
  let s (j : ℕ) : ℕ := (Slot j).ncard
  let N : ℕ := (linExtSet P).ncard
  have hN_pos : 0 < N := linExtSet_ncard_pos P
  have hdisj_slot : ∀ i j : ℕ, i ≠ j → Disjoint (Slot i) (Slot j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro σ ⟨_, h1⟩ ⟨_, h2⟩
    exact hij (h1.symm.trans h2)
  have hsum_range : ∀ k : ℕ, (⋃ j ∈ Finset.range k, Slot j).ncard = ∑ j ∈ Finset.range k, s j := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      have hunion : (⋃ j ∈ insert r (Finset.range r), Slot j) = Slot r ∪ (⋃ j ∈ Finset.range r, Slot j) := by
        ext σ; simp
      have hdisj_r : Disjoint (Slot r) (⋃ j ∈ Finset.range r, Slot j) := by
        rw [Set.disjoint_right]
        intro σ hσ hr
        simp only [Set.mem_iUnion, Finset.mem_range] at hσ
        rcases hσ with ⟨j, hj, hσj⟩
        exact (hdisj_slot r j (by omega)).le_bot ⟨hr, hσj⟩
      have hfin_r : (Slot r).Finite := (linExtSet_finite P).subset (fun _ h => h.1)
      have hfin_u : (⋃ j ∈ Finset.range r, Slot j).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet _) (fun j _ => (linExtSet_finite P).subset (fun _ h => h.1))
      rw [hunion, Set.ncard_union_eq hdisj_r hfin_r hfin_u, ih]
  have hall_eq : (⋃ j ∈ Finset.range (m + 1), Slot j) = linExtSet P := by
    ext σ
    simp only [Set.mem_iUnion, Finset.mem_range, Slot, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, hσ, _⟩; exact hσ
    · intro hσ; exact ⟨slotCount σ, Nat.lt_succ_of_le (hslot_le_m σ), hσ, rfl⟩
  have hsum_all : ∑ j ∈ Finset.range (m + 1), s j = N := by
    rw [← hsum_range (m + 1), hall_eq]
  -- Partial sum equals count of `σ b < σ (a k)`!
  have hlt_eq_union : ∀ k : Fin m,
      {σ ∈ linExtSet P | σ b < σ (a k)} = ⋃ j ∈ Finset.range (k.1 + 1), Slot j := by
    intro k
    ext σ
    simp only [Set.mem_iUnion, Finset.mem_range, Slot, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hσ, hlt⟩
      have hnot : ¬ σ (a k) < σ b := not_lt.mpr (le_of_lt hlt)
      have hle : slotCount σ ≤ k.1 := not_lt.mp ((hlt_iff σ hσ k).not.mp hnot)
      exact ⟨slotCount σ, Nat.lt_succ_of_le hle, hσ, rfl⟩
    · rintro ⟨j, hj, hσ, hcnt⟩
      refine ⟨hσ, ?_⟩
      have hne : σ b ≠ σ (a k) := fun h => (ha_ne_b k).symm (injective_of_mem_linExtSet hσ h)
      have hnot : ¬ σ (a k) < σ b := fun h => by
        have := (hlt_iff σ hσ k).mp h
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have hcomp_eq : ∀ k : Fin m,
      compProb P b (a k) = ((∑ j ∈ Finset.range (k.1 + 1), s j : ℕ) : ℚ) / (N : ℚ) := by
    intro k
    unfold compProb
    rw [hlt_eq_union k, hsum_range (k.1 + 1)]
  -- Case split on whether `compProb P b a₀ ≥ 1/3`!
  by_cases h13 : (1 / 3 : ℚ) ≤ compProb P b a₀
  · exact ⟨b, a₀, ⟨h13, hprob⟩⟩
  · -- Then 3 * s 0 < N, hence 3 * s j < N for all j ≤ m!
    have hs0_lt : 3 * s 0 < N := by
      have h0 : compProb P b a₀ = (s 0 : ℚ) / (N : ℚ) := by
        rw [← ha0_eq, hcomp_eq ⟨0, hm_pos⟩]; simp
      rw [h0] at h13
      push Not at h13
      have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
      rw [div_lt_iff₀ hNq] at h13
      have : ((3 * s 0 : ℕ) : ℚ) < (N : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hsj_lt : ∀ j ≤ m, 3 * s j < N := fun j hj =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 3 (hs_le_s0 j hj)) hs0_lt
    -- Find smallest k ≤ m with N ≤ 3 * ∑_{j ≤ k} s j
    let Psum (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), s j
    have hex : ∃ k : ℕ, N ≤ 3 * Psum k := ⟨m, by dsimp only [Psum]; rw [hsum_all]; omega⟩
    let k := Nat.find hex
    have hk_spec : N ≤ 3 * Psum k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      simp only [Psum, zero_add, Finset.range_one, Finset.sum_singleton] at hk_spec
      omega
    have hk_prev : 3 * Psum (k - 1) < N := by
      have hnot := Nat.find_min hex (show k - 1 < k by omega)
      omega
    have hk_le_m : k ≤ m := Nat.find_min' hex (by dsimp only [Psum]; rw [hsum_all]; omega)
    have hk_lt_m : k < m := by
      by_contra hge
      have hkm : k = m := by omega
      have hstep : Psum m = Psum (m - 1) + s m := by
        dsimp only [Psum]
        have hm1 : m - 1 + 1 = m := by omega
        rw [Finset.sum_range_succ, hm1]
      rw [hkm] at hk_prev
      have hsm := hsj_lt m (le_refl m)
      have hpm : Psum m = N := hsum_all
      omega
    -- Now Psum k = Psum (k - 1) + s k gives N ≤ 3 * Psum k ≤ 2 * N!
    have hstep : Psum k = Psum (k - 1) + s k := by
      dsimp only [Psum]
      have hk1 : k - 1 + 1 = k := by omega
      rw [Finset.sum_range_succ, hk1]
    have hsk : 3 * s k < N := hsj_lt k (le_of_lt hk_lt_m)
    have hupper : 3 * Psum k ≤ 2 * N := by omega
    refine ⟨b, a ⟨k, hk_lt_m⟩, ?_⟩
    rw [hcomp_eq ⟨k, hk_lt_m⟩]
    have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
    have hlo_q : (N : ℚ) ≤ 3 * (Psum k : ℚ) := by exact_mod_cast hk_spec
    have hhi_q : 3 * (Psum k : ℚ) ≤ 2 * (N : ℚ) := by exact_mod_cast hupper
    constructor
    · rw [le_div_iff₀ hNq]; dsimp only [Psum] at hlo_q; linarith
    · rw [div_le_iff₀ hNq]; dsimp only [Psum] at hhi_q; linarith

/-- **Linial's Width-2 Theorem (1984)** — auxiliary strong induction on `Fintype.card P`. -/
private theorem hasBalancedPair_of_width_le_two_aux :
    ∀ n : ℕ, ∀ (P : Type*) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      ¬ Std.Total (α := P) (· ≤ ·) →
      (∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) →
      HasBalancedPair P := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard hnt _
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp hcard
    exact absurd ⟨fun a => isEmptyElim a⟩ hnt
  | succ m ih =>
    intro P _ _ hcard hnt hw2
    classical
    have hne : (Finset.univ : Finset P).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨b, _, hb_min⟩ := Finset.exists_minimal hne
    have hb_min' : ∀ z : P, z ≤ b → b ≤ z := fun z hz => hb_min (Finset.mem_univ z) hz
    by_cases hbot : ∀ x : P, b ≤ x
    · -- Strip universal minimum `b` and apply IH to `Q = {x : P // x ≠ b}`!
      let Q := {x : P // x ≠ b}
      have hQcard : Fintype.card Q = m := by
        have hc : Fintype.card Q = Fintype.card P - Fintype.card {x : P // x = b} :=
          Fintype.card_subtype_compl (fun x : P => x = b)
        rw [Fintype.card_subtype_eq, hcard] at hc
        omega
      have hQ_nt : ¬ Std.Total (α := Q) (· ≤ ·) := by
        intro htot
        apply hnt
        refine ⟨fun x y => ?_⟩
        by_cases hx : x = b
        · left; exact hx ▸ hbot y
        · by_cases hy : y = b
          · right; exact hy ▸ hbot x
          · exact htot.total ⟨x, hx⟩ ⟨y, hy⟩
      have hQ_w2 : ∀ a b' c : Q, a ≤ b' ∨ b' ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b' ≤ c ∨ c ≤ b' :=
        fun a b' c => hw2 a.1 b'.1 c.1
      exact (hasBalancedPair_iff_erase_bot hbot).mpr (ih Q hQcard hQ_nt hQ_w2)
    · -- No universal minimum at `b`: `A = {x | ¬ b ≤ x}` is nonempty AND automatically a chain!
      push Not at hbot
      have hA_ne : ({x : P | ¬ b ≤ x}).Nonempty := hbot
      have hA_chain : ∀ x y : P, ¬ b ≤ x → ¬ b ≤ y → x ≤ y ∨ y ≤ x := by
        intro x y hbx hby
        have hxb : ¬ x ≤ b := fun h => hbx (hb_min' x h)
        have hyb : ¬ y ≤ b := fun h => hby (hb_min' y h)
        rcases hw2 b x y with h | h | h | h | h | h
        · exact absurd h hbx
        · exact absurd h hxb
        · exact absurd h hby
        · exact absurd h hyb
        · exact Or.inl h
        · exact Or.inr h
      -- Pick the minimum element `a₀` of the chain `A`!
      let Afin : Finset P := Finset.univ.filter fun x : P => ¬ b ≤ x
      have hAfin_ne : Afin.Nonempty := by
        obtain ⟨x, hx⟩ := hA_ne
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      obtain ⟨a₀, ha₀_fin, ha₀_min_in_A⟩ := Finset.exists_minimal hAfin_ne
      have ha₀_mem : ¬ b ≤ a₀ := (Finset.mem_filter.mp ha₀_fin).2
      have ha₀_le : ∀ x : P, ¬ b ≤ x → a₀ ≤ x := by
        intro x hx
        rcases hA_chain a₀ x ha₀_mem hx with h | h
        · exact h
        · exact ha₀_min_in_A (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) h
      -- `a₀` is also minimal in `P`!
      have ha₀_min : ∀ z : P, z ≤ a₀ → a₀ ≤ z := by
        intro z hz
        have hbz : ¬ b ≤ z := fun h => ha₀_mem (le_trans h hz)
        exact ha₀_le z hbz
      -- `B = {x | ¬ a₀ ≤ x}` is nonempty (contains `b`!) and automatically a chain with minimum `b`!
      have hb_not_ge_a0 : ¬ a₀ ≤ b := fun h => ha₀_mem (hb_min' a₀ h)
      have hB_ne : ({x : P | ¬ a₀ ≤ x}).Nonempty := ⟨b, hb_not_ge_a0⟩
      have hB_chain : ∀ x y : P, ¬ a₀ ≤ x → ¬ a₀ ≤ y → x ≤ y ∨ y ≤ x := by
        intro x y hax hay
        have hxa : ¬ x ≤ a₀ := fun h => hax (ha₀_min x h)
        have hya : ¬ y ≤ a₀ := fun h => hay (ha₀_min y h)
        rcases hw2 a₀ x y with h | h | h | h | h | h
        · exact absurd h hax
        · exact absurd h hxa
        · exact absurd h hay
        · exact absurd h hya
        · exact Or.inl h
        · exact Or.inr h
      have hb_le_B : ∀ x : P, ¬ a₀ ≤ x → b ≤ x := by
        intro x hx
        by_contra hbx
        exact hx (ha₀_le x hbx)
      -- Compare `compProb P b a₀` with `2/3`!
      by_cases hle23 : compProb P b a₀ ≤ 2 / 3
      · exact hasBalancedPair_of_chain_nonUpper hb_min' hA_ne hA_chain ha₀_mem ha₀_le hle23
      · have hne_ba0 : b ≠ a₀ := fun h => ha₀_mem (h ▸ le_refl b)
        have hsum := compProb_add_swap hne_ba0
        have hprob2 : compProb P a₀ b ≤ 2 / 3 := by linarith
        exact hasBalancedPair_of_chain_nonUpper ha₀_min hB_ne hB_chain hb_not_ge_a0 hb_le_B hprob2

/-- **Linial's Theorem (1984)**:
Every finite non-total partially ordered set of width at most 2 satisfies `HasBalancedPair P`. -/
theorem hasBalancedPair_of_width_le_two
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (width_le_two : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) :
    HasBalancedPair P := by
  let _ : Fintype P := Fintype.ofFinite P
  exact hasBalancedPair_of_width_le_two_aux (Fintype.card P) P rfl not_total width_le_two

/-- Upstream-compatible form of Linial's Width-2 Theorem (matches `R1.H1` verbatim!). -/
theorem upstream_of_width_le_two (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (width_le_two : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)
    (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream P total_ext total_ext_def).mp
    (hasBalancedPair_of_width_le_two not_total width_le_two)

end Conj1323
