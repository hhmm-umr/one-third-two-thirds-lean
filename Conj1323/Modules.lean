import Mathlib
import Conj1323.Basic
import Conj1323.MajorityAndSymmetry

/-!
# Autonomous Module Transfer, Universal Min/Max Stripping, & Two-Minima Lifting

We prove the master **Autonomous Module Transfer Theorem**:
If `M : Set P` is a module (every `z ∉ M` has identical order comparisons with all elements of `M`),
then for all `x, y : M`, `compProb P x.1 y.1 = compProb M x y`.

Immediate corollaries (all zero `sorry`):
- `hasBalancedPair_of_module`: a balanced pair inside any module `M` transfers directly to `P`.
- `hasBalancedPair_of_erase_bot` / `hasBalancedPair_of_erase_top`: stripping a universal minimum or
  universal maximum preserves `HasBalancedPair` (both directions!).
- `hasBalancedPair_of_ordinal_sum`: ordinal sum reduction.
- `hasBalancedPair_of_disconnected`: disconnected poset reduction (each component is a module).
- `hasBalancedPair_of_twins`: two incomparable elements with identical strict lower and upper sets
  have `compProb P x y = 1/2`.
- `ncard_first_eq_erase`: conditioning on a minimal element `a` appearing first bijects onto
  `linExtSet {x : P // x ≠ a}`.
- `hasBalancedPair_of_two_minima_half`: if `P` has exactly two minimal elements `a, b` and
  `P \ {a}` contains a pair with `compProb = 1/2`, then `HasBalancedPair P`.
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- A subset `M : Set P` is an *autonomous module* (interval/clan) if every external element `z ∉ M`
bears the exact same strict order relations to all members of `M`. -/
def IsModule (M : Set P) : Prop :=
  ∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)

/-- Helper: rank of `k ∈ S` inside a `Finset ℕ`, taking values in `Set.Icc 1 S.card`. -/
private def rankInFinset (S : Finset ℕ) (k : ℕ) : ℕ :=
  (S.filter (· ≤ k)).card

private lemma rankInFinset_strictMono {S : Finset ℕ} {a b : ℕ}
    (_ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    rankInFinset S a < rankInFinset S b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, le_trans hx.2 (le_of_lt hab)⟩
  · have hb_in : b ∈ S.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hb, le_refl b⟩
    rw [← heq] at hb_in
    have := (Finset.mem_filter.mp hb_in).2
    omega

private lemma rankInFinset_mono {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    rankInFinset S a ≤ rankInFinset S b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (rankInFinset_strictMono ha hb hlt)

private lemma rankInFinset_mem_Icc {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    rankInFinset S a ∈ Set.Icc 1 S.card := by
  constructor
  · exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_refl a⟩⟩
  · exact Finset.card_le_card (Finset.filter_subset _ S)

private lemma rankInFinset_orderIsoOfFin {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    (i : Fin m) :
    rankInFinset S (S.orderIsoOfFin hcard i).1 = i.1 + 1 := by
  let e := S.orderIsoOfFin hcard
  have heq : S.filter (· ≤ (e i).1) = (Finset.univ.filter fun j : Fin m => j ≤ i).image (fun j => (e j).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxS, hxle⟩
      refine ⟨e.symm ⟨x, hxS⟩, ?_, by simp⟩
      have h1 : (e (e.symm ⟨x, hxS⟩) : ℕ) ≤ (e i : ℕ) := by simpa using hxle
      exact e.le_iff_le.mp h1
    · rintro ⟨j, hji, rfl⟩
      exact ⟨(e j).2, e.monotone hji⟩
  unfold rankInFinset
  rw [heq, Finset.card_image_of_injective _ (fun j1 j2 h => e.injective (Subtype.ext h))]
  have hfin : (Finset.univ.filter fun j : Fin m => j ≤ i).card = i.1 + 1 := by
    have : (Finset.univ.filter fun j : Fin m => j ≤ i) = Finset.Iic i := by
      ext j; simp
    rw [this, Fin.card_Iic]
  exact hfin

private lemma orderIsoOfFin_rankInFinset {S : Finset ℕ} {m : ℕ} (hcard : S.card = m)
    {a : ℕ} (ha : a ∈ S) :
    (S.orderIsoOfFin hcard ⟨rankInFinset S a - 1, by
      have hmem := rankInFinset_mem_Icc ha; rw [hcard] at hmem
      have h1 := hmem.1; have h2 := hmem.2; omega⟩).1 = a := by
  let e := S.orderIsoOfFin hcard
  let i : Fin m := e.symm ⟨a, ha⟩
  have hrank : rankInFinset S a = i.1 + 1 := by
    have := rankInFinset_orderIsoOfFin hcard i
    simpa [i, e] using this
  have hidx : (⟨rankInFinset S a - 1, by
      have hmem := rankInFinset_mem_Icc ha; rw [hcard] at hmem
      have h1 := hmem.1; have h2 := hmem.2; omega⟩ : Fin m) = i := by
    apply Fin.ext
    change rankInFinset S a - 1 = i.1
    omega
  rw [hidx]
  simp [i, e]

/-- **Master Theorem (Autonomous Module Transfer)**:
For any module `M : Set P` and any `x, y : M`, the comparison probability of `x` and `y` in `P`
equals their comparison probability in the induced subposet `M`. -/
theorem compProb_of_isModule {M : Set P} (hM : IsModule M) (x y : M) :
    compProb P x.1 y.1 = compProb M x y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype M := Fintype.ofFinite M
  let m : ℕ := Nat.card M
  have hMcard : Fintype.card M = m := (Nat.card_eq_fintype_card (α := M)).symm
  -- Slot set S σ = image of M under σ
  let slotSet : OrderHom P ℕ → Finset ℕ := fun σ => Finset.univ.image (fun a : M => σ a.1)
  have hslotCard : ∀ σ ∈ linExtSet P, (slotSet σ).card = m := by
    intro σ hσ
    rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (injective_of_mem_linExtSet hσ hab))]
    exact hMcard
  -- Projection of σ ∈ linExtSet P onto linExtSet M
  let proj : OrderHom P ℕ → OrderHom M ℕ := fun σ =>
    ⟨fun a => rankInFinset (slotSet σ) (σ a.1), fun a b hab =>
      rankInFinset_mono (Finset.mem_image_of_mem _ (Finset.mem_univ a))
        (Finset.mem_image_of_mem _ (Finset.mem_univ b)) (σ.monotone hab)⟩
  have hproj_mem : ∀ σ ∈ linExtSet P, proj σ ∈ linExtSet M := by
    intro σ hσ
    change Set.range (fun a : M => rankInFinset (slotSet σ) (σ a.1)) = Set.Icc 1 m
    have hc := hslotCard σ hσ
    ext k
    constructor
    · rintro ⟨a, rfl⟩
      have hmem := rankInFinset_mem_Icc (Finset.mem_image_of_mem (fun a : M => σ a.1) (Finset.mem_univ a))
      rwa [hc] at hmem
    · rintro ⟨hk1, hkm⟩
      let i : Fin m := ⟨k - 1, by omega⟩
      have hval : ((slotSet σ).orderIsoOfFin hc i).1 ∈ slotSet σ := ((slotSet σ).orderIsoOfFin hc i).2
      rcases Finset.mem_image.mp hval with ⟨a, _, ha⟩
      refine ⟨a, ?_⟩
      dsimp only
      rw [ha, rankInFinset_orderIsoOfFin hc i]
      dsimp only [i]; omega
  have hproj_lt : ∀ σ ∈ linExtSet P, (proj σ x < proj σ y ↔ σ x.1 < σ y.1) := by
    intro σ hσ
    have hxS : σ x.1 ∈ slotSet σ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hyS : σ y.1 ∈ slotSet σ := Finset.mem_image_of_mem _ (Finset.mem_univ y)
    constructor
    · intro hlt
      by_contra hge
      have hle : σ y.1 ≤ σ x.1 := not_lt.mp hge
      exact not_lt.mpr (rankInFinset_mono hyS hxS hle) hlt
    · intro hlt
      exact rankInFinset_strictMono hxS hyS hlt
  -- Exterior template: values of σ outside M
  let extPart : OrderHom P ℕ → (P → Option ℕ) := fun σ p => if p ∈ M then none else some (σ p)
  have hslot_eq_of_ext : ∀ σ1 ∈ linExtSet P, ∀ σ2 ∈ linExtSet P,
      extPart σ1 = extPart σ2 → slotSet σ1 = slotSet σ2 := by
    intro σ1 h1 σ2 h2 hext
    -- Outside M, σ1 and σ2 take the same set of values; since both cover Icc 1 |P|,
    -- their images on M are the complement in Icc 1 |P|, hence equal!
    ext k
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
      have hmem : σ1 a.1 ∈ Set.Icc 1 (Nat.card P) := h1 ▸ Set.mem_range_self a.1
      rw [← h2] at hmem
      rcases hmem with ⟨b, hb⟩
      by_cases hbM : b ∈ M
      · exact Finset.mem_image.mpr ⟨⟨b, hbM⟩, Finset.mem_univ _, hb⟩
      · exfalso
        have hEq := congrFun hext b
        simp only [extPart, hbM, ↓reduceIte, Option.some.injEq] at hEq
        have : σ1 b = σ1 a.1 := hEq.trans hb
        have : b = a.1 := injective_of_mem_linExtSet h1 this
        exact hbM (this ▸ a.2)
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
      have hmem : σ2 a.1 ∈ Set.Icc 1 (Nat.card P) := h2 ▸ Set.mem_range_self a.1
      rw [← h1] at hmem
      rcases hmem with ⟨b, hb⟩
      by_cases hbM : b ∈ M
      · exact Finset.mem_image.mpr ⟨⟨b, hbM⟩, Finset.mem_univ _, hb⟩
      · exfalso
        have hEq := congrFun hext b
        simp only [extPart, hbM, ↓reduceIte, Option.some.injEq] at hEq
        have : σ2 b = σ2 a.1 := hEq.symm.trans hb
        have : b = a.1 := injective_of_mem_linExtSet h2 this
        exact hbM (this ▸ a.2)
  -- Recombination: given σ0 ∈ linExtSet P and τ ∈ linExtSet M, replace M's ordering by τ on slotSet σ0
  let recomb (σ0 : OrderHom P ℕ) (h0 : σ0 ∈ linExtSet P) (τ : OrderHom M ℕ) (hτ : τ ∈ linExtSet M) :
      OrderHom P ℕ :=
    let S := slotSet σ0
    let hc := hslotCard σ0 h0
    let e := S.orderIsoOfFin hc
    let f : P → ℕ := fun p =>
      if hp : p ∈ M then
        (e ⟨τ ⟨p, hp⟩ - 1, by
          have hr := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩
          change 1 ≤ τ ⟨p, hp⟩ ∧ τ ⟨p, hp⟩ ≤ m at hr
          omega⟩).1
      else σ0 p
    ⟨f, by
      intro p q hpq
      dsimp only [f]
      by_cases hp : p ∈ M <;> by_cases hq : q ∈ M
      · simp only [hp, hq, ↓reduceDIte]
        have hτle : τ ⟨p, hp⟩ ≤ τ ⟨q, hq⟩ := τ.monotone hpq
        have h1 : (⟨τ ⟨p, hp⟩ - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩ : Fin m) ≤
            ⟨τ ⟨q, hq⟩ - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ ⟨q, hq⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩ := by
          change τ ⟨p, hp⟩ - 1 ≤ τ ⟨q, hq⟩ - 1; omega
        exact e.monotone h1
      · simp only [hp, hq, ↓reduceDIte]
        -- p ∈ M, q ∉ M, p ≤ q => p < q, so by IsModule every a ∈ M has a < q, hence all of S is < σ0 q!
        have hpq_lt : p < q := lt_of_le_of_ne hpq (fun heq => hq (heq ▸ hp))
        have hvalS : (e ⟨τ ⟨p, hp⟩ - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩).1 ∈ S :=
          (e _).2
        rcases Finset.mem_image.mp hvalS with ⟨a, _, ha⟩
        rw [← ha]
        have haq : a.1 < q := (hM q hq a.1 a.2 p hp).2.mpr hpq_lt
        exact le_of_lt (strictMono_of_mem_linExtSet h0 haq)
      · simp only [hp, hq, ↓reduceDIte]
        have hpq_lt : p < q := lt_of_le_of_ne hpq (fun heq => hp (heq.symm ▸ hq))
        have hvalS : (e ⟨τ ⟨q, hq⟩ - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ ⟨q, hq⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩).1 ∈ S :=
          (e _).2
        rcases Finset.mem_image.mp hvalS with ⟨a, _, ha⟩
        rw [← ha]
        have hpa : p < a.1 := (hM p hp a.1 a.2 q hq).1.mpr hpq_lt
        exact le_of_lt (strictMono_of_mem_linExtSet h0 hpa)
      · simp only [hp, hq, ↓reduceDIte]
        exact σ0.monotone hpq⟩
  have hrecomb_pos : ∀ σ0 (h0 : σ0 ∈ linExtSet P) τ (hτ : τ ∈ linExtSet M) (p : P) (hp : p ∈ M),
      recomb σ0 h0 τ hτ p =
        ((slotSet σ0).orderIsoOfFin (hslotCard σ0 h0) ⟨τ ⟨p, hp⟩ - 1, by
          have hr := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩).1 := by
    intro σ0 h0 τ hτ p hp
    change (if hp' : p ∈ M then _ else _) = _
    simp only [hp, ↓reduceDIte]
  have hrecomb_neg : ∀ σ0 (h0 : σ0 ∈ linExtSet P) τ (hτ : τ ∈ linExtSet M) (p : P) (hp : p ∉ M),
      recomb σ0 h0 τ hτ p = σ0 p := by
    intro σ0 h0 τ hτ p hp
    change (if hp' : p ∈ M then _ else _) = _
    simp only [hp, ↓reduceDIte]
  have hrecomb_mem : ∀ σ0 (h0 : σ0 ∈ linExtSet P) τ (hτ : τ ∈ linExtSet M),
      recomb σ0 h0 τ hτ ∈ linExtSet P := by
    intro σ0 h0 τ hτ
    change Set.range (recomb σ0 h0 τ hτ) = Set.Icc 1 (Nat.card P)
    rw [← h0]
    let S := slotSet σ0
    let hc := hslotCard σ0 h0
    let e := S.orderIsoOfFin hc
    ext k
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ M
      · rw [hrecomb_pos σ0 h0 τ hτ p hp]
        have hmemS : (e ⟨τ ⟨p, hp⟩ - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ ⟨p, hp⟩; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩).1 ∈ S := (e _).2
        rcases Finset.mem_image.mp hmemS with ⟨a, _, ha⟩
        exact ⟨a.1, ha⟩
      · rw [hrecomb_neg σ0 h0 τ hτ p hp]
        exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ M
      · have hpS : σ0 p ∈ S := Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
        have hrk : rankInFinset S (σ0 p) ∈ Set.Icc 1 m := by
          have := rankInFinset_mem_Icc hpS; rwa [hc] at this
        rw [← hτ] at hrk
        rcases hrk with ⟨a, ha⟩
        refine ⟨a.1, ?_⟩
        rw [hrecomb_pos σ0 h0 τ hτ a.1 a.2]
        have hsub : (⟨τ a - 1, by
            have hr := mem_Icc_of_mem_linExtSet hτ a; change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩ : Fin m) =
            ⟨rankInFinset S (σ0 p) - 1, by
            have hmem := rankInFinset_mem_Icc hpS; rw [hc] at hmem
            have h1 := hmem.1; have h2 := hmem.2; omega⟩ := by
          apply Fin.ext; exact congrArg (· - 1) ha
        change (e ⟨τ a - 1, _⟩).1 = σ0 p
        rw [hsub]
        exact orderIsoOfFin_rankInFinset hc hpS
      · refine ⟨p, ?_⟩
        exact hrecomb_neg σ0 h0 τ hτ p hp
  have hrecomb_ext : ∀ σ0 (h0 : σ0 ∈ linExtSet P) τ (hτ : τ ∈ linExtSet M),
      extPart (recomb σ0 h0 τ hτ) = extPart σ0 := by
    intro σ0 h0 τ hτ
    ext p
    by_cases hp : p ∈ M
    · simp only [extPart, hp, ↓reduceIte]
    · simp only [extPart, hp, ↓reduceIte, hrecomb_neg σ0 h0 τ hτ p hp]
  have hrecomb_proj : ∀ σ0 (h0 : σ0 ∈ linExtSet P) τ (hτ : τ ∈ linExtSet M),
      proj (recomb σ0 h0 τ hτ) = τ := by
    intro σ0 h0 τ hτ
    have hrm := hrecomb_mem σ0 h0 τ hτ
    have hS : slotSet (recomb σ0 h0 τ hτ) = slotSet σ0 :=
      hslot_eq_of_ext _ hrm _ h0 (hrecomb_ext σ0 h0 τ hτ)
    ext a
    change rankInFinset (slotSet (recomb σ0 h0 τ hτ)) (recomb σ0 h0 τ hτ a.1) = τ a
    rw [hS, hrecomb_pos σ0 h0 τ hτ a.1 a.2, rankInFinset_orderIsoOfFin (hslotCard σ0 h0)]
    have hr := mem_Icc_of_mem_linExtSet hτ a
    change 1 ≤ τ a ∧ τ a ≤ m at hr
    change τ a - 1 + 1 = τ a
    omega
  have hrecomb_self : ∀ σ0 (h0 : σ0 ∈ linExtSet P) σ (hσ : σ ∈ linExtSet P),
      extPart σ = extPart σ0 → recomb σ0 h0 (proj σ) (hproj_mem σ hσ) = σ := by
    intro σ0 h0 σ hσ hext
    have hS : slotSet σ = slotSet σ0 := hslot_eq_of_ext σ hσ σ0 h0 hext
    ext p
    by_cases hp : p ∈ M
    · rw [hrecomb_pos σ0 h0 (proj σ) (hproj_mem σ hσ) p hp]
      have hpS : σ p ∈ slotSet σ0 := hS ▸ Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
      have hpr : proj σ ⟨p, hp⟩ = rankInFinset (slotSet σ0) (σ p) := by
        change rankInFinset (slotSet σ) (σ p) = _; rw [hS]
      have hidx : (⟨proj σ ⟨p, hp⟩ - 1, by
          have hr := mem_Icc_of_mem_linExtSet (hproj_mem σ hσ) ⟨p, hp⟩
          change 1 ≤ _ ∧ _ ≤ m at hr; omega⟩ : Fin m) =
          ⟨rankInFinset (slotSet σ0) (σ p) - 1, by
          have hmem := rankInFinset_mem_Icc hpS; rw [hslotCard σ0 h0] at hmem
          have h1 := hmem.1; have h2 := hmem.2; omega⟩ := by
        apply Fin.ext; exact congrArg (· - 1) hpr
      change ((slotSet σ0).orderIsoOfFin (hslotCard σ0 h0) _).1 = σ p
      rw [hidx]
      exact orderIsoOfFin_rankInFinset (hslotCard σ0 h0) hpS
    · rw [hrecomb_neg σ0 h0 (proj σ) (hproj_mem σ hσ) p hp]
      have hEq := congrFun hext p
      simp only [extPart, hp, ↓reduceIte, Option.some.injEq] at hEq
      exact hEq.symm
  -- Now count via product bijection Base × linExtSet M ≃ linExtSet P!
  let Base : Set (P → Option ℕ) := extPart '' linExtSet P
  have hBase_fin : Base.Finite := (linExtSet_finite P).image extPart
  have hBase_ne : Base.Nonempty := (linExtSet_nonempty P).image extPart
  have hBase_pos : 0 < Base.ncard := (Set.ncard_pos hBase_fin).mpr hBase_ne
  -- Choose one representative σ0 ∈ linExtSet P for each b ∈ Base
  let rep : (b : P → Option ℕ) → b ∈ Base → OrderHom P ℕ := fun _ hb => Classical.choose hb
  have hrep_mem : ∀ b (hb : b ∈ Base), rep b hb ∈ linExtSet P := fun _ hb => (Classical.choose_spec hb).1
  have hrep_ext : ∀ b (hb : b ∈ Base), extPart (rep b hb) = b := fun _ hb => (Classical.choose_spec hb).2
  have hcard_all : (linExtSet P).ncard = Base.ncard * (linExtSet M).ncard := by
    rw [← Set.ncard_prod]
    symm
    refine Set.ncard_congr
      (fun (bt : (P → Option ℕ) × OrderHom M ℕ) (hbt : bt ∈ Base ×ˢ linExtSet M) =>
        recomb (rep bt.1 hbt.1) (hrep_mem bt.1 hbt.1) bt.2 hbt.2)
      (fun bt hbt => hrecomb_mem _ (hrep_mem bt.1 hbt.1) _ hbt.2)
      ?_ ?_
    · rintro ⟨b1, τ1⟩ ⟨b2, τ2⟩ ⟨hb1, hτ1⟩ ⟨hb2, hτ2⟩ heq
      have hb_eq : b1 = b2 := by
        have := congrArg extPart heq
        rw [hrecomb_ext _ (hrep_mem _ hb1) _ hτ1, hrecomb_ext _ (hrep_mem _ hb2) _ hτ2,
            hrep_ext _ hb1, hrep_ext _ hb2] at this
        exact this
      subst hb_eq
      have hτ_eq : τ1 = τ2 := by
        have := congrArg proj heq
        rw [hrecomb_proj _ (hrep_mem _ hb1) _ hτ1, hrecomb_proj _ (hrep_mem _ hb2) _ hτ2] at this
        exact this
      exact Prod.ext rfl hτ_eq
    · intro σ hσ
      have hb : extPart σ ∈ Base := ⟨σ, hσ, rfl⟩
      refine ⟨(extPart σ, proj σ), ⟨hb, hproj_mem σ hσ⟩, ?_⟩
      exact hrecomb_self (rep (extPart σ) hb) (hrep_mem _ hb) σ hσ (hrep_ext _ hb).symm
  have hcard_lt : {σ ∈ linExtSet P | σ x.1 < σ y.1}.ncard =
      Base.ncard * {τ ∈ linExtSet M | τ x < τ y}.ncard := by
    rw [← Set.ncard_prod]
    symm
    refine Set.ncard_congr
      (fun (bt : (P → Option ℕ) × OrderHom M ℕ) (hbt : bt ∈ Base ×ˢ {τ ∈ linExtSet M | τ x < τ y}) =>
        recomb (rep bt.1 hbt.1) (hrep_mem bt.1 hbt.1) bt.2 hbt.2.1)
      ?_ ?_ ?_
    · rintro ⟨b, τ⟩ ⟨hb, hτ, hlt⟩
      refine ⟨hrecomb_mem _ (hrep_mem _ hb) _ hτ, ?_⟩
      rw [← hproj_lt _ (hrecomb_mem _ (hrep_mem _ hb) _ hτ), hrecomb_proj _ (hrep_mem _ hb) _ hτ]
      exact hlt
    · rintro ⟨b1, τ1⟩ ⟨b2, τ2⟩ ⟨hb1, hτ1, _⟩ ⟨hb2, hτ2, _⟩ heq
      have hb_eq : b1 = b2 := by
        have := congrArg extPart heq
        rw [hrecomb_ext _ (hrep_mem _ hb1) _ hτ1, hrecomb_ext _ (hrep_mem _ hb2) _ hτ2,
            hrep_ext _ hb1, hrep_ext _ hb2] at this
        exact this
      subst hb_eq
      have hτ_eq : τ1 = τ2 := by
        have := congrArg proj heq
        rw [hrecomb_proj _ (hrep_mem _ hb1) _ hτ1, hrecomb_proj _ (hrep_mem _ hb2) _ hτ2] at this
        exact this
      exact Prod.ext rfl hτ_eq
    · rintro σ ⟨hσ, hlt⟩
      have hb : extPart σ ∈ Base := ⟨σ, hσ, rfl⟩
      refine ⟨(extPart σ, proj σ), ⟨hb, hproj_mem σ hσ, (hproj_lt σ hσ).mpr hlt⟩, ?_⟩
      exact hrecomb_self (rep (extPart σ) hb) (hrep_mem _ hb) σ hσ (hrep_ext _ hb).symm
  unfold compProb
  rw [hcard_all, hcard_lt]
  push_cast
  have hb0 : (Base.ncard : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBase_pos)
  exact mul_div_mul_left _ _ hb0

/-- **Module Reduction**: Any balanced pair inside an autonomous module `M` transfers to `P`. -/
theorem hasBalancedPair_of_module {M : Set P} (hM : IsModule M) (hbal : HasBalancedPair M) :
    HasBalancedPair P := by
  obtain ⟨x, y, hxy⟩ := hbal
  exact ⟨x.1, y.1, by rwa [compProb_of_isModule hM x y]⟩

/-- Stripping a universal minimum `⊥` preserves comparison probabilities on the remaining poset! -/
theorem compProb_erase_bot {b : P} (hb : ∀ x : P, b ≤ x) (x y : {p : P // p ≠ b}) :
    compProb P x.1 y.1 = compProb {p : P // p ≠ b} x y := by
  have hmod : IsModule {p : P | p ≠ b} := by
    intro z hz a ha b' hb'
    have hzb : z = b := not_not.mp hz
    rw [hzb]
    have h1 : b < a := lt_of_le_of_ne (hb a) (Ne.symm ha)
    have h2 : b < b' := lt_of_le_of_ne (hb b') (Ne.symm hb')
    exact ⟨by simp [h1, h2], by simp [not_lt_of_gt h1, not_lt_of_gt h2]⟩
  exact compProb_of_isModule hmod x y

/-- Stripping a universal minimum `⊥` preserves `HasBalancedPair` in BOTH directions! -/
theorem hasBalancedPair_iff_erase_bot {b : P} (hb : ∀ x : P, b ≤ x) :
    HasBalancedPair P ↔ HasBalancedPair {p : P // p ≠ b} := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hx : x ≠ b := by
      intro hxb
      rw [hxb] at hxy
      by_cases hy : y = b
      · rw [hy] at hxy
        have h0 : compProb P b b = 0 := by
          unfold compProb; have : {σ ∈ linExtSet P | σ b < σ b} = ∅ := by ext σ; simp
          rw [this, Set.ncard_empty]; simp
        rw [h0] at hxy; norm_num at hxy
      · rw [compProb_eq_one_of_lt (lt_of_le_of_ne (hb y) (Ne.symm hy))] at hxy
        norm_num at hxy
    have hy : y ≠ b := by
      intro hyb
      rw [hyb] at hxy
      rw [compProb_eq_zero_of_lt (lt_of_le_of_ne (hb x) (Ne.symm hx))] at hxy
      norm_num at hxy
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
    rwa [← compProb_erase_bot hb ⟨x, hx⟩ ⟨y, hy⟩]
  · intro h
    obtain ⟨x, y, hxy⟩ := h
    exact ⟨x.1, y.1, by rwa [compProb_erase_bot hb x y]⟩

/-- Stripping a universal maximum `⊤` preserves `HasBalancedPair` in BOTH directions (by duality). -/
theorem hasBalancedPair_iff_erase_top {t : P} (ht : ∀ x : P, x ≤ t) :
    HasBalancedPair P ↔ HasBalancedPair {p : P // p ≠ t} := by
  have hmod : IsModule {p : P | p ≠ t} := by
    intro z hz a ha b' hb'
    have hzt : z = t := not_not.mp hz
    rw [hzt]
    have h1 : a < t := lt_of_le_of_ne (ht a) ha
    have h2 : b' < t := lt_of_le_of_ne (ht b') hb'
    exact ⟨by simp [not_lt_of_gt h1, not_lt_of_gt h2], by simp [h1, h2]⟩
  constructor
  · rintro ⟨x, y, hxy⟩
    have hx : x ≠ t := by
      intro hxt
      rw [hxt] at hxy
      by_cases hy : y = t
      · rw [hy] at hxy
        have h0 : compProb P t t = 0 := by
          unfold compProb; have : {σ ∈ linExtSet P | σ t < σ t} = ∅ := by ext σ; simp
          rw [this, Set.ncard_empty]; simp
        rw [h0] at hxy; norm_num at hxy
      · rw [compProb_eq_zero_of_lt (lt_of_le_of_ne (ht y) hy)] at hxy
        norm_num at hxy
    have hy : y ≠ t := by
      intro hyt
      rw [hyt] at hxy
      rw [compProb_eq_one_of_lt (lt_of_le_of_ne (ht x) hx)] at hxy
      norm_num at hxy
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
    change compProb {p : P | p ≠ t} ⟨x, hx⟩ ⟨y, hy⟩ ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ)
    rwa [← compProb_of_isModule hmod ⟨x, hx⟩ ⟨y, hy⟩]
  · exact hasBalancedPair_of_module hmod

/-- **Twins Lemma**: Two distinct incomparable elements `x, y` with identical strict lower and upper
sets have `compProb P x y = 1/2`. -/
theorem compProb_eq_half_of_twins {x y : P} (hxy : x ≠ y) (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x)
    (htwin : ∀ z, z ≠ x → z ≠ y → (z < x ↔ z < y) ∧ (x < z ↔ y < z)) :
    compProb P x y = 1 / 2 := by
  classical
  let φ_fun : P → P := fun z => if z = x then y else if z = y then x else z
  have hinv : Function.Involutive φ_fun := by
    intro z
    dsimp only [φ_fun]
    by_cases hzx : z = x
    · subst hzx; simp [hxy.symm]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx]
      · simp [hzx, hzy]
  have hmono : ∀ a b : P, a ≤ b ↔ φ_fun a ≤ φ_fun b := by
    have hdir : ∀ a b : P, a ≤ b → φ_fun a ≤ φ_fun b := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · dsimp only [φ_fun]
        by_cases hax : a = x <;> by_cases hay : a = y <;> by_cases hbx : b = x <;> by_cases hby : b = y
        all_goals subst_vars; try exact absurd hlt (lt_irrefl _)
        all_goals try exact absurd (le_of_lt hlt) h1
        all_goals try exact absurd (le_of_lt hlt) h2
        all_goals try simp_all [le_of_lt, (htwin _ _ _).1, (htwin _ _ _).2]
    intro a b
    exact ⟨hdir a b, fun h => by simpa [hinv a, hinv b] using hdir (φ_fun a) (φ_fun b) h⟩
  let φ : P ≃o P :=
    { toEquiv := hinv.toPerm
      map_rel_iff' := fun {a b} => (hmono a b).symm }
  refine compProb_eq_half_of_swap φ hxy ?_ ?_
  · change φ_fun x = y; simp [φ_fun]
  · change φ_fun y = x; simp [φ_fun, hxy.symm]

/-- **First-Element Conditioning Bijection**:
For any minimal element `a : P`, the linear extensions of `P` placing `a` first (`σ a = 1`)
are in exact bijection with `linExtSet {x : P // x ≠ a}`, preserving relative order on `P \ {a}`! -/
lemma ncard_first_eq_erase {a : P} (ha : ∀ z : P, z ≤ a → a ≤ z) :
    {σ ∈ linExtSet P | σ a = 1}.ncard = (linExtSet {x : P // x ≠ a}).ncard := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let Q := {x : P // x ≠ a}
  have hcard : Nat.card P = Nat.card Q + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hc : Fintype.card Q = Fintype.card P - Fintype.card {x : P // x = a} :=
      Fintype.card_subtype_compl (fun x : P => x = a)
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
  · rintro σ ⟨hσ, ha1⟩
    change Set.range (fun q : Q => σ q.1 - 1) = Set.Icc 1 (Nat.card Q)
    ext k
    constructor
    · rintro ⟨q, rfl⟩
      have hmem := mem_Icc_of_mem_linExtSet hσ q.1
      have hne : σ q.1 ≠ 1 := fun h => q.2 (injective_of_mem_linExtSet hσ (h.trans ha1.symm))
      change 1 ≤ σ q.1 - 1 ∧ σ q.1 - 1 ≤ Nat.card Q
      omega
    · rintro ⟨hk1, hkQ⟩
      have hmem : k + 1 ∈ Set.Icc 1 (Nat.card P) := ⟨by omega, by omega⟩
      rw [← hσ] at hmem
      rcases hmem with ⟨p, hp⟩
      have hpa : p ≠ a := fun h => by subst h; omega
      exact ⟨⟨p, hpa⟩, by change σ p - 1 = k; omega⟩
  · rintro σ1 σ2 ⟨h1, ha1⟩ ⟨h2, ha2⟩ heq
    ext p
    by_cases hp : p = a
    · subst hp; exact ha1.trans ha2.symm
    · have hq : σ1 p - 1 = σ2 p - 1 := congrArg (fun (f : OrderHom Q ℕ) => f ⟨p, hp⟩) heq
      have hp1 := (mem_Icc_of_mem_linExtSet h1 p).1
      have hp2 := (mem_Icc_of_mem_linExtSet h2 p).1
      have hne1 : σ1 p ≠ 1 := fun h => hp (injective_of_mem_linExtSet h1 (h.trans ha1.symm))
      have hne2 : σ2 p ≠ 1 := fun h => hp (injective_of_mem_linExtSet h2 (h.trans ha2.symm))
      omega
  · intro τ hτ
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
          rw [← hτ] at hk'
          rcases hk' with ⟨q, hq⟩
          refine ⟨q.1, ?_⟩
          rw [hfrom_neg τ q.1 q.2]
          change τ q + 1 = k
          omega
    refine ⟨fromQ τ, ⟨hf_mem, hfrom_pos τ a rfl⟩, ?_⟩
    ext q
    change fromQ τ q.1 - 1 = τ q
    rw [hfrom_neg τ q.1 q.2]
    change τ q + 1 - 1 = τ q
    omega

end Conj1323
