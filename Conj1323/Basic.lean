import Mathlib

/-!
# Basic infrastructure for the 1/3–2/3 Conjecture

We connect the upstream `total_ext : Set (OrderHom P ℕ)` formulation to finite cardinalities,
prove that `total_ext` is finite and nonempty for every finite partial order `P` (via
topological sorting / Szpilrajn for finite posets), establish `P(x < y) + P(y < x) = 1`
for `x ≠ y`, order-isomorphism invariance, and order duality (`Pᵒᵈ`).
-/

namespace Conj1323

open Set Finset

variable {P : Type*} [Finite P] [PartialOrder P]

/-- Canonical set of linear extensions of `P` as order-preserving maps `P →o ℕ`
with image `Set.Icc 1 (Nat.card P)`. -/
def linExtSet (P : Type*) [Finite P] [PartialOrder P] : Set (OrderHom P ℕ) :=
  {σ | Set.range σ = Set.Icc 1 (Nat.card P)}

lemma eq_linExtSet {total_ext : Set (OrderHom P ℕ)}
    (h : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    total_ext = linExtSet P := by
  ext σ; exact h σ

/-- Every `σ ∈ linExtSet P` is injective, because `P` and `Set.Icc 1 (Nat.card P)` have the
same finite cardinality and `σ` maps `P` onto `Set.Icc 1 (Nat.card P)`. -/
lemma injective_of_mem_linExtSet {σ : OrderHom P ℕ} (hσ : σ ∈ linExtSet P) :
    Function.Injective σ := by
  let _ : Fintype P := Fintype.ofFinite P
  let f : P → Finset.Icc 1 (Nat.card P) := fun x =>
    ⟨σ x, by
      have hx : σ x ∈ Set.Icc 1 (Nat.card P) := hσ ▸ Set.mem_range_self x
      exact Finset.mem_Icc.mpr hx⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨k, hk⟩
    have hk' : k ∈ Set.range σ := hσ.symm ▸ Finset.mem_Icc.mp hk
    obtain ⟨x, hx⟩ := hk'
    exact ⟨x, Subtype.ext hx⟩
  have hcard : Fintype.card P = Fintype.card (Finset.Icc 1 (Nat.card P)) := by
    rw [Fintype.card_coe, Nat.card_Icc, Nat.card_eq_fintype_card]
    omega
  have hinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩ |>.1
  intro x y hxy
  exact hinj (Subtype.ext hxy)

/-- Every `σ ∈ linExtSet P` is strictly monotone (`x < y → σ x < σ y`). -/
lemma strictMono_of_mem_linExtSet {σ : OrderHom P ℕ} (hσ : σ ∈ linExtSet P) :
    StrictMono σ :=
  σ.monotone.strictMono_of_injective (injective_of_mem_linExtSet hσ)

/-- Every `σ ∈ linExtSet P` takes values in `Set.Icc 1 (Nat.card P)`. -/
lemma mem_Icc_of_mem_linExtSet {σ : OrderHom P ℕ} (hσ : σ ∈ linExtSet P) (x : P) :
    1 ≤ σ x ∧ σ x ≤ Nat.card P := by
  have : σ x ∈ Set.Icc 1 (Nat.card P) := hσ ▸ Set.mem_range_self x
  exact this

/-- `linExtSet P` is finite. -/
lemma linExtSet_finite (P : Type*) [Finite P] [PartialOrder P] :
    (linExtSet P).Finite := by
  let _ : Fintype P := Fintype.ofFinite P
  let embed : linExtSet P → (P → Fin (Nat.card P + 1)) := fun σ x =>
    ⟨σ.1 x, Nat.lt_succ_of_le (mem_Icc_of_mem_linExtSet σ.2 x).2⟩
  have hinj : Function.Injective embed := by
    intro a b hab
    apply Subtype.ext
    ext x
    have := congrFun hab x
    exact congrArg Fin.val this
  exact Set.finite_coe_iff.mp (Finite.of_injective embed hinj)

/-- Existence of a linear extension for every finite partial order (topological sort by
strong induction on `Fintype.card P`, stripping a minimal element at each step). -/
lemma linExtSet_nonempty_aux :
    ∀ n : ℕ, ∀ (P : Type*) [Fintype P] [PartialOrder P],
      Fintype.card P = n → (linExtSet P).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩, ?_⟩
    change Set.range (isEmptyElim : P → ℕ) = Set.Icc 1 (Nat.card P)
    rw [Nat.card_eq_fintype_card, hcard]
    ext k
    simp
  | succ m ih =>
    intro P _ _ hcard
    classical
    have hne : (Finset.univ : Finset P).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, _, ha_min⟩ := Finset.exists_minimal hne
    let Q := {x : P // x ≠ a}
    have hQcard : Fintype.card Q = m := by
      have hc : Fintype.card Q = Fintype.card P - Fintype.card {x : P // x = a} :=
        Fintype.card_subtype_compl (fun x : P => x = a)
      rw [Fintype.card_subtype_eq, hcard] at hc
      omega
    obtain ⟨τ, hτ⟩ := ih Q hQcard
    have hτ_range : Set.range τ = Set.Icc 1 m := by
      simpa [linExtSet, Nat.card_eq_fintype_card, hQcard] using hτ
    -- Define σ : P → ℕ by σ a = 1, σ x = τ ⟨x, hx⟩ + 1 for x ≠ a
    let f : P → ℕ := fun x => if hx : x = a then 1 else τ ⟨x, hx⟩ + 1
    have hf_mono : Monotone f := by
      intro x y hxy
      dsimp only [f]
      by_cases hx : x = a <;> by_cases hy : y = a
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceDIte]
        have : 1 ≤ τ ⟨y, hy⟩ := by
          have hyr : τ ⟨y, hy⟩ ∈ Set.Icc 1 m := hτ_range ▸ Set.mem_range_self (⟨y, hy⟩ : Q)
          exact hyr.1
        omega
      · exfalso
        have hxa : x ≤ a := hy ▸ hxy
        have hax : a ≤ x := ha_min (Finset.mem_univ x) hxa
        exact hx (le_antisymm hxa hax)
      · simp only [hx, hy, ↓reduceDIte]
        have hlt : (⟨x, hx⟩ : Q) ≤ ⟨y, hy⟩ := hxy
        have := τ.monotone hlt
        omega
    refine ⟨⟨f, hf_mono⟩, ?_⟩
    change Set.range f = Set.Icc 1 (Nat.card P)
    rw [Nat.card_eq_fintype_card, hcard]
    ext k
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [f]
      by_cases hx : x = a
      · simp [hx]
      · simp only [hx, ↓reduceDIte]
        have hxr : τ ⟨x, hx⟩ ∈ Set.Icc 1 m := hτ_range ▸ Set.mem_range_self (⟨x, hx⟩ : Q)
        exact ⟨by have := hxr.1; omega, by have := hxr.2; omega⟩
    · rintro ⟨hk1, hkm⟩
      by_cases h1 : k = 1
      · exact ⟨a, by simp [f, h1]⟩
      · have hk' : k - 1 ∈ Set.Icc 1 m := ⟨by omega, by omega⟩
        rw [← hτ_range] at hk'
        obtain ⟨⟨x, hx⟩, hkx⟩ := hk'
        refine ⟨x, ?_⟩
        dsimp only [f]
        simp only [hx, ↓reduceDIte]
        omega

lemma linExtSet_nonempty (P : Type*) [Finite P] [PartialOrder P] :
    (linExtSet P).Nonempty := by
  let _ : Fintype P := Fintype.ofFinite P
  exact linExtSet_nonempty_aux (Fintype.card P) P rfl

lemma linExtSet_ncard_pos (P : Type*) [Finite P] [PartialOrder P] :
    0 < (linExtSet P).ncard :=
  (Set.ncard_pos (linExtSet_finite P)).mpr (linExtSet_nonempty P)

/-- The comparison probability `P(σ x < σ y)` over uniform random `σ ∈ linExtSet P`. -/
noncomputable def compProb (P : Type*) [Finite P] [PartialOrder P] (x y : P) : ℚ :=
  (({σ ∈ linExtSet P | σ x < σ y}.ncard : ℕ) : ℚ) / ((linExtSet P).ncard : ℚ)

/-- Statement of the 1/3–2/3 property for a specific finite partial order `P`. -/
def HasBalancedPair (P : Type*) [Finite P] [PartialOrder P] : Prop :=
  ∃ x y : P, compProb P x y ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ)

/-- Exact bridge to the upstream target `Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3`. -/
lemma hasBalancedPair_iff_upstream (P : Type) [Finite P] [PartialOrder P]
    (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    HasBalancedPair P ↔
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) := by
  have h := eq_linExtSet total_ext_def
  subst h
  rfl

/-- Count of linear extensions with `σ x < σ y` plus `σ y < σ x` equals total count when `x ≠ y`. -/
lemma ncard_lt_add_gt {x y : P} (hxy : x ≠ y) :
    {σ ∈ linExtSet P | σ x < σ y}.ncard + {σ ∈ linExtSet P | σ y < σ x}.ncard =
      (linExtSet P).ncard := by
  have hfin : (linExtSet P).Finite := linExtSet_finite P
  have hdisj : Disjoint {σ ∈ linExtSet P | σ x < σ y} {σ ∈ linExtSet P | σ y < σ x} := by
    rw [Set.disjoint_left]
    intro σ h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : {σ ∈ linExtSet P | σ x < σ y} ∪ {σ ∈ linExtSet P | σ y < σ x} = linExtSet P := by
    ext σ
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hσ
      have hne : σ x ≠ σ y := fun heq => hxy (injective_of_mem_linExtSet hσ heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hσ, hlt⟩
      · exact Or.inr ⟨hσ, hgt⟩
  rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1), hunion]

/-- `compProb P x y + compProb P y x = 1` for `x ≠ y`. -/
lemma compProb_add_swap {x y : P} (hxy : x ≠ y) :
    compProb P x y + compProb P y x = 1 := by
  unfold compProb
  have hpos : ((linExtSet P).ncard : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (linExtSet_ncard_pos P))
  rw [← add_div, ← Nat.cast_add, ncard_lt_add_gt hxy, div_self hpos]

lemma compProb_nonneg (x y : P) : 0 ≤ compProb P x y := by
  unfold compProb; positivity

lemma compProb_le_one (x y : P) : compProb P x y ≤ 1 := by
  unfold compProb
  have hpos : (0 : ℚ) < ((linExtSet P).ncard : ℚ) := Nat.cast_pos.mpr (linExtSet_ncard_pos P)
  rw [div_le_one hpos]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ h => h.1) (linExtSet_finite P))

lemma compProb_eq_one_of_lt {x y : P} (hxy : x < y) : compProb P x y = 1 := by
  unfold compProb
  have hsub : {σ ∈ linExtSet P | σ x < σ y} = linExtSet P := by
    ext σ
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hσ
    exact strictMono_of_mem_linExtSet hσ hxy
  rw [hsub]
  have hpos : ((linExtSet P).ncard : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (linExtSet_ncard_pos P))
  exact div_self hpos

lemma compProb_eq_zero_of_lt {x y : P} (hxy : x < y) : compProb P y x = 0 := by
  have h1 := compProb_add_swap (ne_of_lt hxy)
  rw [compProb_eq_one_of_lt hxy] at h1
  linarith

/-- Order-isomorphisms preserve comparison probabilities! -/
lemma compProb_orderIso {Q : Type*} [Finite Q] [PartialOrder Q] (e : P ≃o Q) (x y : P) :
    compProb Q (e x) (e y) = compProb P x y := by
  unfold compProb
  let push : OrderHom Q ℕ → OrderHom P ℕ := fun τ => ⟨fun p => τ (e p), τ.monotone.comp e.monotone⟩
  let pull : OrderHom P ℕ → OrderHom Q ℕ := fun σ => ⟨fun q => σ (e.symm q), σ.monotone.comp e.symm.monotone⟩
  have hcardPQ : Nat.card P = Nat.card Q := Nat.card_congr e.toEquiv
  have hpush_mem : ∀ τ ∈ linExtSet Q, push τ ∈ linExtSet P := by
    intro τ hτ
    change Set.range (fun p => τ (e p)) = Set.Icc 1 (Nat.card P)
    rw [hcardPQ, ← hτ]
    ext k
    simp only [Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ => ⟨e p, hp⟩, fun ⟨q, hq⟩ => ⟨e.symm q, by simpa using hq⟩⟩
  have hpull_mem : ∀ σ ∈ linExtSet P, pull σ ∈ linExtSet Q := by
    intro σ hσ
    change Set.range (fun q => σ (e.symm q)) = Set.Icc 1 (Nat.card Q)
    rw [← hcardPQ, ← hσ]
    ext k
    simp only [Set.mem_range]
    exact ⟨fun ⟨q, hq⟩ => ⟨e.symm q, hq⟩, fun ⟨p, hp⟩ => ⟨e p, by simpa using hp⟩⟩
  have hbij_all : (linExtSet Q).ncard = (linExtSet P).ncard := by
    refine Set.ncard_congr (fun τ _ => push τ) hpush_mem ?_ ?_
    · intro τ1 τ2 _ _ heq
      ext q
      have := congrArg (fun (f : OrderHom P ℕ) => f (e.symm q)) heq
      simpa [push] using this
    · intro σ hσ
      refine ⟨pull σ, hpull_mem σ hσ, ?_⟩
      ext p; simp [push, pull]
  have hbij_lt : {τ ∈ linExtSet Q | τ (e x) < τ (e y)}.ncard =
      {σ ∈ linExtSet P | σ x < σ y}.ncard := by
    refine Set.ncard_congr (fun τ _ => push τ) ?_ ?_ ?_
    · rintro τ ⟨hτ, hlt⟩
      exact ⟨hpush_mem τ hτ, hlt⟩
    · intro τ1 τ2 _ _ heq
      ext q
      have := congrArg (fun (f : OrderHom P ℕ) => f (e.symm q)) heq
      simpa [push] using this
    · rintro σ ⟨hσ, hlt⟩
      refine ⟨pull σ, ⟨hpull_mem σ hσ, by simpa [pull] using hlt⟩, ?_⟩
      ext p; simp [push, pull]
  rw [hbij_all, hbij_lt]

/-- Order-isomorphism invariance of `HasBalancedPair`. -/
lemma hasBalancedPair_of_orderIso {Q : Type*} [Finite Q] [PartialOrder Q] (e : P ≃o Q) :
    HasBalancedPair P ↔ HasBalancedPair Q := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨e x, e y, by rwa [compProb_orderIso e x y]⟩
  · rintro ⟨x, y, h⟩
    refine ⟨e.symm x, e.symm y, ?_⟩
    have hEq := compProb_orderIso e (e.symm x) (e.symm y)
    simp only [OrderIso.apply_symm_apply] at hEq
    rwa [← hEq]

/-- Order duality: reversing every linear extension `σ ↦ (n + 1) - σ` shows
`compProb Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = compProb P y x`. -/
lemma compProb_dual (x y : P) :
    compProb Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = compProb P y x := by
  unfold compProb
  let n := Nat.card P
  have hcard_dual : Nat.card Pᵒᵈ = n := Nat.card_congr OrderDual.ofDual
  let rev : OrderHom P ℕ → OrderHom Pᵒᵈ ℕ := fun σ =>
    ⟨fun p => n + 1 - σ (OrderDual.ofDual p), fun a b hab => by
      have hba : OrderDual.ofDual b ≤ OrderDual.ofDual a := hab
      exact Nat.sub_le_sub_left (σ.monotone hba) (n + 1)⟩
  let revInv : OrderHom Pᵒᵈ ℕ → OrderHom P ℕ := fun τ =>
    ⟨fun p => n + 1 - τ (OrderDual.toDual p), fun a b hab => by
      have hba : OrderDual.toDual b ≤ OrderDual.toDual a := hab
      exact Nat.sub_le_sub_left (τ.monotone hba) (n + 1)⟩
  have hrev_mem : ∀ σ ∈ linExtSet P, rev σ ∈ linExtSet Pᵒᵈ := by
    intro σ hσ
    change Set.range (fun p : Pᵒᵈ => n + 1 - σ (OrderDual.ofDual p)) = Set.Icc 1 (Nat.card Pᵒᵈ)
    rw [hcard_dual]
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨p, rfl⟩
      have hp := mem_Icc_of_mem_linExtSet hσ (OrderDual.ofDual p)
      omega
    · rintro ⟨hk1, hkn⟩
      have hk' : n + 1 - k ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
      rw [← hσ] at hk'
      obtain ⟨p, hp⟩ := hk'
      refine ⟨OrderDual.toDual p, ?_⟩
      change n + 1 - σ p = k
      rw [hp]; omega
  have hrevInv_mem : ∀ τ ∈ linExtSet Pᵒᵈ, revInv τ ∈ linExtSet P := by
    intro τ hτ
    change Set.range (fun p : P => n + 1 - τ (OrderDual.toDual p)) = Set.Icc 1 n
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨p, rfl⟩
      have hp := mem_Icc_of_mem_linExtSet hτ (OrderDual.toDual p)
      rw [hcard_dual] at hp
      omega
    · rintro ⟨hk1, hkn⟩
      have hk' : n + 1 - k ∈ Set.Icc 1 (Nat.card Pᵒᵈ) := by rw [hcard_dual]; exact ⟨by omega, by omega⟩
      rw [← hτ] at hk'
      obtain ⟨p, hp⟩ := hk'
      refine ⟨OrderDual.ofDual p, ?_⟩
      change n + 1 - τ p = k
      rw [hp]; omega
  have hrev_left : ∀ σ ∈ linExtSet P, revInv (rev σ) = σ := by
    intro σ hσ
    ext p
    have hp := mem_Icc_of_mem_linExtSet hσ p
    change n + 1 - (n + 1 - σ p) = σ p
    omega
  have hrev_right : ∀ τ ∈ linExtSet Pᵒᵈ, rev (revInv τ) = τ := by
    intro τ hτ
    ext p
    have hp := mem_Icc_of_mem_linExtSet hτ p
    rw [hcard_dual] at hp
    change n + 1 - (n + 1 - τ p) = τ p
    omega
  have hbij_all : (linExtSet Pᵒᵈ).ncard = (linExtSet P).ncard := by
    symm
    refine Set.ncard_congr (fun σ _ => rev σ) hrev_mem ?_ ?_
    · intro σ1 σ2 h1 h2 heq
      rw [← hrev_left σ1 h1, ← hrev_left σ2 h2, heq]
    · intro τ hτ
      exact ⟨revInv τ, hrevInv_mem τ hτ, hrev_right τ hτ⟩
  have hbij_lt : {τ ∈ linExtSet Pᵒᵈ | τ (OrderDual.toDual x) < τ (OrderDual.toDual y)}.ncard =
      {σ ∈ linExtSet P | σ y < σ x}.ncard := by
    symm
    refine Set.ncard_congr (fun σ _ => rev σ) ?_ ?_ ?_
    · rintro σ ⟨hσ, hlt⟩
      refine ⟨hrev_mem σ hσ, ?_⟩
      have hx := mem_Icc_of_mem_linExtSet hσ x
      have hy := mem_Icc_of_mem_linExtSet hσ y
      change n + 1 - σ x < n + 1 - σ y
      omega
    · rintro σ1 σ2 ⟨h1, _⟩ ⟨h2, _⟩ heq
      rw [← hrev_left σ1 h1, ← hrev_left σ2 h2, heq]
    · rintro τ ⟨hτ, hlt⟩
      refine ⟨revInv τ, ⟨hrevInv_mem τ hτ, ?_⟩, hrev_right τ hτ⟩
      have hx := mem_Icc_of_mem_linExtSet hτ (OrderDual.toDual x)
      have hy := mem_Icc_of_mem_linExtSet hτ (OrderDual.toDual y)
      rw [hcard_dual] at hx hy
      change n + 1 - τ (OrderDual.toDual y) < n + 1 - τ (OrderDual.toDual x)
      omega
  rw [hbij_all, hbij_lt]

lemma hasBalancedPair_dual : HasBalancedPair Pᵒᵈ ↔ HasBalancedPair P := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨OrderDual.ofDual y, OrderDual.ofDual x, ?_⟩
    have hEq := compProb_dual (OrderDual.ofDual x) (OrderDual.ofDual y)
    simp only [OrderDual.toDual_ofDual] at hEq
    rwa [← hEq]
  · rintro ⟨x, y, h⟩
    refine ⟨OrderDual.toDual y, OrderDual.toDual x, ?_⟩
    rwa [compProb_dual]

end Conj1323
