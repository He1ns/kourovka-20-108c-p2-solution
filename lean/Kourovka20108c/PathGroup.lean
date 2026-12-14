import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Kourovka20108c.BilinearGroup

namespace Kourovka20108c

section ZMod2Helpers

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r
  decide

lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

lemma pi_zmod2_eq_iff_add_eq_zero {α : Type*} (x y : α → ZMod 2) :
    x = y ↔ x + y = 0 := by
  constructor
  · intro h
    subst h
    ext i
    exact charTwo_add_self (x i)
  · intro h
    ext i
    have hi := congrFun h i
    exact (zmod2_add_eq_zero_iff (x i) (y i)).mp hi

lemma pi_zmod2_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ZMod 2) :
    v = ∑ i : α, v i • Pi.single i (1 : ZMod 2) := by
  ext j
  simp [Pi.single_apply, Finset.sum_apply]

lemma add_map_zmod2_smul {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (f : M → N) (hf0 : f 0 = 0) (r : ZMod 2) (x : M) :
    f (r • x) = r • f x := by
  rcases zmod2_cases r with h | h
  · rw [h]; simp [hf0]
  · rw [h]; simp

lemma add_map_zmod2_sum {α M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (f : M → N) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (s : Finset α) (g : α → M) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hfadd, ih, Finset.sum_insert ha]

end ZMod2Helpers

section PathGroupDef

/-- Standard basis vector `e_i ∈ F_2^{m+1}`. -/
abbrev eVec (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) → ZMod 2 :=
  Pi.single i (1 : ZMod 2)

/-- Standard basis vector `z_k ∈ F_2^m`. -/
abbrev zVec (m : ℕ) (k : Fin m) : Fin m → ZMod 2 :=
  Pi.single k (1 : ZMod 2)

/-- Bilinear map `β₀ : F_2^{m+1} × F_2^{m+1} → F_2^m` defining the path-graph group `P_{m+1}`
    of order `2^(2m+1)`. -/
def pathBeta (m : ℕ) :
    (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2]
      (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun a :=
    { toFun := fun b k =>
        a k.succ * b k.castSucc +
          if h : k.val + 2 ≤ m then a ⟨k.val + 2, by omega⟩ * b ⟨k.val + 2, by omega⟩ else 0
      map_add' := fun b₁ b₂ => by
        ext k
        by_cases h : k.val + 2 ≤ m <;>
          simp only [h, ↓reduceDIte, Pi.add_apply, mul_add] <;> ring
      map_smul' := fun r b => by
        ext k
        by_cases h : k.val + 2 ≤ m <;> simp [h] <;> try ring }
  map_add' a₁ a₂ := by
    ext b k
    by_cases h : k.val + 2 ≤ m <;>
      simp only [h, ↓reduceDIte, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, add_mul] <;> ring
  map_smul' r a := by
    ext b k
    by_cases h : k.val + 2 ≤ m <;>
      simp only [h, ↓reduceDIte, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] <;> try ring

/-- The path-graph special 2-group `P_{m+1}` of order `2^(2m+1)` (so `m ≥ 3` corresponds to `n ≥ 4`). -/
abbrev PathGroup (m : ℕ) := BilinGroup (pathBeta m)

instance (m : ℕ) : Fintype (PathGroup m) :=
  Fintype.ofEquiv _ (BilinGroup.equivProd (pathBeta m)).symm

/-- Commutator form `ω(u, v) = β₀(u, v) + β₀(v, u)`. -/
def pathOmega (m : ℕ) (u v : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  pathBeta m u v + pathBeta m v u

/-- Squaring form `q(u) = β₀(u, u)`. -/
def pathQ (m : ℕ) (u : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  pathBeta m u u

lemma pathOmega_apply (m : ℕ) (u v : Fin (m + 1) → ZMod 2) (k : Fin m) :
    pathOmega m u v k = u k.succ * v k.castSucc + v k.succ * u k.castSucc := by
  simp only [pathOmega, Pi.add_apply, pathBeta, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : k.val + 2 ≤ m
  · simp only [h, ↓reduceDIte]
    have hc : u ⟨k.val + 2, by omega⟩ * v ⟨k.val + 2, by omega⟩ +
        v ⟨k.val + 2, by omega⟩ * u ⟨k.val + 2, by omega⟩ = 0 := by
      rw [mul_comm (v ⟨k.val + 2, by omega⟩)]
      exact charTwo_add_self _
    calc
      u k.succ * v k.castSucc + u ⟨k.val + 2, by omega⟩ * v ⟨k.val + 2, by omega⟩ +
          (v k.succ * u k.castSucc + v ⟨k.val + 2, by omega⟩ * u ⟨k.val + 2, by omega⟩)
          = u k.succ * v k.castSucc + v k.succ * u k.castSucc +
            (u ⟨k.val + 2, by omega⟩ * v ⟨k.val + 2, by omega⟩ +
              v ⟨k.val + 2, by omega⟩ * u ⟨k.val + 2, by omega⟩) := by ring
      _ = u k.succ * v k.castSucc + v k.succ * u k.castSucc := by rw [hc, add_zero]
  · simp only [h, ↓reduceDIte, add_zero]

lemma pathOmega_apply_nat (m : ℕ) (u v : Fin (m + 1) → ZMod 2) (k : ℕ) (hk : k < m) :
    pathOmega m u v ⟨k, hk⟩ =
      u ⟨k + 1, by omega⟩ * v ⟨k, by omega⟩ + v ⟨k + 1, by omega⟩ * u ⟨k, by omega⟩ := by
  simpa [Fin.castSucc, Fin.succ] using pathOmega_apply m u v ⟨k, hk⟩

lemma pathQ_apply (m : ℕ) (u : Fin (m + 1) → ZMod 2) (k : Fin m) :
    pathQ m u k =
      u k.castSucc * u k.succ +
        if h : k.val + 2 < m + 1 then u ⟨k.val + 2, h⟩ else 0 := by
  simp only [pathQ, pathBeta, LinearMap.coe_mk, AddHom.coe_mk, Nat.lt_succ_iff]
  rw [mul_comm (u k.succ) (u k.castSucc)]
  by_cases h : k.val + 2 ≤ m
  · simp [h, zmod2_mul_self]
  · simp [h]

lemma pathQ_apply_lt (m : ℕ) (u : Fin (m + 1) → ZMod 2) (k : ℕ) (hk : k + 2 < m + 1) :
    pathQ m u ⟨k, by omega⟩ =
      u ⟨k, by omega⟩ * u ⟨k + 1, by omega⟩ + u ⟨k + 2, hk⟩ := by
  have h := pathQ_apply m u ⟨k, by omega⟩
  simpa [hk, Fin.castSucc, Fin.succ] using h

lemma pathQ_apply_last {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ZMod 2) :
    pathQ m u ⟨m - 1, by omega⟩ =
      u ⟨m - 1, by omega⟩ * u ⟨m, by omega⟩ := by
  have h := pathQ_apply m u ⟨m - 1, by omega⟩
  have hnot : ¬ (m - 1 + 2 < m + 1) := by omega
  have hs : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ := by
    ext; simp; omega
  have hc : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
  rw [h, hc, hs]
  simp [hnot]

/-- Basis evaluations of `pathOmega` and `pathQ`. -/
lemma pathOmega_eVec_adj (m : ℕ) (k : ℕ) (hk : k < m) :
    pathOmega m (eVec m ⟨k, by omega⟩) (eVec m ⟨k + 1, by omega⟩) = zVec m ⟨k, hk⟩ := by
  ext r
  rw [pathOmega_apply_nat m _ _ r.val r.isLt]
  simp only [eVec, zVec, Pi.single_apply, Fin.ext_iff]
  by_cases hr : r.val = k
  · have h1 : ¬ (r.val + 1 = k) := by omega
    have h2 : r.val + 1 = k + 1 := by omega
    simp [hr, h1, h2]
  · have h3 : ¬ (r.val + 1 = k ∧ r.val = k + 1) := by omega
    by_cases h4 : r.val + 1 = k
    · have h5 : ¬ (r.val = k + 1) := by omega
      have h6 : ¬ (r.val + 1 = k + 1) := by omega
      simp [hr, h4, h5, h6]
    · simp [hr, h4]

lemma pathOmega_eVec_adj_symm (m : ℕ) (k : ℕ) (hk : k < m) :
    pathOmega m (eVec m ⟨k + 1, by omega⟩) (eVec m ⟨k, by omega⟩) = zVec m ⟨k, hk⟩ := by
  have hsym : ∀ u v, pathOmega m u v = pathOmega m v u := fun u v => add_comm _ _
  rw [hsym]
  exact pathOmega_eVec_adj m k hk

lemma pathOmega_eVec_far (m : ℕ) {i j : ℕ} (hi : i < m + 1) (hj : j < m + 1)
    (hfar : i + 1 < j ∨ j + 1 < i) :
    pathOmega m (eVec m ⟨i, hi⟩) (eVec m ⟨j, hj⟩) = 0 := by
  ext r
  rw [pathOmega_apply_nat m _ _ r.val r.isLt]
  simp only [eVec, Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
  by_cases h1 : r.val + 1 = i
  · have h2 : ¬ (r.val = j) := by omega
    have h3 : ¬ (r.val = i) := by omega
    simp [h1, h2, h3] <;> omega
  · by_cases h4 : r.val = i
    · have h5 : ¬ (r.val + 1 = j) := by omega
      simp [h1, h4, h5] <;> omega
    · simp [h1, h4] <;> omega

lemma pathOmega_right_eVec_zero {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → ZMod 2)
    (k : ℕ) (hk : k < m) :
    pathOmega m u (eVec m ⟨0, by omega⟩) ⟨k, hk⟩ =
      if k = 0 then u ⟨1, by omega⟩ else 0 := by
  rw [pathOmega_apply_nat m u _ k hk]
  simp only [eVec, Pi.single_apply, Fin.ext_iff]
  have hnz : ¬ (k + 1 = 0) := by omega
  by_cases hk0 : k = 0
  · subst hk0; simp [hnz]
  · simp [hk0, hnz]

lemma pathOmega_left_eVec_zero {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → ZMod 2) :
    pathOmega m (eVec m ⟨0, by omega⟩) v = v ⟨1, by omega⟩ • zVec m ⟨0, by omega⟩ := by
  ext k
  have hsym : pathOmega m (eVec m ⟨0, by omega⟩) v = pathOmega m v (eVec m ⟨0, by omega⟩) :=
    add_comm _ _
  rw [hsym]
  have h := pathOmega_right_eVec_zero hm v k.val k.isLt
  simp only [Pi.smul_apply, zVec, Pi.single_apply, Fin.ext_iff, smul_eq_mul] at h ⊢
  rw [h]
  by_cases hk0 : k.val = 0 <;> simp [hk0]

lemma pathOmega_right_eVec_at_same (m : ℕ) (u : Fin (m + 1) → ZMod 2)
    (i : ℕ) (hi : i < m) :
    pathOmega m u (eVec m ⟨i, by omega⟩) ⟨i, hi⟩ = u ⟨i + 1, by omega⟩ := by
  rw [pathOmega_apply_nat m u _ i hi]
  simp only [eVec, Pi.single_apply, Fin.ext_iff]
  have hne : ¬ (i + 1 = i) := by omega
  simp [hne]

lemma pathOmega_right_eVec_at_pred (m : ℕ) (u : Fin (m + 1) → ZMod 2)
    (i : ℕ) (hi1 : 1 ≤ i) (hi : i < m + 1) :
    pathOmega m u (eVec m ⟨i, hi⟩) ⟨i - 1, by omega⟩ = u ⟨i - 1, by omega⟩ := by
  rw [pathOmega_apply_nat m u _ (i - 1) (by omega)]
  simp only [eVec, Pi.single_apply, Fin.ext_iff]
  have hne : ¬ (i - 1 = i) := by omega
  have heq : i - 1 + 1 = i := by omega
  simp [hne, heq]

lemma pathQ_eVec_zero {m : ℕ} (hm : 1 ≤ m) :
    pathQ m (eVec m ⟨0, by omega⟩) = 0 := by
  ext k
  rw [pathQ_apply]
  simp only [eVec, Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
  have h1 : ¬ (k.succ.val = 0) := by simp
  by_cases h : k.val + 2 < m + 1
  · have h2 : ¬ (k.val + 2 = 0) := by omega
    simp [h, h1, h2]
  · simp [h, h1]

lemma pathQ_eVec_one {m : ℕ} (hm : 1 ≤ m) :
    pathQ m (eVec m ⟨1, by omega⟩) = 0 := by
  ext k
  rw [pathQ_apply]
  simp only [eVec, Pi.single_apply, Pi.zero_apply, Fin.ext_iff]
  have hprod : (if k.castSucc.val = 1 then (1 : ZMod 2) else 0) *
      (if k.succ.val = 1 then (1 : ZMod 2) else 0) = 0 := by
    have hc : k.castSucc.val = k.val := rfl
    have hs : k.succ.val = k.val + 1 := rfl
    rw [hc, hs]
    by_cases hk1 : k.val = 1
    · have h2 : k.val + 1 ≠ 1 := by omega
      simp [hk1, h2]
    · simp [hk1]
  rw [hprod, zero_add]
  by_cases h : k.val + 2 < m + 1
  · have h2 : ¬ (k.val + 2 = 1) := by omega
    simp [h, h2]
  · simp [h]

lemma pathQ_eVec_ge2 {m : ℕ} {j : ℕ} (hj2 : 2 ≤ j) (hj : j < m + 1) :
    pathQ m (eVec m ⟨j, hj⟩) = zVec m ⟨j - 2, by omega⟩ := by
  ext k
  rw [pathQ_apply]
  simp only [eVec, zVec, Pi.single_apply, Fin.ext_iff]
  have hprod : (if k.castSucc.val = j then (1 : ZMod 2) else 0) *
      (if k.succ.val = j then (1 : ZMod 2) else 0) = 0 := by
    have hc : k.castSucc.val = k.val := rfl
    have hs : k.succ.val = k.val + 1 := rfl
    rw [hc, hs]
    by_cases hkj : k.val = j
    · have h2 : k.val + 1 ≠ j := by omega
      simp [hkj, h2]
    · simp [hkj]
  rw [hprod, zero_add]
  by_cases hk : k.val = j - 2
  · rw [hk]
    have hle : j - 2 + 2 ≤ m := by omega
    have heq : j - 2 + 2 = j := by omega
    simp [hle, heq] <;> omega
  · by_cases hle : k.val + 2 ≤ m
    · have hne : k.val + 2 ≠ j := by omega
      simp [hle, hne, hk]
    · simp [hle, hk]

end PathGroupDef

section NonVacuity

/-- Cardinality of `PathGroup m` is `2^(2m+1)`. -/
theorem card_pathGroup (m : ℕ) : Fintype.card (PathGroup m) = 2 ^ (2 * m + 1) := by
  calc
    Fintype.card (PathGroup m)
        = Fintype.card ((Fin (m + 1) → ZMod 2) × (Fin m → ZMod 2)) :=
            Fintype.card_congr (BilinGroup.equivProd (pathBeta m))
    _ = 2 ^ (m + 1) * 2 ^ m := by
            simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    _ = 2 ^ (2 * m + 1) := by
            rw [← pow_add]
            congr 1
            omega

/-- Every element of `PathGroup m` satisfies `x^4 = 1`. -/
theorem pathGroup_pow_four (m : ℕ) (x : PathGroup m) : x ^ 4 = 1 :=
  BilinGroup.pow_four_eq_one (pathBeta m) x

/-- For `m ≥ 3`, `PathGroup m` has exact exponent 4 (there exists `x` with `x^2 ≠ 1`). -/
theorem pathGroup_exists_sq_ne_one {m : ℕ} (hm : 3 ≤ m) :
    ∃ x : PathGroup m, x ^ 2 ≠ 1 := by
  refine ⟨⟨eVec m ⟨2, by omega⟩, 0⟩, ?_⟩
  rw [BilinGroup.pow_two_eq]
  intro h
  have hsnd := congrArg BilinGroup.snd h
  change pathQ m (eVec m ⟨2, by omega⟩) = 0 at hsnd
  rw [pathQ_eVec_ge2 (by omega) (by omega)] at hsnd
  have h0 := congrFun hsnd ⟨0, by omega⟩
  simp [zVec, Pi.single_apply] at h0

/-- Step 1 of Theorem 1: the center of `PathGroup m` (`m ≥ 1`) is precisely `{0} × W`. -/
theorem pathGroup_center_eq {m : ℕ} (hm : 1 ≤ m) (x : PathGroup m) :
    x ∈ Subgroup.center (PathGroup m) ↔ x.fst = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have hom : ∀ v : Fin (m + 1) → ZMod 2, pathOmega m x.fst v = 0 := by
      intro v
      have hcomm := hx ⟨v, 0⟩
      have hsnd := congrArg BilinGroup.snd hcomm
      simp only [BilinGroup.mul_snd, zero_add, add_zero] at hsnd
      have heq : pathBeta m x.fst v = pathBeta m v x.fst := by
        have h1 : x.snd + pathBeta m v x.fst = x.snd + pathBeta m x.fst v := hsnd
        exact (add_left_cancel h1).symm
      exact (pi_zmod2_eq_iff_add_eq_zero _ _).mp heq
    ext i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have h0 := congrFun (hom (eVec m ⟨1, by omega⟩)) ⟨0, by omega⟩
      rw [pathOmega_right_eVec_at_pred m x.fst 1 (by omega) (by omega)] at h0
      exact h0
    · have hk : i.val - 1 < m := by omega
      have h1 := congrFun (hom (eVec m ⟨i.val - 1, by omega⟩)) ⟨i.val - 1, hk⟩
      rw [pathOmega_right_eVec_at_same m x.fst (i.val - 1) hk] at h1
      have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 1)) = i := by ext; simp; omega
      rw [hi_eq] at h1
      exact h1
  · intro hx0 y
    ext
    · simp [BilinGroup.mul_fst, hx0]
    · simp [BilinGroup.mul_snd, hx0, add_comm]

end NonVacuity

section Theorem1Rigidity

/-- Step 2 of Theorem 1: exact zero-square locus `I_0 = {0, e_0, e_1}` for `m ≥ 3`. -/
lemma pathQ_eq_zero_iff {m : ℕ} (hm : 3 ≤ m) (u : Fin (m + 1) → ZMod 2) :
    pathQ m u = 0 ↔
      u = 0 ∨ u = eVec m ⟨0, by omega⟩ ∨ u = eVec m ⟨1, by omega⟩ := by
  constructor
  · intro hq
    set c : ZMod 2 := u ⟨0, by omega⟩ * u ⟨1, by omega⟩
    have hrec : ∀ r : ℕ, 2 ≤ r → ∀ (hr : r < m + 1), u ⟨r, hr⟩ = c := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr2 hr
        have hqk := congrFun hq ⟨r - 2, by omega⟩
        rw [pathQ_apply_lt m u (r - 2) (by omega)] at hqk
        have hi2 : (⟨r - 2 + 2, by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by ext; simp; omega
        have hi1 : (⟨r - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨r - 1, by omega⟩ := by
          ext; simp; omega
        rw [hi2, hi1] at hqk
        have hur : u ⟨r, hr⟩ = u ⟨r - 2, by omega⟩ * u ⟨r - 1, by omega⟩ :=
          ((zmod2_add_eq_zero_iff _ _).mp hqk).symm
        rw [hur]
        by_cases hr2eq : r = 2
        · subst hr2eq; rfl
        · by_cases hr3eq : r = 3
          · subst hr3eq
            have hu2 : u ⟨2, by omega⟩ = c := ih 2 (by omega) (by omega) (by omega)
            rw [hu2]
            change u ⟨1, by omega⟩ * (u ⟨0, by omega⟩ * u ⟨1, by omega⟩) =
              u ⟨0, by omega⟩ * u ⟨1, by omega⟩
            calc
              u ⟨1, by omega⟩ * (u ⟨0, by omega⟩ * u ⟨1, by omega⟩)
                  = u ⟨0, by omega⟩ * (u ⟨1, by omega⟩ * u ⟨1, by omega⟩) := by ring
              _ = u ⟨0, by omega⟩ * u ⟨1, by omega⟩ := by rw [zmod2_mul_self]
          · have hua : u ⟨r - 2, by omega⟩ = c := ih (r - 2) (by omega) (by omega) (by omega)
            have hub : u ⟨r - 1, by omega⟩ = c := ih (r - 1) (by omega) (by omega) (by omega)
            rw [hua, hub, zmod2_mul_self]
    have hlast := congrFun hq ⟨m - 1, by omega⟩
    rw [pathQ_apply_last (by omega) u] at hlast
    have hm1 : u ⟨m - 1, by omega⟩ = c := hrec (m - 1) (by omega) (by omega)
    have hm0 : u ⟨m, by omega⟩ = c := hrec m (by omega) (by omega)
    rw [hm1, hm0, zmod2_mul_self] at hlast
    have hc0 : c = 0 := hlast
    have hge2 : ∀ i : Fin (m + 1), 2 ≤ i.val → u i = 0 := by
      intro i hi
      simpa [hc0] using hrec i.val hi i.isLt
    have hu01 : u ⟨0, by omega⟩ * u ⟨1, by omega⟩ = 0 := hc0
    generalize h0 : u ⟨0, by omega⟩ = a0 at hu01
    generalize h1 : u ⟨1, by omega⟩ = a1 at hu01
    rcases zmod2_cases a0 with ha0 | ha0 <;> rcases zmod2_cases a1 with ha1 | ha1
    · rw [ha0] at h0; rw [ha1] at h1
      left
      ext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact h0
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; exact h1
        · exact hge2 i (by omega)
    · rw [ha0] at h0; rw [ha1] at h1
      right; right
      ext i
      simp only [eVec, Pi.single_apply, Fin.ext_iff]
      by_cases hi1 : i.val = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; simpa using h1
      · by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa [hi1] using h0
        · simp [hi1, hge2 i (by omega)]
    · rw [ha0] at h0; rw [ha1] at h1
      right; left
      ext i
      simp only [eVec, Pi.single_apply, Fin.ext_iff]
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa using h0
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; simpa [hi0] using h1
        · simp [hi0, hge2 i (by omega)]
    · exfalso
      rw [ha0, ha1] at hu01
      exact absurd hu01 (by decide)
  · rintro (rfl | rfl | rfl)
    · ext k; simp [pathQ_apply]
    · exact pathQ_eVec_zero (by omega)
    · exact pathQ_eVec_one (by omega)

/-- Steps 3--5 of Theorem 1: any pair `(A, B)` of additive maps with `A` bijective, `B` injective,
    preserving `pathQ` and `pathOmega`, must be the identity pair `(id, id)`. -/
lemma pathGroup_induced_eq_id {m : ℕ} (hm : 3 ≤ m)
    (A : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2))
    (B : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (hA0 : A 0 = 0) (hAadd : ∀ u v, A (u + v) = A u + A v)
    (hAinj : Function.Injective A) (hAsurj : Function.Surjective A)
    (hB0 : B 0 = 0) (hBadd : ∀ w₁ w₂, B (w₁ + w₂) = B w₁ + B w₂)
    (hBinj : Function.Injective B)
    (hQ : ∀ u, pathQ m (A u) = B (pathQ m u))
    (hOm : ∀ u v, pathOmega m (A u) (A v) = B (pathOmega m u v)) :
    (∀ u, A u = u) ∧ (∀ w, B w = w) := by
  have he_ne0 : ∀ i : Fin (m + 1), eVec m i ≠ 0 := by
    intro i h
    have hi := congrFun h i
    simp [eVec] at hi
  have hz_ne0 : ∀ k : Fin m, zVec m k ≠ 0 := by
    intro k h
    have hk := congrFun h k
    simp [zVec] at hk
  -- Step 3: fix e_0, e_1, z_0 (6-line non-zero-value contradiction)
  have hAe0 : A (eVec m ⟨0, by omega⟩) = eVec m ⟨0, by omega⟩ := by
    have hq0 : pathQ m (A (eVec m ⟨0, by omega⟩)) = 0 := by
      rw [hQ, pathQ_eVec_zero (by omega), hB0]
    have hne : A (eVec m ⟨0, by omega⟩) ≠ 0 := by
      intro h
      exact he_ne0 ⟨0, by omega⟩ (hAinj (h.trans hA0.symm))
    rcases (pathQ_eq_zero_iff hm _).mp hq0 with h0 | h0 | h01
    · exact absurd h0 hne
    · exact h0
    · exfalso
      rcases hAsurj (eVec m ⟨0, by omega⟩) with ⟨u, hu⟩
      rcases hAsurj (eVec m ⟨2, by omega⟩) with ⟨v, hv⟩
      have hBu : B (pathOmega m (eVec m ⟨0, by omega⟩) u) = zVec m ⟨0, by omega⟩ := by
        rw [← hOm, h01, hu, pathOmega_eVec_adj_symm m 0 (by omega)]
      have hBv : B (pathOmega m (eVec m ⟨0, by omega⟩) v) = zVec m ⟨1, by omega⟩ := by
        rw [← hOm, h01, hv, pathOmega_eVec_adj m 1 (by omega)]
      have hvals : ∀ x, pathOmega m (eVec m ⟨0, by omega⟩) x = 0 ∨
          pathOmega m (eVec m ⟨0, by omega⟩) x = zVec m ⟨0, by omega⟩ := by
        intro x
        rw [pathOmega_left_eVec_zero (by omega) x]
        generalize x ⟨1, by omega⟩ = b
        rcases zmod2_cases b with hb | hb
        · left; rw [hb]; simp
        · right; rw [hb]; simp
      have hpu : pathOmega m (eVec m ⟨0, by omega⟩) u = zVec m ⟨0, by omega⟩ := by
        rcases hvals u with h | h
        · exfalso; rw [h, hB0] at hBu; exact hz_ne0 ⟨0, by omega⟩ hBu.symm
        · exact h
      have hpv : pathOmega m (eVec m ⟨0, by omega⟩) v = zVec m ⟨0, by omega⟩ := by
        rcases hvals v with h | h
        · exfalso; rw [h, hB0] at hBv; exact hz_ne0 ⟨1, by omega⟩ hBv.symm
        · exact h
      rw [hpu] at hBu
      rw [hpv] at hBv
      have h01z : zVec m ⟨0, by omega⟩ = zVec m ⟨1, by omega⟩ := hBu.symm.trans hBv
      have hcontra := congrFun h01z ⟨0, by omega⟩
      simp [zVec, Pi.single_apply] at hcontra
  have hAe1 : A (eVec m ⟨1, by omega⟩) = eVec m ⟨1, by omega⟩ := by
    have hq1 : pathQ m (A (eVec m ⟨1, by omega⟩)) = 0 := by
      rw [hQ, pathQ_eVec_one (by omega), hB0]
    have hne : A (eVec m ⟨1, by omega⟩) ≠ 0 := by
      intro h
      exact he_ne0 ⟨1, by omega⟩ (hAinj (h.trans hA0.symm))
    rcases (pathQ_eq_zero_iff hm _).mp hq1 with h0 | h10 | h11
    · exact absurd h0 hne
    · exfalso
      have heq : eVec m ⟨1, by omega⟩ = eVec m ⟨0, by omega⟩ := hAinj (h10.trans hAe0.symm)
      have hcontra := congrFun heq ⟨0, by omega⟩
      simp [eVec, Pi.single_apply] at hcontra
    · exact h11
  have hBz0 : B (zVec m ⟨0, by omega⟩) = zVec m ⟨0, by omega⟩ := by
    rw [← pathOmega_eVec_adj m 0 (by omega), ← hOm, hAe0, hAe1, pathOmega_eVec_adj m 0 (by omega)]
  -- Step 4: fix e_2, e_3, z_1, z_2
  set u := A (eVec m ⟨2, by omega⟩) with hu_def
  have hu1 : u ⟨1, by omega⟩ = 0 := by
    have hom0 : pathOmega m u (eVec m ⟨0, by omega⟩) = 0 := by
      rw [hu_def, ← hAe0, hOm, pathOmega_eVec_far m (by omega) (by omega) (Or.inr (by omega)), hB0]
    have h0 := congrFun hom0 ⟨0, by omega⟩
    rw [pathOmega_right_eVec_zero (by omega) u 0 (by omega)] at h0
    simpa using h0
  have hqu : pathQ m u = zVec m ⟨0, by omega⟩ := by
    rw [hu_def, hQ, pathQ_eVec_ge2 (by omega) (by omega), hBz0]
  have hu2 : u ⟨2, by omega⟩ = 1 := by
    have h0 := congrFun hqu ⟨0, by omega⟩
    rw [pathQ_apply_lt m u 0 (by omega)] at h0
    simpa [hu1, zVec, Pi.single_apply] using h0
  have hu_ge3 : ∀ r : ℕ, 3 ≤ r → ∀ (hr : r < m + 1), u ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr3 hr
      have hqk := congrFun hqu ⟨r - 2, by omega⟩
      rw [pathQ_apply_lt m u (r - 2) (by omega)] at hqk
      have hi2 : (⟨r - 2 + 2, by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by ext; simp; omega
      have hi1 : (⟨r - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨r - 1, by omega⟩ := by
        ext; simp; omega
      have hne0 : ¬ (r - 2 = 0) := by omega
      rw [hi2, hi1] at hqk
      simp only [zVec, Pi.single_apply, Fin.ext_iff, hne0, ite_false] at hqk
      by_cases hr3eq : r = 3
      · subst hr3eq
        simpa [hu1] using hqk
      · have hprev : u ⟨r - 1, by omega⟩ = 0 := ih (r - 1) (by omega) (by omega) (by omega)
        simpa [hprev] using hqk
  have hBz1_at0 : B (zVec m ⟨1, by omega⟩) ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
    have h1 : B (zVec m ⟨1, by omega⟩) = pathOmega m (eVec m ⟨1, by omega⟩) u := by
      rw [← pathOmega_eVec_adj m 1 (by omega), ← hOm, hAe1, hu_def]
    rw [h1]
    have hsym : pathOmega m (eVec m ⟨1, by omega⟩) u = pathOmega m u (eVec m ⟨1, by omega⟩) :=
      add_comm _ _
    rw [hsym]
    exact pathOmega_right_eVec_at_pred m u 1 (by omega) (by omega)
  set w := A (eVec m ⟨3, by omega⟩) with hw_def
  have hw1 : w ⟨1, by omega⟩ = 0 := by
    have hom0 : pathOmega m w (eVec m ⟨0, by omega⟩) = 0 := by
      rw [hw_def, ← hAe0, hOm, pathOmega_eVec_far m (by omega) (by omega) (Or.inr (by omega)), hB0]
    have h0 := congrFun hom0 ⟨0, by omega⟩
    rw [pathOmega_right_eVec_zero (by omega) w 0 (by omega)] at h0
    simpa using h0
  have hw0 : w ⟨0, by omega⟩ = 0 := by
    have hom1 : pathOmega m w (eVec m ⟨1, by omega⟩) = 0 := by
      rw [hw_def, ← hAe1, hOm, pathOmega_eVec_far m (by omega) (by omega) (Or.inr (by omega)), hB0]
    have h0 := congrFun hom1 ⟨0, by omega⟩
    rw [pathOmega_right_eVec_at_pred m w 1 (by omega) (by omega)] at h0
    exact h0
  have hw2 : w ⟨2, by omega⟩ = 0 := by
    have hom1 : pathOmega m w (eVec m ⟨1, by omega⟩) = 0 := by
      rw [hw_def, ← hAe1, hOm, pathOmega_eVec_far m (by omega) (by omega) (Or.inr (by omega)), hB0]
    have h1 := congrFun hom1 ⟨1, by omega⟩
    rw [pathOmega_right_eVec_at_same m w 1 (by omega)] at h1
    exact h1
  have hqw : pathQ m w = B (zVec m ⟨1, by omega⟩) := by
    rw [hw_def, hQ, pathQ_eVec_ge2 (by omega) (by omega)]
  have hu0 : u ⟨0, by omega⟩ = 0 := by
    have h0 := congrFun hqw ⟨0, by omega⟩
    rw [pathQ_apply_lt m w 0 (by omega), hBz1_at0] at h0
    simpa [hw0, hw1, hw2] using h0.symm
  have hAe2 : A (eVec m ⟨2, by omega⟩) = eVec m ⟨2, by omega⟩ := by
    rw [← hu_def]
    ext i
    simp only [eVec, Pi.single_apply, Fin.ext_iff]
    by_cases hi2 : i.val = 2
    · have : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [this]; simpa using hu2
    · by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa [hi2] using hu0
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; simpa [hi2] using hu1
        · simp [hi2, hu_ge3 i.val (by omega) i.isLt]
  have hBz1 : B (zVec m ⟨1, by omega⟩) = zVec m ⟨1, by omega⟩ := by
    rw [← pathOmega_eVec_adj m 1 (by omega), ← hOm, hAe1, hAe2, pathOmega_eVec_adj m 1 (by omega)]
  rw [hBz1] at hqw
  have hw3 : w ⟨3, by omega⟩ = 1 := by
    have h1 := congrFun hqw ⟨1, by omega⟩
    rw [pathQ_apply_lt m w 1 (by omega)] at h1
    simpa [hw1, hw2, zVec, Pi.single_apply] using h1
  have hw_ge4 : ∀ r : ℕ, 4 ≤ r → ∀ (hr : r < m + 1), w ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr4 hr
      have hqk := congrFun hqw ⟨r - 2, by omega⟩
      rw [pathQ_apply_lt m w (r - 2) (by omega)] at hqk
      have hi2 : (⟨r - 2 + 2, by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by ext; simp; omega
      have hi1 : (⟨r - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨r - 1, by omega⟩ := by
        ext; simp; omega
      have hne1 : ¬ (r - 2 = 1) := by omega
      rw [hi2, hi1] at hqk
      simp only [zVec, Pi.single_apply, Fin.ext_iff, hne1, ite_false] at hqk
      by_cases hr4eq : r = 4
      · subst hr4eq
        simpa [hw2] using hqk
      · have hprev : w ⟨r - 1, by omega⟩ = 0 := ih (r - 1) (by omega) (by omega) (by omega)
        simpa [hprev] using hqk
  have hAe3 : A (eVec m ⟨3, by omega⟩) = eVec m ⟨3, by omega⟩ := by
    rw [← hw_def]
    ext i
    simp only [eVec, Pi.single_apply, Fin.ext_iff]
    by_cases hi3 : i.val = 3
    · have : i = ⟨3, by omega⟩ := Fin.ext hi3; rw [this]; simpa using hw3
    · by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; simpa [hi3] using hw0
      · by_cases hi1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; simpa [hi3] using hw1
        · by_cases hi2 : i.val = 2
          · have : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [this]; simpa [hi3] using hw2
          · simp [hi3, hw_ge4 i.val (by omega) i.isLt]
  -- Step 5: inductive locking for all j < m + 1
  have hAe_all : ∀ j : ℕ, ∀ (hj : j < m + 1), A (eVec m ⟨j, hj⟩) = eVec m ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; exact hAe0
      · by_cases hj1 : j = 1
        · subst hj1; exact hAe1
        · by_cases hj2 : j = 2
          · subst hj2; exact hAe2
          · by_cases hj3 : j = 3
            · subst hj3; exact hAe3
            · have hj4 : 4 ≤ j := by omega
              set v := A (eVec m ⟨j, hj⟩) with hv_def
              have hv_lt : ∀ t : ℕ, ∀ ht : t < j, v ⟨t, by omega⟩ = 0 := by
                intro t ht
                by_cases ht0 : t = 0
                · subst ht0
                  have hom1 : pathOmega m v (eVec m ⟨1, by omega⟩) = 0 := by
                    rw [hv_def, ← hAe1, hOm,
                        pathOmega_eVec_far m hj (by omega) (Or.inr (by omega)), hB0]
                  have h0 := congrFun hom1 ⟨0, by omega⟩
                  rw [pathOmega_right_eVec_at_pred m v 1 (by omega) (by omega)] at h0
                  exact h0
                · have hAprev : A (eVec m ⟨t - 1, by omega⟩) = eVec m ⟨t - 1, by omega⟩ :=
                    ih (t - 1) (by omega) (by omega)
                  have hom_t : pathOmega m v (eVec m ⟨t - 1, by omega⟩) = 0 := by
                    rw [hv_def, ← hAprev, hOm,
                        pathOmega_eVec_far m hj (by omega) (Or.inr (by omega)), hB0]
                  have hk := congrFun hom_t ⟨t - 1, by omega⟩
                  rw [pathOmega_right_eVec_at_same m v (t - 1) (by omega)] at hk
                  have ht_eq : (⟨t - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨t, by omega⟩ := by
                    ext; simp; omega
                  rw [ht_eq] at hk
                  exact hk
              have hBz_j2 : B (zVec m ⟨j - 2, by omega⟩) = zVec m ⟨j - 2, by omega⟩ := by
                have hA1 : A (eVec m ⟨j - 2, by omega⟩) = eVec m ⟨j - 2, by omega⟩ :=
                  ih (j - 2) (by omega) (by omega)
                have hA2 : A (eVec m ⟨j - 1, by omega⟩) = eVec m ⟨j - 1, by omega⟩ :=
                  ih (j - 1) (by omega) (by omega)
                have hstep : (⟨j - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨j - 1, by omega⟩ := by
                  ext; simp; omega
                rw [← pathOmega_eVec_adj m (j - 2) (by omega), hstep, ← hOm, hA1, hA2,
                    ← hstep, pathOmega_eVec_adj m (j - 2) (by omega)]
              have hqv : pathQ m v = zVec m ⟨j - 2, by omega⟩ := by
                rw [hv_def, hQ, pathQ_eVec_ge2 (by omega) hj, hBz_j2]
              have hvj : v ⟨j, hj⟩ = 1 := by
                have hk := congrFun hqv ⟨j - 2, by omega⟩
                rw [pathQ_apply_lt m v (j - 2) (by omega)] at hk
                have hi1 : (⟨j - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨j - 1, by omega⟩ := by
                  ext; simp; omega
                have hi2 : (⟨j - 2 + 2, by omega⟩ : Fin (m + 1)) = ⟨j, hj⟩ := by
                  ext; simp; omega
                rw [hi1, hi2] at hk
                have h0a := hv_lt (j - 2) (by omega)
                have h0b := hv_lt (j - 1) (by omega)
                simpa [h0a, h0b, zVec, Pi.single_apply] using hk
              have hv_gt : ∀ r : ℕ, j + 1 ≤ r → ∀ (hr : r < m + 1), v ⟨r, hr⟩ = 0 := by
                intro r
                induction r using Nat.strong_induction_on with
                | ind r ihr =>
                  intro hrj hr
                  have hqk := congrFun hqv ⟨r - 2, by omega⟩
                  rw [pathQ_apply_lt m v (r - 2) (by omega)] at hqk
                  have hi1 : (⟨r - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨r - 1, by omega⟩ := by
                    ext; simp; omega
                  have hi2 : (⟨r - 2 + 2, by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by
                    ext; simp; omega
                  have hne : ¬ (r - 2 = j - 2) := by omega
                  rw [hi1, hi2] at hqk
                  simp only [zVec, Pi.single_apply, Fin.ext_iff, hne, ite_false] at hqk
                  by_cases hr1 : r = j + 1
                  · subst hr1
                    have hjm1 : v ⟨j - 1, by omega⟩ = 0 := hv_lt (j - 1) (by omega)
                    simpa [hjm1] using hqk
                  · have hprev : v ⟨r - 1, by omega⟩ = 0 :=
                      ihr (r - 1) (by omega) (by omega) (by omega)
                    simpa [hprev] using hqk
              ext i
              simp only [eVec, Pi.single_apply, Fin.ext_iff]
              by_cases hij : i.val = j
              · have : i = ⟨j, hj⟩ := Fin.ext hij; rw [this]; simpa using hvj
              · by_cases hlt : i.val < j
                · simp [hij, hv_lt i.val hlt]
                · simp [hij, hv_gt i.val (by omega) i.isLt]
  have hBz_all : ∀ k : Fin m, B (zVec m k) = zVec m k := by
    intro k
    have hA1 := hAe_all k.val (by omega)
    have hA2 := hAe_all (k.val + 1) (by omega)
    rw [← pathOmega_eVec_adj m k.val k.isLt, ← hOm, hA1, hA2, pathOmega_eVec_adj m k.val k.isLt]
  constructor
  · intro x
    conv_lhs => rw [pi_zmod2_eq_sum_single x]
    rw [add_map_zmod2_sum A hA0 hAadd]
    have hterm : ∀ i : Fin (m + 1),
        A (x i • eVec m i) = x i • eVec m i := by
      intro i
      rw [add_map_zmod2_smul A hA0, hAe_all i.val i.isLt]
    simp_rw [hterm]
    exact (pi_zmod2_eq_sum_single x).symm
  · intro y
    conv_lhs => rw [pi_zmod2_eq_sum_single y]
    rw [add_map_zmod2_sum B hB0 hBadd]
    have hterm : ∀ k : Fin m, B (y k • zVec m k) = y k • zVec m k := by
      intro k
      rw [add_map_zmod2_smul B hB0, hBz_all k]
    simp_rw [hterm]
    exact (pi_zmod2_eq_sum_single y).symm

/-- Theorem 1: for every `m ≥ 3` (i.e., `n = m + 1 ≥ 4`), every automorphism of `PathGroup m`
    is central: `Aut(P_n) = Aut_c(P_n)`. -/
theorem pathGroup_allAutCentral (m : ℕ) (hm : 3 ≤ m) :
    BilinGroup.AllAutCentral (pathBeta m) := by
  intro α
  -- α and α.symm preserve the center `{0} × W`
  have hα_cent : ∀ w : Fin m → ZMod 2, (α ⟨0, w⟩).fst = 0 := by
    intro w
    have hmem : (⟨0, w⟩ : PathGroup m) ∈ Subgroup.center (PathGroup m) :=
      (pathGroup_center_eq (by omega) _).mpr rfl
    have hmem' : α ⟨0, w⟩ ∈ Subgroup.center (PathGroup m) := by
      rw [Subgroup.mem_center_iff] at hmem ⊢
      intro g
      have h := congrArg α (hmem (α.symm g))
      simpa using h
    exact (pathGroup_center_eq (by omega) _).mp hmem'
  have hαsymm_cent : ∀ w : Fin m → ZMod 2, (α.symm ⟨0, w⟩).fst = 0 := by
    intro w
    have hmem : (⟨0, w⟩ : PathGroup m) ∈ Subgroup.center (PathGroup m) :=
      (pathGroup_center_eq (by omega) _).mpr rfl
    have hmem' : α.symm ⟨0, w⟩ ∈ Subgroup.center (PathGroup m) := by
      rw [Subgroup.mem_center_iff] at hmem ⊢
      intro g
      have h := congrArg α.symm (hmem (α g))
      simpa using h
    exact (pathGroup_center_eq (by omega) _).mp hmem'
  let A : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) := fun u => (α ⟨u, 0⟩).fst
  let A' : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) := fun u => (α.symm ⟨u, 0⟩).fst
  let B : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun w => (α ⟨0, w⟩).snd
  have hα_decomp : ∀ x : PathGroup m,
      α x = ⟨A x.fst, (α ⟨x.fst, 0⟩).snd + B x.snd⟩ := by
    intro x
    have hx : x = (⟨x.fst, 0⟩ : PathGroup m) * ⟨0, x.snd⟩ := by
      ext <;> simp [BilinGroup.mul_fst, BilinGroup.mul_snd]
    rw [hx, map_mul]
    ext
    · simp [BilinGroup.mul_fst, A, hα_cent]
    · simp [BilinGroup.mul_snd, B, hα_cent]
  have hα_fst : ∀ x : PathGroup m, (α x).fst = A x.fst := by
    intro x
    rw [hα_decomp x]
  have hαsymm_fst : ∀ x : PathGroup m, (α.symm x).fst = A' x.fst := by
    intro x
    have hx : x = (⟨x.fst, 0⟩ : PathGroup m) * ⟨0, x.snd⟩ := by
      ext <;> simp [BilinGroup.mul_fst, BilinGroup.mul_snd]
    rw [hx, map_mul]
    simp [BilinGroup.mul_fst, A', hαsymm_cent]
  have hAA' : ∀ u, A (A' u) = u := by
    intro u
    calc
      A (A' u) = (α (α.symm ⟨u, 0⟩)).fst := (hα_fst (α.symm ⟨u, 0⟩)).symm
      _ = u := by simp
  have hA'A : ∀ u, A' (A u) = u := by
    intro u
    calc
      A' (A u) = (α.symm (α ⟨u, 0⟩)).fst := (hαsymm_fst (α ⟨u, 0⟩)).symm
      _ = u := by simp
  have hA0 : A 0 = 0 := by
    change (α 1).fst = 0
    simp
  have hAadd : ∀ u v, A (u + v) = A u + A v := by
    intro u v
    have hmul : (⟨u, 0⟩ : PathGroup m) * ⟨v, 0⟩ = ⟨u + v, pathBeta m u v⟩ := by
      ext <;> simp [BilinGroup.mul_fst, BilinGroup.mul_snd]
    calc
      A (u + v) = (α ⟨u + v, pathBeta m u v⟩).fst := (hα_fst ⟨u + v, pathBeta m u v⟩).symm
      _ = (α ((⟨u, 0⟩ : PathGroup m) * ⟨v, 0⟩)).fst := by rw [hmul]
      _ = A u + A v := by rw [map_mul]; rfl
  have hAinj : Function.Injective A := Function.LeftInverse.injective hA'A
  have hAsurj : Function.Surjective A := Function.RightInverse.surjective hAA'
  have hB0 : B 0 = 0 := by
    change (α 1).snd = 0
    simp
  have hBadd : ∀ w₁ w₂, B (w₁ + w₂) = B w₁ + B w₂ := by
    intro w₁ w₂
    have hmul : (⟨0, w₁⟩ : PathGroup m) * ⟨0, w₂⟩ = ⟨0, w₁ + w₂⟩ := by
      ext <;> simp [BilinGroup.mul_fst, BilinGroup.mul_snd]
    calc
      B (w₁ + w₂) = (α ((⟨0, w₁⟩ : PathGroup m) * ⟨0, w₂⟩)).snd := by rw [hmul]
      _ = (α ⟨0, w₁⟩ * α ⟨0, w₂⟩).snd := by rw [map_mul]
      _ = B w₁ + B w₂ := by simp [BilinGroup.mul_snd, B, hα_cent]
  have hBinj : Function.Injective B := by
    intro w₁ w₂ h
    have heq : α ⟨0, w₁⟩ = α ⟨0, w₂⟩ := by
      apply BilinGroup.ext
      · rw [hα_cent, hα_cent]
      · exact h
    exact congrArg BilinGroup.snd (α.injective heq)
  have hQ : ∀ u, pathQ m (A u) = B (pathQ m u) := by
    intro u
    have hsq := congrArg α (BilinGroup.pow_two_eq (pathBeta m) ⟨u, 0⟩)
    rw [map_pow, BilinGroup.pow_two_eq] at hsq
    exact congrArg BilinGroup.snd hsq
  have hOm : ∀ u v, pathOmega m (A u) (A v) = B (pathOmega m u v) := by
    intro u v
    have hcm := congrArg α (BilinGroup.commutator_eq (pathBeta m) ⟨u, 0⟩ ⟨v, 0⟩)
    simp only [map_mul, map_inv] at hcm
    rw [BilinGroup.commutator_eq] at hcm
    exact congrArg BilinGroup.snd hcm
  rcases pathGroup_induced_eq_id hm A B hA0 hAadd hAinj hAsurj hB0 hBadd hBinj hQ hOm with
    ⟨hAid, hBid⟩
  -- Construct L ∈ Hom(V, W) from (α ⟨u, 0⟩).snd
  let Lfun : (Fin (m + 1) → ZMod 2) → (Fin m → ZMod 2) := fun u => (α ⟨u, 0⟩).snd
  have hL0 : Lfun 0 = 0 := by
    change (α 1).snd = 0
    simp
  have hLadd : ∀ u v, Lfun (u + v) = Lfun u + Lfun v := by
    intro u v
    have hmul : (⟨u, 0⟩ : PathGroup m) * ⟨v, 0⟩ = ⟨u + v, pathBeta m u v⟩ := by
      ext <;> simp [BilinGroup.mul_fst, BilinGroup.mul_snd]
    have h1 := congrArg (fun z => (α z).snd) hmul
    rw [map_mul, hα_decomp ⟨u + v, pathBeta m u v⟩] at h1
    simp only [BilinGroup.mul_snd, hAid, hBid] at h1
    change Lfun u + Lfun v + pathBeta m (A u) (A v) = Lfun (u + v) + pathBeta m u v at h1
    rw [hAid, hAid] at h1
    exact (add_right_cancel h1).symm
  let L : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := Lfun
      map_add' := hLadd
      map_smul' := fun r u => add_map_zmod2_smul Lfun hL0 r u }
  refine ⟨L, ?_⟩
  intro x
  rw [hα_decomp x, hAid, hBid]
  apply BilinGroup.ext
  · rfl
  · exact add_comm (Lfun x.fst) x.snd

end Theorem1Rigidity

end Kourovka20108c

#print axioms Kourovka20108c.pathGroup_allAutCentral
