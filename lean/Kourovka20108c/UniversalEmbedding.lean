import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Index
import Kourovka20108c.PathGroup

namespace Kourovka20108c

section PermLinearEmbeddings

/-- Embedding `S_n →* GL(F_2^n)` by permuting coordinates `(P_σ v)(i) = v(σ⁻¹ i)`. -/
def permToLinearEquiv (n : ℕ) :
    Equiv.Perm (Fin n) →* ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) where
  toFun σ :=
    { toFun := fun v i => v (σ⁻¹ i)
      invFun := fun v i => v (σ i)
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v i
    rfl
  map_mul' σ τ := by
    ext v i
    change v ((σ * τ)⁻¹ i) = v (τ⁻¹ (σ⁻¹ i))
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

lemma permToLinearEquiv_injective (n : ℕ) :
    Function.Injective (permToLinearEquiv n) := by
  intro σ τ h
  ext j
  have hv : (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) (σ⁻¹ (σ j)) =
      (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) (τ⁻¹ (σ j)) := by
    have h1 : (permToLinearEquiv n σ) (Pi.single j (1 : ZMod 2)) =
        (permToLinearEquiv n τ) (Pi.single j (1 : ZMod 2)) :=
      DFunLike.congr_fun h (Pi.single j (1 : ZMod 2))
    have h2 := congrFun h1 (σ j)
    simpa [permToLinearEquiv] using h2
  have hsymm : σ⁻¹ (σ j) = j := Equiv.symm_apply_apply σ j
  rw [hsymm] at hv
  simp only [Pi.single_eq_same] at hv
  by_cases hEq : τ⁻¹ (σ j) = j
  · have h' : σ j = τ j := by
      have h1 := congrArg τ hEq
      simpa using h1
    rw [h']
  · exfalso
    rw [Pi.single_eq_of_ne hEq] at hv
    exact (by decide : (1 : ZMod 2) ≠ 0) hv

/-- Extend a permutation of `Fin k` to `Fin (k + 4)` by acting trivially on the last 4 indices. -/
def permExtendFun {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin (k + 4)) : Fin (k + 4) :=
  if h : i.val < k then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i

def permExtend (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 4)) where
  toFun σ :=
    { toFun := permExtendFun σ
      invFun := permExtendFun σ⁻¹
      left_inv := fun i => by
        unfold permExtendFun
        by_cases h : i.val < k
        · have h' : (σ ⟨i.val, h⟩).val < k := (σ ⟨i.val, h⟩).isLt
          simp [h, h']
        · simp [h]
      right_inv := fun i => by
        unfold permExtendFun
        by_cases h : i.val < k
        · have h' : (σ⁻¹ ⟨i.val, h⟩).val < k := (σ⁻¹ ⟨i.val, h⟩).isLt
          simp [h, h']
        · simp [h] }
  map_one' := by
    ext i
    unfold permExtendFun
    by_cases h : i.val < k <;> simp [h]
  map_mul' σ τ := by
    ext i
    change (permExtendFun (σ * τ) i).val = (permExtendFun σ (permExtendFun τ i)).val
    unfold permExtendFun
    by_cases h : i.val < k
    · have h' : (τ ⟨i.val, h⟩).val < k := (τ ⟨i.val, h⟩).isLt
      simp [h, h', Equiv.Perm.mul_apply]
    · simp [h]

lemma permExtend_injective (k : ℕ) : Function.Injective (permExtend k) := by
  intro σ τ h
  ext j
  have hj := congrArg (fun p : Equiv.Perm (Fin (k + 4)) => (p ⟨j.val, by omega⟩).val) h
  change (permExtendFun σ ⟨j.val, by omega⟩).val =
    (permExtendFun τ ⟨j.val, by omega⟩).val at hj
  unfold permExtendFun at hj
  simpa [j.isLt] using hj

/-- Explicit Cayley embedding `H →* Perm (Fin |H|)`. -/
noncomputable def cayleyFin (H : Type*) [Group H] [Fintype H] :
    H →* Equiv.Perm (Fin (Fintype.card H)) :=
  let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  { toFun := fun g => e.symm.trans ((Equiv.mulLeft g).trans e)
    map_one' := by
      ext i
      simp [e]
    map_mul' := fun g h => by
      ext i
      simp [e, Equiv.Perm.mul_apply, mul_assoc] }

lemma cayleyFin_injective (H : Type*) [Group H] [Fintype H] :
    Function.Injective (cayleyFin H) := by
  intro g h hgh
  let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  have h1 := congrArg (fun p => p (e 1)) hgh
  change e (g * e.symm (e 1)) = e (h * e.symm (e 1)) at h1
  simpa [e] using e.injective h1

/-- Left inclusion `A ↦ (A, 1)` into the direct product `GL(V) × GL(W)`. -/
def inlLinearEquiv (m : ℕ) :
    ((Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2)) →*
      ((Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2)) ×
      ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) where
  toFun A := (A, 1)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

lemma inlLinearEquiv_injective (m : ℕ) : Function.Injective (inlLinearEquiv m) := by
  intro A₁ A₂ h
  exact congrArg Prod.fst h

end PermLinearEmbeddings

section MainCorollaries

/-- Universal Embedding Theorem (Corollary of Theorem A + Theorem 1):
    Every finite group `H` embeds injectively into `T(P_{m+1})` for `m = |H| + 3 ≥ 3`
    (a finite special 2-group of class 2, exponent 4, and order `2^(2m+1)`). -/
theorem universal_embedding_into_T (H : Type*) [Group H] [Fintype H] :
    ∃ (m : ℕ) (f : H →* MultipleHolomorphQuot (PathGroup m)),
      3 ≤ m ∧
      Fintype.card (PathGroup m) = 2 ^ (2 * m + 1) ∧
      Function.Injective f := by
  let m : ℕ := Fintype.card H + 3
  have hm : 3 ≤ m := Nat.le_add_left 3 (Fintype.card H)
  let hcent := pathGroup_allAutCentral m hm
  let qHom :
      ((Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2)) ×
      ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) →*
      MultipleHolomorphQuot (PathGroup m) :=
    (QuotientGroup.mk' (HolSubgroup (PathGroup m))).comp
      (BilinGroup.thetaHom (pathBeta m) hcent)
  let f : H →* MultipleHolomorphQuot (PathGroup m) :=
    qHom.comp
      ((inlLinearEquiv m).comp
        ((permToLinearEquiv (m + 1)).comp
          ((permExtend (Fintype.card H)).comp (cayleyFin H))))
  refine ⟨m, f, hm, card_pathGroup m, ?_⟩
  exact
    (BilinGroup.thetaHom_injective_mod_Hol (pathBeta m) hcent).comp
      ((inlLinearEquiv_injective m).comp
        ((permToLinearEquiv_injective (m + 1)).comp
          ((permExtend_injective (Fintype.card H)).comp
            (cayleyFin_injective H))))

/-- Kourovka Notebook Problem 20.108(c), characteristic 2 (`p = 2`) resolution:
    For every prime `q` (in particular every odd prime `q ∤ 2(2-1)`), there exists a finite
    2-group `G = PathGroup m` of class 2, exact exponent 4, and order `2^(2m+1)` such that
    `q ∣ |T(G)|`. -/
theorem kourovka_20_108c_p2 (q : ℕ) (hq : q.Prime) :
    ∃ (m : ℕ), 3 ≤ m ∧
      Fintype.card (PathGroup m) = 2 ^ (2 * m + 1) ∧
      (∀ x : PathGroup m, x ^ 4 = 1) ∧
      (∃ x : PathGroup m, x ^ 2 ≠ 1) ∧
      q ∣ Nat.card (MultipleHolomorphQuot (PathGroup m)) := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hequiv : ZMod q ≃ Multiplicative (ZMod q) :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Fintype (Multiplicative (ZMod q)) := Fintype.ofEquiv (ZMod q) hequiv
  rcases universal_embedding_into_T (Multiplicative (ZMod q)) with ⟨m, f, hm, hcard, hfinj⟩
  refine ⟨m, hm, hcard, pathGroup_pow_four m, pathGroup_exists_sq_ne_one hm, ?_⟩
  have hdvd : Nat.card (Multiplicative (ZMod q)) ∣
      Nat.card (MultipleHolomorphQuot (PathGroup m)) :=
    Subgroup.card_dvd_of_injective f hfinj
  have hqcard : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_congr hequiv]
    simp [ZMod.card]
  rwa [hqcard] at hdvd

end MainCorollaries

end Kourovka20108c

#print axioms Kourovka20108c.universal_embedding_into_T
#print axioms Kourovka20108c.kourovka_20_108c_p2
