import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel
import Kourovka20108c.Holomorph

namespace Kourovka20108c

section CharTwoHelpers

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

lemma charTwo_add_self (x : M) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = 0 := by rw [h2, zero_smul]

lemma charTwo_add_cancel_right (x y : M) : x + y + y = x := by
  rw [add_assoc, charTwo_add_self, add_zero]

end CharTwoHelpers

/-- Flip the two arguments of a bilinear map. -/
def flipBilin {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W where
  toFun x :=
    { toFun := fun y => β y x
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun c y => by simp }
  map_add' := fun x₁ x₂ => by ext y; simp
  map_smul' := fun c x => by ext y; simp

/-- Bilinear coordinate model `V × W` of a class-2 group of exponent dividing 4
    with multiplication `(a, c) · (b, d) = (a + b, c + d + β₀(a, b))`. -/
@[ext]
structure BilinGroup {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (β₀ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) where
  fst : V
  snd : W

namespace BilinGroup

section GroupStructure

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  (β₀ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)

instance : Mul (BilinGroup β₀) where
  mul x y := ⟨x.fst + y.fst, x.snd + y.snd + β₀ x.fst y.fst⟩

instance : One (BilinGroup β₀) where
  one := ⟨0, 0⟩

instance : Inv (BilinGroup β₀) where
  inv x := ⟨x.fst, x.snd + β₀ x.fst x.fst⟩

@[simp] lemma mul_fst (x y : BilinGroup β₀) : (x * y).fst = x.fst + y.fst := rfl
@[simp] lemma mul_snd (x y : BilinGroup β₀) :
    (x * y).snd = x.snd + y.snd + β₀ x.fst y.fst := rfl
@[simp] lemma one_fst : (1 : BilinGroup β₀).fst = 0 := rfl
@[simp] lemma one_snd : (1 : BilinGroup β₀).snd = 0 := rfl
@[simp] lemma inv_fst (x : BilinGroup β₀) : x⁻¹.fst = x.fst := rfl
@[simp] lemma inv_snd (x : BilinGroup β₀) : x⁻¹.snd = x.snd + β₀ x.fst x.fst := rfl

instance : Group (BilinGroup β₀) where
  mul_assoc x y z := by
    ext
    · exact add_assoc _ _ _
    · simp only [mul_fst, mul_snd, map_add, LinearMap.add_apply]
      abel
  one_mul x := by
    ext <;> simp
  mul_one x := by
    ext <;> simp
  inv_mul_cancel x := by
    ext
    · exact charTwo_add_self x.fst
    · simp only [mul_snd, inv_fst, inv_snd, one_snd]
      calc
        x.snd + β₀ x.fst x.fst + x.snd + β₀ x.fst x.fst
            = (x.snd + x.snd) + (β₀ x.fst x.fst + β₀ x.fst x.fst) := by abel
        _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]

/-- Underlying set equivalence with `V × W` (for cardinality computations). -/
def equivProd : BilinGroup β₀ ≃ V × W where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma pow_two_eq (x : BilinGroup β₀) :
    x ^ 2 = ⟨0, β₀ x.fst x.fst⟩ := by
  rw [sq]
  ext
  · exact charTwo_add_self x.fst
  · simp only [mul_snd]
    rw [charTwo_add_self, zero_add]

lemma pow_four_eq_one (x : BilinGroup β₀) : x ^ 4 = 1 := by
  have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by
    calc
      x ^ 4 = x ^ (2 + 2) := rfl
      _ = x ^ 2 * x ^ 2 := pow_add x 2 2
  rw [h4, pow_two_eq]
  ext
  · simp
  · simp [charTwo_add_self]

lemma commutator_eq (x y : BilinGroup β₀) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, β₀ x.fst y.fst + β₀ y.fst x.fst⟩ := by
  ext
  · simp only [mul_fst, inv_fst]
    calc
      x.fst + y.fst + x.fst + y.fst
          = (x.fst + x.fst) + (y.fst + y.fst) := by abel
      _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]
  · simp only [mul_fst, mul_snd, inv_fst, inv_snd, map_add, LinearMap.add_apply]
    have h1 : x.snd + x.snd = 0 := charTwo_add_self x.snd
    have h2 : y.snd + y.snd = 0 := charTwo_add_self y.snd
    have h3 : β₀ x.fst x.fst + β₀ x.fst x.fst = 0 := charTwo_add_self _
    have h4 : β₀ y.fst y.fst + β₀ y.fst y.fst = 0 := charTwo_add_self _
    have h5 : β₀ x.fst y.fst + β₀ x.fst y.fst = 0 := charTwo_add_self _
    have h6 : β₀ y.fst x.fst + β₀ y.fst x.fst = 0 := charTwo_add_self _
    calc
      x.snd + y.snd + β₀ x.fst y.fst + (x.snd + β₀ x.fst x.fst) +
          (β₀ x.fst x.fst + β₀ y.fst x.fst) + (y.snd + β₀ y.fst y.fst) +
          (β₀ x.fst y.fst + β₀ y.fst y.fst + β₀ x.fst y.fst)
          = (x.snd + x.snd) + (y.snd + y.snd) +
            (β₀ x.fst x.fst + β₀ x.fst x.fst) + (β₀ y.fst y.fst + β₀ y.fst y.fst) +
            (β₀ x.fst y.fst + β₀ x.fst y.fst) +
            (β₀ x.fst y.fst + β₀ y.fst x.fst) := by abel
      _ = β₀ x.fst y.fst + β₀ y.fst x.fst := by
            rw [h1, h2, h3, h4, h5]
            simp

end GroupStructure

section MainTheoremAStep1

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  (β₀ : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)

/-- Central automorphism `μ_L(a, c) = (a, c + L(a))` induced by `L ∈ Hom(V, W)`. -/
def centralAut (L : V →ₗ[ZMod 2] W) : BilinGroup β₀ ≃* BilinGroup β₀ where
  toFun x := ⟨x.fst, x.snd + L x.fst⟩
  invFun x := ⟨x.fst, x.snd + L x.fst⟩
  left_inv x := by ext <;> simp [charTwo_add_cancel_right]
  right_inv x := by ext <;> simp [charTwo_add_cancel_right]
  map_mul' x y := by
    ext
    · rfl
    · simp only [mul_fst, mul_snd, map_add]
      abel

/-- Hypothesis of Theorem A: every automorphism of `BilinGroup β₀` is central. -/
def AllAutCentral : Prop :=
  ∀ α : BilinGroup β₀ ≃* BilinGroup β₀, ∃ L : V →ₗ[ZMod 2] W, ∀ x, α x = centralAut β₀ L x

/-- The linear permutation `θ_{A,B}(a, c) = (Aa, Bc)` on `BilinGroup β₀`. -/
def thetaPerm (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W) :
    Equiv.Perm (BilinGroup β₀) where
  toFun x := ⟨A x.fst, B x.snd⟩
  invFun x := ⟨A.symm x.fst, B.symm x.snd⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

@[simp] lemma thetaPerm_apply_fst (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W)
    (x : BilinGroup β₀) : (thetaPerm β₀ A B x).fst = A x.fst := rfl

@[simp] lemma thetaPerm_apply_snd (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W)
    (x : BilinGroup β₀) : (thetaPerm β₀ A B x).snd = B x.snd := rfl

lemma thetaPerm_one : thetaPerm β₀ 1 1 = 1 := by
  ext x <;> rfl

lemma thetaPerm_mul (A₁ A₂ : V ≃ₗ[ZMod 2] V) (B₁ B₂ : W ≃ₗ[ZMod 2] W) :
    thetaPerm β₀ (A₁ * A₂) (B₁ * B₂) = thetaPerm β₀ A₁ B₁ * thetaPerm β₀ A₂ B₂ := by
  ext x <;> rfl

lemma thetaPerm_inv (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W) :
    (thetaPerm β₀ A B)⁻¹ = thetaPerm β₀ A⁻¹ B⁻¹ := by
  have h : thetaPerm β₀ A B * thetaPerm β₀ A⁻¹ B⁻¹ = 1 := by
    rw [← thetaPerm_mul]
    simp [thetaPerm_one]
  calc
    (thetaPerm β₀ A B)⁻¹
        = (thetaPerm β₀ A B)⁻¹ * (thetaPerm β₀ A B * thetaPerm β₀ A⁻¹ B⁻¹) := by
            rw [h, mul_one]
    _ = thetaPerm β₀ A⁻¹ B⁻¹ := by simp [← mul_assoc]

lemma thetaPerm_conj_centralAut (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W)
    (L : V →ₗ[ZMod 2] W) :
    thetaPerm β₀ A B * (centralAut β₀ L).toEquiv * (thetaPerm β₀ A B)⁻¹ =
      (centralAut β₀ (B.toLinearMap.comp (L.comp A.symm.toLinearMap))).toEquiv := by
  ext x
  · change A (A.symm x.fst) = x.fst
    simp
  · change B (B.symm x.snd + L (A.symm x.fst)) = x.snd + B (L (A.symm x.fst))
    simp

lemma thetaPerm_conj_mulRight (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W)
    (g : BilinGroup β₀) :
    ∃ L : V →ₗ[ZMod 2] W,
      thetaPerm β₀ A B * Equiv.mulRight g * (thetaPerm β₀ A B)⁻¹ =
        Equiv.mulRight (thetaPerm β₀ A B g) * (centralAut β₀ L).toEquiv := by
  let L : V →ₗ[ZMod 2] W :=
    B.toLinearMap.comp ((flipBilin β₀ g.fst).comp A.symm.toLinearMap) + flipBilin β₀ (A g.fst)
  refine ⟨L, ?_⟩
  ext x
  · change A (A.symm x.fst + g.fst) = x.fst + A g.fst
    simp
  · change B (B.symm x.snd + g.snd + β₀ (A.symm x.fst) g.fst) =
      (x.snd + (B (β₀ (A.symm x.fst) g.fst) + β₀ x.fst (A g.fst))) +
        B g.snd + β₀ x.fst (A g.fst)
    simp only [map_add, LinearEquiv.apply_symm_apply]
    have hcancel : β₀ x.fst (A g.fst) + β₀ x.fst (A g.fst) = 0 := charTwo_add_self _
    calc
      x.snd + B g.snd + B (β₀ (A.symm x.fst) g.fst)
          = x.snd + B g.snd + B (β₀ (A.symm x.fst) g.fst) +
              (β₀ x.fst (A g.fst) + β₀ x.fst (A g.fst)) := by rw [hcancel, add_zero]
      _ = x.snd + (B (β₀ (A.symm x.fst) g.fst) + β₀ x.fst (A g.fst)) +
            B g.snd + β₀ x.fst (A g.fst) := by abel

lemma thetaPerm_conj_mem_Hol (hcent : AllAutCentral β₀)
    (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W)
    {f : Equiv.Perm (BilinGroup β₀)} (hf : f ∈ Hol (BilinGroup β₀)) :
    thetaPerm β₀ A B * f * (thetaPerm β₀ A B)⁻¹ ∈ Hol (BilinGroup β₀) := by
  rcases (mem_Hol_iff f).mp hf with ⟨g, α, rfl⟩
  rcases hcent α with ⟨L, hL⟩
  have hα : α.toEquiv = (centralAut β₀ L).toEquiv := by
    ext x
    · exact congrArg BilinGroup.fst (hL x)
    · exact congrArg BilinGroup.snd (hL x)
  rw [hα]
  have hsplit :
      thetaPerm β₀ A B * (Equiv.mulRight g * (centralAut β₀ L).toEquiv) * (thetaPerm β₀ A B)⁻¹ =
        (thetaPerm β₀ A B * Equiv.mulRight g * (thetaPerm β₀ A B)⁻¹) *
        (thetaPerm β₀ A B * (centralAut β₀ L).toEquiv * (thetaPerm β₀ A B)⁻¹) := by
    simp [mul_assoc]
  rw [hsplit]
  apply (Hol (BilinGroup β₀)).mul_mem
  · rcases thetaPerm_conj_mulRight β₀ A B g with ⟨Lg, hLg⟩
    rw [hLg]
    exact (Hol (BilinGroup β₀)).mul_mem (mulRight_mem_Hol _) (aut_toEquiv_mem_Hol _)
  · rw [thetaPerm_conj_centralAut]
    exact aut_toEquiv_mem_Hol _

/-- Main Theorem A (Step 1, membership): every linear permutation `θ_{A,B}` lies in `NHol(G)`. -/
theorem thetaPerm_mem_NHol (hcent : AllAutCentral β₀)
    (A : V ≃ₗ[ZMod 2] V) (B : W ≃ₗ[ZMod 2] W) :
    thetaPerm β₀ A B ∈ NHol (BilinGroup β₀) := by
  apply mem_normalizer_of_conj
  · intro f hf
    exact thetaPerm_conj_mem_Hol β₀ hcent A B hf
  · intro f hf
    rw [thetaPerm_inv]
    have h := thetaPerm_conj_mem_Hol β₀ hcent A⁻¹ B⁻¹ hf
    simpa [thetaPerm_inv] using h

/-- Main Theorem A (Step 1, homomorphism): `GL(V) × GL(W) →* NHol(G)`. -/
def thetaHom (hcent : AllAutCentral β₀) :
    (V ≃ₗ[ZMod 2] V) × (W ≃ₗ[ZMod 2] W) →* NHol (BilinGroup β₀) where
  toFun p := ⟨thetaPerm β₀ p.1 p.2, thetaPerm_mem_NHol β₀ hcent p.1 p.2⟩
  map_one' := Subtype.ext (thetaPerm_one β₀)
  map_mul' p q := Subtype.ext (thetaPerm_mul β₀ p.1 q.1 p.2 q.2)

/-- Main Theorem A (Step 1, injectivity modulo `Hol(G)`):
    `GL(V) × GL(W)` embeds directly into `T(G) = NHol(G) / Hol(G)`. -/
theorem thetaHom_injective_mod_Hol (hcent : AllAutCentral β₀) :
    Function.Injective
      ((QuotientGroup.mk' (HolSubgroup (BilinGroup β₀))).comp (thetaHom β₀ hcent)) := by
  rw [injective_iff_map_eq_one]
  intro p hp
  have hmem : thetaPerm β₀ p.1 p.2 ∈ Hol (BilinGroup β₀) :=
    (quotient_mk_eq_one_iff (thetaHom β₀ hcent p)).mp hp
  have hfix : thetaPerm β₀ p.1 p.2 1 = 1 := by
    ext <;> simp
  rcases (mem_Hol_fix_one_iff _ hfix).mp hmem with ⟨α, hα⟩
  rcases hcent α with ⟨L, hL⟩
  have heq : ∀ x : BilinGroup β₀, thetaPerm β₀ p.1 p.2 x = centralAut β₀ L x := by
    intro x
    calc
      thetaPerm β₀ p.1 p.2 x = α x := congrArg (fun e => e x) hα
      _ = centralAut β₀ L x := hL x
  apply Prod.ext
  · ext v
    exact congrArg BilinGroup.fst (heq ⟨v, 0⟩)
  · ext v
    have hw := congrArg BilinGroup.snd (heq ⟨0, v⟩)
    simpa [centralAut] using hw

end MainTheoremAStep1

end BilinGroup

end Kourovka20108c

#print axioms Kourovka20108c.BilinGroup.thetaHom_injective_mod_Hol
