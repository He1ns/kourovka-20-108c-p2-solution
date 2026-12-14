import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Kourovka20108c

section Holomorph

variable (G : Type*) [Group G]

/-- The right regular representation `ρ(G) ≤ Perm G`. -/
def rhoRange : Subgroup (Equiv.Perm G) where
  carrier := { f | ∃ g : G, f = Equiv.mulRight g }
  one_mem' := ⟨1, by ext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁, by ext x; simp [Equiv.Perm.mul_apply, mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, by simp⟩

/-- The holomorph `Hol(G) = N_{S(G)}(ρ(G))`. -/
def Hol : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (rhoRange G : Set (Equiv.Perm G))

/-- The multiple holomorph `NHol(G) = N_{S(G)}(Hol(G))`. -/
def NHol : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (Hol G : Set (Equiv.Perm G))

/-- `Hol(G)` viewed as a normal subgroup of `NHol(G)`. -/
abbrev HolSubgroup : Subgroup (NHol G) :=
  (Hol G).subgroupOf (NHol G)

instance : (HolSubgroup G).Normal where
  conj_mem h hh n := by
    change (n : Equiv.Perm G) * (h : Equiv.Perm G) * (n : Equiv.Perm G)⁻¹ ∈ Hol G
    exact (Subgroup.mem_normalizer_iff.mp n.2 (h : Equiv.Perm G)).mp hh

/-- The Miller quotient `T(G) = NHol(G) / Hol(G)`. -/
abbrev MultipleHolomorphQuot :=
  NHol G ⧸ HolSubgroup G

variable {G}

lemma mem_normalizer_of_conj {K : Type*} [Group K] {H : Subgroup K} {g : K}
    (h1 : ∀ x ∈ H, g * x * g⁻¹ ∈ H) (h2 : ∀ x ∈ H, g⁻¹ * x * g ∈ H) :
    g ∈ Subgroup.normalizer (H : Set K) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact h1 x
  · intro hx
    have h := h2 _ hx
    simpa [mul_assoc] using h

lemma mulRight_mem_rhoRange (g : G) : Equiv.mulRight g ∈ rhoRange G :=
  ⟨g, rfl⟩

lemma mulRight_mem_Hol (g : G) : Equiv.mulRight g ∈ Hol G :=
  Subgroup.le_normalizer (mulRight_mem_rhoRange g)

lemma aut_toEquiv_mem_Hol (α : G ≃* G) : α.toEquiv ∈ Hol G := by
  apply mem_normalizer_of_conj
  · rintro _ ⟨x, rfl⟩
    refine ⟨α x, ?_⟩
    ext y
    change α (α.symm y * x) = y * α x
    simp
  · rintro _ ⟨x, rfl⟩
    refine ⟨α.symm x, ?_⟩
    ext y
    change α.symm (α y * x) = y * α.symm x
    simp

/-- Standard characterization `Hol(G) = ρ(G) · Aut(G)`. -/
theorem mem_Hol_iff (f : Equiv.Perm G) :
    f ∈ Hol G ↔ ∃ (g : G) (α : G ≃* G), f = Equiv.mulRight g * α.toEquiv := by
  constructor
  · intro hf
    let g : G := f 1
    let e : Equiv.Perm G := Equiv.mulRight g⁻¹ * f
    have he_mem : e ∈ Hol G := (Hol G).mul_mem (mulRight_mem_Hol g⁻¹) hf
    have he1 : e 1 = 1 := by
      change f 1 * g⁻¹ = 1
      simp [g]
    have he1_inv : e⁻¹ 1 = 1 := by
      calc
        e⁻¹ 1 = e⁻¹ (e 1) := by rw [he1]
        _ = 1 := by simp
    have hmul : ∀ x y : G, e (x * y) = e x * e y := by
      intro x y
      have hconj : e * Equiv.mulRight y * e⁻¹ ∈ rhoRange G :=
        (Subgroup.mem_normalizer_iff.mp he_mem (Equiv.mulRight y)).mp (mulRight_mem_rhoRange y)
      rcases hconj with ⟨z, hz⟩
      have hz_eq : z = e y := by
        have h1 := congrArg (fun p : Equiv.Perm G => p 1) hz
        simpa [Equiv.Perm.mul_apply, he1_inv] using h1.symm
      have hxy := congrArg (fun p : Equiv.Perm G => p (e x)) hz
      simpa [Equiv.Perm.mul_apply, hz_eq] using hxy
    let α : G ≃* G :=
      { toEquiv := e
        map_mul' := hmul }
    refine ⟨g, α, ?_⟩
    ext x
    change f x = (f x * g⁻¹) * g
    simp [mul_assoc]
  · rintro ⟨g, α, rfl⟩
    exact (Hol G).mul_mem (mulRight_mem_Hol g) (aut_toEquiv_mem_Hol α)

/-- Elements of `Hol(G)` fixing `1` are precisely the group automorphisms of `G`. -/
lemma mem_Hol_fix_one_iff (f : Equiv.Perm G) (h1 : f 1 = 1) :
    f ∈ Hol G ↔ ∃ α : G ≃* G, f = α.toEquiv := by
  rw [mem_Hol_iff]
  constructor
  · rintro ⟨g, α, rfl⟩
    have hg : g = 1 := by
      simpa [Equiv.Perm.mul_apply] using h1
    subst hg
    refine ⟨α, ?_⟩
    ext x
    simp
  · rintro ⟨α, rfl⟩
    refine ⟨1, α, ?_⟩
    ext x
    simp

lemma quotient_mk_eq_one_iff (n : NHol G) :
    QuotientGroup.mk' (HolSubgroup G) n = 1 ↔ (n : Equiv.Perm G) ∈ Hol G := by
  change (QuotientGroup.mk n : MultipleHolomorphQuot G) = 1 ↔ (n : Equiv.Perm G) ∈ Hol G
  rw [QuotientGroup.eq_one_iff]
  rfl

end Holomorph

end Kourovka20108c
