# API adaptation notes — Batch 1 (Mathlib 4.37.0-rc2, commit 9f5e3ee2890d150b4b0cd169c90365256c03287b)

All changes below are strictly equivalent API/name adaptations required by this Mathlib
revision. **No theorem statement was modified, no proof step concerning the mathematics was
removed, and no `sorry` / `admit` / `axiom` was introduced.**

## 1. `Kourovka20108c/Holomorph.lean`

### 1.1 Import path (module restructure)

```diff
-import Mathlib.GroupTheory.Subgroup.Normalizer
+import Mathlib.Algebra.Group.Subgroup.Basic
```

`Mathlib/GroupTheory/Subgroup/Normalizer.lean` no longer exists in this revision;
`Subgroup.normalizer` and `Subgroup.mem_normalizer_iff` now live in
`Mathlib/Algebra/Group/Subgroup/Defs.lean` and are re-exported by
`Mathlib/Algebra/Group/Subgroup/Basic.lean`.

### 1.2 `Subgroup.normalizer` now takes a `Set`, not a `Subgroup`

```diff
 def Hol : Subgroup (Equiv.Perm G) :=
-  (rhoRange G).normalizer
+  Subgroup.normalizer (rhoRange G : Set (Equiv.Perm G))

 def NHol : Subgroup (Equiv.Perm G) :=
-  (Hol G).normalizer
+  Subgroup.normalizer (Hol G : Set (Equiv.Perm G))

 lemma mem_normalizer_of_conj ... :
-    g ∈ H.normalizer := by
+    g ∈ Subgroup.normalizer (H : Set K) := by
```

### 1.3 `inv_mem'` of `rhoRange`: former `calc` no longer closes

```diff
   inv_mem' := by
     rintro _ ⟨g, rfl⟩
-    have h : Equiv.mulRight g * Equiv.mulRight g⁻¹ = 1 := by
-      ext x; simp [Equiv.Perm.mul_apply, mul_assoc]
     refine ⟨g⁻¹, ?_⟩
-    calc
-      (Equiv.mulRight g)⁻¹
-          = (Equiv.mulRight g)⁻¹ * (Equiv.mulRight g * Equiv.mulRight g⁻¹) := by
-              rw [h, mul_one]
-      _ = Equiv.mulRight g⁻¹ := by simp [← mul_assoc]
+    exact ⟨g⁻¹, by simp⟩
```

The new `simp` set contains `Equiv.mulRight_symm`
(`(Equiv.mulRight a).symm = Equiv.mulRight a⁻¹`), which closes the goal directly.

### 1.4 Orientation in `mem_Hol_fix_one_iff`

```diff
     have hg : g = 1 := by
-      simpa [Equiv.Perm.mul_apply] using h1.symm
+      simpa [Equiv.Perm.mul_apply] using h1
     subst hg
     refine ⟨α, ?_⟩
     ext x
-    simp [Equiv.Perm.mul_apply]
+    simp
```

`simp` normalises `(Equiv.mulRight g * α.toEquiv) 1` to `g`, hence `h1 : g = 1` already has
the required orientation (`h1.symm : 1 = g` did not). The trailing `Equiv.Perm.mul_apply`
is reported unused by the linter and was dropped.

## 2. `Kourovka20108c/BilinearGroup.lean`

### 2.1 Import path

```diff
-import Mathlib.LinearAlgebra.LinearMap.Basic
+import Mathlib.Algebra.Module.LinearMap.Basic
```

`Mathlib/LinearAlgebra/LinearMap/` no longer exists; the `LinearMap` API moved to
`Mathlib/Algebra/Module/LinearMap/` (`Defs.lean` + `Basic.lean`).

### 2.2 `abel` tactic now needs its own import

```diff
 import Mathlib.Algebra.Module.Equiv.Basic
+import Mathlib.Tactic.Abel
 import Kourovka20108c.Holomorph
```

### 2.3 `LinearMap.flip` was removed — local helper `flipBilin`

```diff
+def flipBilin {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
+    [AddCommGroup W] [Module (ZMod 2) W]
+    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W where
+  toFun x :=
+    { toFun := fun y => β y x
+      map_add' := fun y₁ y₂ => by simp
+      map_smul' := fun c y => by simp }
+  map_add' := fun x₁ x₂ => by ext y; simp
+  map_smul' := fun c x => by ext y; simp
```

`#check @LinearMap.flip` yields `unknown identifier` in this revision. The helper is
definitionally the same map: `(flipBilin β) x y = β y x`.

```diff
   let L : V →ₗ[ZMod 2] W :=
-    B.toLinearMap.comp ((β₀.flip g.fst).comp A.symm.toLinearMap) + β₀.flip (A g.fst)
+    B.toLinearMap.comp ((flipBilin β₀ g.fst).comp A.symm.toLinearMap) + flipBilin β₀ (A g.fst)
```

### 2.4 Final injectivity step: `p = 1` is a product, so `Prod.ext` comes first

```diff
-  ext v
-  · exact congrArg BilinGroup.fst (heq ⟨v, 0⟩)
-  · have hw := congrArg BilinGroup.snd (heq ⟨0, v⟩)
-    simpa using hw
+  apply Prod.ext
+  · ext v
+    exact congrArg BilinGroup.fst (heq ⟨v, 0⟩)
+  · ext v
+    have hw := congrArg BilinGroup.snd (heq ⟨0, v⟩)
+    simpa [centralAut] using hw
```

`p : (V ≃ₗ[K] V) × (W ≃ₗ[K] W)`; `ext v` alone cannot split the pair. `centralAut` must be
unfolded for `((centralAut β₀ L) ⟨0, v⟩).snd` to reduce to `v + L 0`.

### 2.5 Linter cleanup (no semantic change)

```diff
-      simp only [mul_fst, mul_snd, inv_fst, inv_snd, one_snd]
+      simp only [mul_snd, inv_fst, inv_snd, one_snd]
```

## 3. Project-level adaptations

* `lakefile.lean`: `require mathlib from "E:/MATH/tool/mathlib"` (path dependency on the
  local, pre-built Mathlib checkout; only our two files are compiled).
* `.lake/packages` is a directory junction to `E:/MATH/tool/mathlib/.lake/packages` so that
  the cached dependency builds are reused instead of recompiled from source.
* Sources are stored without BOM (a PowerShell `Set-Content -Encoding utf8` round-trip had
  injected a BOM and corrupted the UTF-8 symbols; both files were rewritten cleanly).

---

# API adaptation notes — Batch 2 (`PathGroup.lean`, `UniversalEmbedding.lean`)

Same Mathlib revision. All theorem **statements** (`pathGroup_allAutCentral`,
`universal_embedding_into_T`, `kourovka_20_108c_p2`, `card_pathGroup`,
`pathGroup_center_eq`, `pathQ_eq_zero_iff`, `pathGroup_induced_eq_id`) are unchanged.
The following are proof/API adaptations only.

## 4. `Kourovka20108c/PathGroup.lean`

### 4.1 Imports

```diff
 import Mathlib.Algebra.Module.LinearMap.Basic
+import Mathlib.Algebra.BigOperators.Pi
```
(`Finset.sum_apply` is now `Finset.sum_apply` from `Mathlib.Algebra.BigOperators.Pi`.)

There is **no** `Mathlib.Tactic.Omega` module in this Mathlib; `omega` is available from the
existing imports, so no extra import is needed.

### 4.2 `ZMod 2` case splits: `fin_cases` produces `↑⟨0, ⋯⟩` and breaks `decide`/`simp`

```diff
-lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
-  fin_cases a <;> decide
+lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
+  revert a
+  decide
+
+lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
+  revert r
+  decide
```

```diff
-  fin_cases r
-  · simp [hf0]
-  · simp
+  rcases zmod2_cases r with h | h
+  · rw [h]; simp [hf0]
+  · rw [h]; simp
```

Same substitution in `pathQ_eq_zero_iff` (`fin_cases a0 <;> fin_cases a1`) and in the
`hvals` helper (`fin_cases b`): replaced by `rcases zmod2_cases ...`.

### 4.3 `pathBeta`: the elaborator normalises `k.val + 2 < m + 1` to `k.val + 2 ≤ m`

```diff
-          if h : k.val + 2 < m + 1 then a ⟨k.val + 2, h⟩ * b ⟨k.val + 2, h⟩ else 0
+          if h : k.val + 2 ≤ m then a ⟨k.val + 2, by omega⟩ * b ⟨k.val + 2, by omega⟩ else 0
```

with the proofs of the four linearity fields written as

```lean
ext k
by_cases h : k.val + 2 ≤ m <;>
  simp only [h, ↓reduceDIte, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, add_mul] <;> ring
```

(and the analogous `map_smul'` variants with `LinearMap.smul_apply`, `smul_eq_mul`,
`RingHom.id_apply`). The map itself is unchanged: `(a, b) ↦ a k.succ * b k.castSucc` plus the
`k + 2` term whenever `k + 2 < m + 1`.

### 4.4 Helper proofs

* `pi_zmod2_eq_sum_single`: `simp [Finset.sum_apply, Pi.single_apply]` →
  `simp [Pi.single_apply, Finset.sum_apply]` (argument order irrelevant, lemma now from the
  Pi big-operators module).
* `pathOmega_apply` / `pathQ_apply`: `dite_true` → `↓reduceDIte`; `pathQ_apply` proof adds
  `Nat.lt_succ_iff` to the simp set and case-splits on `k.val + 2 ≤ m`.
* `pathOmega_eVec_far`, `pathQ_eVec_*`: added `<;> omega` fallbacks; the `hprod` proofs now
  rewrite `(Fin.castSucc k).val` / `(Fin.succ k).val` using the definitional identities
  `k.castSucc.val = k.val`, `k.succ.val = k.val + 1`.
* `pathQ_eVec_ge2` last case: `simp [hle, heq] <;> omega`.
* `subst` on `Fin` equalities that occur in other hypotheses:
  `have : i = ⟨0, by omega⟩ := Fin.ext hi0; subst this` → `…; rw [this]`
  (same for `subst hi`).
* `induction ... using Nat.strong_induction_on with | h r ih =>` →
  `| ind r ih =>` (the case name produced by this eliminator is `ind`).
* `hv_lt : ∀ t : ℕ, t < j → v ⟨t, by omega⟩ = 0` →
  `∀ t : ℕ, ∀ ht : t < j, v ⟨t, by omega⟩ = 0` (the `by omega` index proof needs the
  hypothesis in its local context).
* `pathGroup_allAutCentral`:
  * removed a redundant `rw [← hv_def]` (the goal already displays `v`);
  * `hα_fst` proved by `rw [hα_decomp x]`;
  * explicit arguments for `hα_fst` / `hαsymm_fst` in the `calc` steps of `hAA'`, `hA'A`,
    `hAadd` (metavariable no longer inferred through the `let`-bound `A'`);
  * `ext` on `BilinGroup` equality over-applied to the function field `W = Fin m → ZMod 2`;
    replaced by `apply BilinGroup.ext`.

## 5. `Kourovka20108c/UniversalEmbedding.lean`

### 5.1 `cayleyFin` is noncomputable

```diff
-def cayleyFin (H : Type*) [Group H] [Fintype H] :
+noncomputable def cayleyFin (H : Type*) [Group H] [Fintype H] :
```

### 5.2 `permToLinearEquiv_injective`

Replaced the `congrArg (fun e => e (Pi.single j 1) (σ j))` step (metavariable/coercion
inference) by `DFunLike.congr_fun`, and `Equiv.Perm.inv_apply_self` (absent) by
`Equiv.symm_apply_apply` + `rw`:

```diff
-  have hv := congrArg (fun e => e (Pi.single j (1 : ZMod 2)) (σ j)) h
+  have hv : (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) (σ⁻¹ (σ j)) =
+      (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) (τ⁻¹ (σ j)) := by
+    have h1 : (permToLinearEquiv n σ) (Pi.single j (1 : ZMod 2)) =
+        (permToLinearEquiv n τ) (Pi.single j (1 : ZMod 2)) :=
+      DFunLike.congr_fun h (Pi.single j (1 : ZMod 2))
+    have h2 := congrFun h1 (σ j)
+    simpa [permToLinearEquiv] using h2
+  have hsymm : σ⁻¹ (σ j) = j := Equiv.symm_apply_apply σ j
+  rw [hsymm] at hv
+  simp only [Pi.single_eq_same] at hv
```

and in the `τ⁻¹ (σ j) = j` branch the goal is a `Fin.val` equality, so

```diff
-    have h' := congrArg τ hEq
-    simpa using h'.symm
+    have h' : σ j = τ j := by
+      have h1 := congrArg τ hEq
+      simpa using h1
+    rw [h']
```

### 5.3 `Fintype (Multiplicative (ZMod q))`

There is no synthesised `Fintype (Multiplicative (ZMod q))` instance; it is now provided
explicitly (with the same cardinality computation through `Fintype.card_congr`):

```lean
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hequiv : ZMod q ≃ Multiplicative (ZMod q) :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Fintype (Multiplicative (ZMod q)) := Fintype.ofEquiv (ZMod q) hequiv
  ...
  have hqcard : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_congr hequiv]
    simp [ZMod.card]
```

