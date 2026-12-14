import Lake
open Lake DSL

package kourovka20108c where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from "E:/MATH/tool/mathlib"

@[default_target]
lean_lib Kourovka20108c where
  roots := #[`Kourovka20108c]
