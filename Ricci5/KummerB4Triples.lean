import Ricci5.KummerB4BoundedBilinear

/-! # Hölder composition with three inputs on a fixed strip -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

universe u₁ u₂ u₃
theorem H.comp₃ {I : Type*} {d : Grid I}
    {E : Type u₁} {F : Type u₂} {G : Type u₃} {R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (T : E → F → G → R)
    (h : ∀ {U : Type (max u₁ u₂ u₃)} [NormedAddCommGroup U] [NormedSpace ℝ U] {e : U → E}
      {f : U → F} {g : U → G}, ContDiff ℝ 1 e → ContDiff ℝ 1 f → ContDiff ℝ 1 g →
       ContDiff ℝ 1 (fun x => T (e x) (f x) (g x)))
    {i : Points I → E} {j : Points I → F} {k : Points I → G}
    (a : H d 1 i) (b : H d 1 j) (c : H d 1 k) :
    H d 1 (fun z => T (i z) (j z) (k z)) := by
  have w : ContDiff ℝ 1 (fun p : E × F × G => T p.1 p.2.1 p.2.2) :=
    h contDiff_fst (by fun_prop) (by fun_prop)
  exact (a.pair (b.pair c)).smooth w

end Ricci5.Kummer.Residual
