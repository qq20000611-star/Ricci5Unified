import Ricci5.KummerOsculateComposition

/-! # Pairing osculating fields and reading their spatial jets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Osculate

open Kummer.Residual
variable {U V W E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h k : U → V} {g f : V → W} {p : U} {x : V}

namespace Contact

theorem test {L : V →L[ℝ] W} (a : ContDiffAt ℝ 2 h p) (b : ContDiffAt ℝ 2 k p)
    (c : Contact (L ∘ h) (L ∘ k) p) (x y : U) :
    L (fderiv ℝ h p x) = L (fderiv ℝ k p x) ∧
    L (fderiv ℝ (fderiv ℝ h) p x y) = L (fderiv ℝ (fderiv ℝ k) p x y) := by
  rw [← first_linear a,← first_linear b,← second_linear a,← second_linear b,c.one,c.two]
  exact ⟨rfl,rfl⟩

theorem pair {s t : U → W} (a : Contact h k p) (b : Contact s t p) :
    Contact (fun u => (h u,s u)) (fun u => (k u,t u)) p := by
  have e := a.left.prodMk b.left
  have l := a.right.prodMk b.right
  have v x y := test (L:=ContinuousLinearMap.fst ℝ V W) e l a x y
  have w x y := test (L:=ContinuousLinearMap.snd ℝ V W) e l b x y
  exact ⟨e,l,Prod.ext a.zero b.zero,
    ContinuousLinearMap.ext fun x => Prod.ext (v x x).1 (w x x).1,
    ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y =>
      Prod.ext (v x y).2 (w x y).2⟩

theorem spatial_eq {f g : V → Form V} (a : Contact f g x) :
    spatial f x = spatial g x := Prod.ext a.zero (Prod.ext a.one a.two)

theorem drift_eq {f g : Space V → V} {v : Space V} (a : Contact f g v) :
    Foliation.drift f v = Foliation.drift g v := Prod.ext a.zero (Prod.ext a.one a.two)

end Contact

end Ricci5.Osculate
