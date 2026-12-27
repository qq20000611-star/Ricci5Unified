import Ricci5.KummerAxialRatePair

/-! # Pullback to an axial line and normalization of the parabolic derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

def test (r t u : ℝ) (x : E) (P : Fibre →L[ℝ] ℝ) (U : J → Field) (z : Y) :=
  linear P U (t+r^2*(z.1-u),line r x z.2)

@[simp] theorem at_center (r t u : ℝ) (x : E) (P : Fibre →L[ℝ] ℝ) (U : J → Field) :
    test r t u x P U (u,0) = P (live U (t,x)) := by simp [test,line,linear]

theorem time (a : u ∈ Ioo (0:ℝ) 1) (k : ∀ j, DifferentiableAt ℝ (fun v => U j (v,x)) t)
    (r : ℝ) (P : Fibre →L[ℝ] ℝ) :
    rate 1 (test r t u x P U) (u,0) = r^2 * P (velocity U (t,x)) := by
  have d : HasDerivAt (fun v => t+r^2*(v-u)) (r^2) u := by
    simpa using (((hasDerivAt_id' u).sub_const u).const_mul (r^2)).const_add t
  have j : HasDerivAt (fun v => linear P U (v,x)) (P (velocity U (t,x))) (t+r^2*(u-u)) := by
    simpa using dt P k
  have h := (j.comp u d).deriv
  rw [←Puncture.tempo_eq (z:=(u,0)) a,mul_comm]
  simpa [Puncture.tempo,test,line,Function.comp_def] using h

theorem space (r u : ℝ) (P : Fibre →L[ℝ] ℝ)
    (k : ∀ j, ContDiffAt ℝ 2 (AtlasHeat.slice (U j) t) x) :
    ds 0 (ds 0 (test r t u x P U)) (u,0) = r^2 * P (accel U (t,x)) := by
  have l : ContDiffAt ℝ 2 (AtlasHeat.slice (linear P U) t) x :=
    P.contDiff.contDiffAt.comp (f:=fun y => live U (t,y)) _ (contDiffAt_pi.mpr k)
  change dx 0 (dx 0 (fun y => linear P U (t+r^2*(u-u),line r x y))) 0 = _
  rw [sub_self,mul_zero,add_zero,←dzz P k]
  simpa only [line,PiLp.zero_apply,mul_zero,zero_smul,add_zero] using!
    second (g:=AtlasHeat.slice (linear P U) t) (x:=x) (r:=r) (y:=0) (by simpa [line] using l)

end Ricci5.AxialRate
