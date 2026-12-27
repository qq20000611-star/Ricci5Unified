import Ricci5.KummerA1AxisFTC

/-! # Supremum and time estimates for the axial primitive -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem unit_bound {g : ℝ → ℝ} (p : ∀ t ∈ unitSeg, |g t| ≤ b) :
    |∫ t in unitSeg, g t| ≤ b := by
  have j := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=g) (C:=b)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)).measure_lt_top
    (fun t u => by rw [Real.norm_eq_abs]; exact p t u)
  simpa [Real.norm_eq_abs,unitSeg,Measure.real,Real.volume_Icc] using j

theorem Smooth.meanBound (f : Smooth (cyl S T R) F)
    (x : z ∈ cyl S T R) (l : y ∈ cyl S T R)
    (v : ∀ t ∈ unitSeg, |F (runAxis y t) - F (runAxis z t)| ≤ b) :
    |AxisChart.meanAxis F y - AxisChart.meanAxis F z| ≤ b := by
  have h := f.run
  rw [AxisChart.meanAxis,AxisChart.meanAxis,←integral_sub
    (h.integrable isCompact_Icc l) (h.integrable isCompact_Icc x)]
  exact unit_bound v

theorem B.mean_ax (f : B (cyl S T R) F) : B (cyl S T R) (meanAxis F) := by
  obtain ⟨M,p,g⟩ := f
  exact ⟨M,p,fun _ j => unit_bound fun _ u => g _ (run_in j u)⟩

theorem H.mean_ax (f : H (cyl S T R) a F) (s : Smooth (cyl S T R) F) :
    H (cyl S T R) a (meanAxis F) := by
  obtain ⟨M,p,g⟩ := f
  refine ⟨M,p,fun {_} x {_} l {_} d j => s.meanBound x l (fun _ e => ?_)⟩
  exact g (run_in x e) (run_in l e) d (run_near j e)

theorem Kt.mean_ax (f : Kt (cyl S T R) a F) (s : Smooth (cyl S T R) F) :
    Kt (cyl S T R) a (meanAxis F) := by
  obtain ⟨M,p,g⟩ := f
  refine ⟨M,p,fun {_} x {_} l {_} d j eq => s.meanBound x l (fun _ e => ?_)⟩
  exact g (run_in x e) (run_in l e) d (run_near j e) (by simp [runAxis,pin,sp,eq])

theorem B.primitive (f : B (cyl S T R) F) : B (cyl S T R) (prim F) :=
  (sp_bdd _ _ _ _).mul f.mean_ax

end Ricci5.Kummer.AxisChart
