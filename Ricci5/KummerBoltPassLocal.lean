import Ricci5.KummerBoltSampleWeight

/-! # Continuous dependence of the quaternion reading on the point and the fibre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltPass

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas (J Fibre Tensor live assign)
open EguchiHanson EguchiHanson.Link PeriodMoments.QuaternionFrame
open Microscope (Focus atTime angle)
open BoltSample (draw coeff weight)
open AxialFamily (patch fits)
open CapLimit (place)
open Heart (field solution ancient scale gain Run)
open scoped RealInnerProductSpace
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {T t M : ℝ} {V : ALE.Spin} {b : Bool} {i₀ : Tip} {d : Bool} {q : C2}
    {I : Type*} {l : Filter I} {ι : I → ℕ} {Y₀ : I → Y} {z : Y}

theorem card : Continuous (fun P : OpenChart × Fibre => BoltProfile.map P.1 P.2) := by
  have c : Continuous (fun P : OpenChart × Fibre => BoltProfile.mat P.1 P.2) := by
    refine continuous_matrix fun i j => ?_
    exact ((CapRead.block.continuous.comp continuous_snd).clm_apply
      ((BoltProfile.e_cont i).comp continuous_fst)).clm_apply ((BoltProfile.e_cont j).comp continuous_fst)
  have r : Continuous (fun P : OpenChart × Fibre => BoltColumns.point P.1 3) :=
    (continuous_apply 3).comp (BoltColumns.cont.comp continuous_fst)
  have a := BoltColumns.pack_cont.comp (r.prodMk c)
  simp only [BoltProfile.map,ContinuousLinearMap.comp_apply]
  exact a

end Ricci5.BoltPass
