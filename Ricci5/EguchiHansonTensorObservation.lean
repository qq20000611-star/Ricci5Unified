import Ricci5.EguchiHansonAncientTensor

/-! Point values may converge to the exceptional sphere where Euler
coordinates fail to be a frame. Only the marked norm has to extend. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link
open Ricci5.PeriodMoments.QuaternionFrame Ricci5.Kummer.CapHeat Ricci5.CapMoments

structure TensorObservation (μ : Measure OpenChart) [μ.IsOpenPosMeasure]
    (a c : ℝ) (u : Profile OpenChart Columns) (z : ℝ) where
  derivs : AncientDerivatives μ c 0 u
  bound : ∀ x, ∃ M, ∀ t≤0, ∀ z, ‖u t z x‖≤M
  con : Continuous (u 0 z)
  Q : Fin 3 → Coeff
  U : Fin 3 → Family
  B : Fin 3 → Family
  rep : u 0 z=assemble Q
  test : ∀ j, TestedPair a (c • derivs.uzz 0 z-derivs.ut 0 z) j (Q j) (U j) (B j)
  moments : ∀ j, MaterialLimit μ (modeField a j) (u 0 z)
  value : ℝ × Angle → ℝ
  continuous : ContinuousOn value strip
  agrees : ∀ x : OpenChart, value x.val=‖u 0 z x‖

theorem TensorObservation.zero {μ : Measure OpenChart} [μ.IsOpenPosMeasure]
    {a c : ℝ} {u : Profile OpenChart Columns} {z : ℝ}
    (obs : TensorObservation μ a c u z) (ha : 0<a) (hc : 0<c)
    {x : ℝ × Angle} (hx : x∈strip) : obs.value x=0 := by
  have zero := ancient_tensor_zero ha hc obs.derivs obs.bound z obs.con obs.rep obs.test obs.moments
  have e : EqOn obs.value (fun _ => 0) inside := by
    intro y hy
    have h := obs.agrees ⟨y,hy⟩
    rw [zero,Pi.zero_apply,norm_zero] at h
    exact h
  exact extend obs.continuous continuousOn_const e hx

end Ricci5.EguchiHanson.Link
