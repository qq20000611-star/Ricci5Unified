import Ricci5.KummerLocalMaximum
import Ricci5.KummerPatchLength
import Ricci5.KummerBallBochner
import Ricci5.KummerConnected

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. A maximum of the squared length propagates through the resolution.
The source need not be smooth. The two solutions only need to satisfy
the equations on one common system of scale charts. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

private theorem scalar_descent {X : Type*} [TopologicalSpace X]
    {F : X → ℝ} {y : X} {χ : R → X} {p : R} {b : R → ℝ} {k : ℝ}
    (hχ : χ p = y) (hm : Filter.map χ (𝓝 p) = 𝓝 y) (hk : 0 < k)
    (he : ∀ᶠ x in 𝓝 p, b x = k * F (χ x)) (hc : ContinuousAt b p)
    (top : IsLocalMax b p → ∀ᶠ x in 𝓝 p, b x = b p) :
    ContinuousAt F y ∧ (IsLocalMax F y → ∀ᶠ z in 𝓝 y, F z = F y) := by
  have h0 : b p = k * F y := hχ ▸ he.self_of_nhds
  constructor
  · change Tendsto F (𝓝 y) (𝓝 (F y))
    rw [←hm,tendsto_map'_iff]
    have t := hc.tendsto.div_const k
    rw [h0,mul_div_cancel_left₀ _ hk.ne'] at t
    exact t.congr' (he.mono fun x e => by rw [e,mul_div_cancel_left₀ _ hk.ne']; rfl)
  · intro h
    have upper : ∀ᶠ x in 𝓝 p, F (χ x) ≤ F y :=
      eventually_map.mp (by rw [hm]; exact h)
    have m : IsLocalMax b p := (he.and upper).mono fun x hx =>
      hx.1.le.trans ((mul_le_mul_of_nonneg_left hx.2 hk.le).trans_eq h0.symm)
    rw [←hm,eventually_map]
    filter_upwards [top m,he] with x e hxe
    exact mul_left_cancel₀ hk.ne' (hxe.symm.trans (e.trans h0))

private theorem compact_constant {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (F : X → ℝ) (h : ∀ y, ContinuousAt F y ∧
      (IsLocalMax F y → ∀ᶠ z in 𝓝 y, F z = F y)) : ∀ x y, F x = F y := by
  have cont := continuous_iff_continuousAt.mpr fun y => (h y).1
  obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  have closed : IsClosed {y | F y = F p} := isClosed_eq cont continuous_const
  have op : IsOpen {y | F y = F p} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have m : IsLocalMax F y := Eventually.of_forall fun z => (top (mem_univ z)).trans_eq hy.symm
    exact ((h y).2 m).mono fun z hz => hz.trans hy
  have all : {y | F y = F p} = univ := IsClopen.eq_univ ⟨closed,op⟩ ⟨p,rfl⟩
  have eq (x : X) : F x = F p := show x ∈ {y | F y = F p} from all.symm ▸ mem_univ x
  exact fun x y => (eq x).trans (eq y).symm

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν δ : ℝ}
    {u v f : OneForm}

theorem ChartSolution.length_rigid (hu : ChartSolution P patch ν δ u f)
    (hv : ChartSolution P patch ν δ v f) (hd : 0 < δ) :
    ∀ x y, (Physical.length P.energy (u-v) x)^2 = (Physical.length P.energy (u-v) y)^2 := by
  apply compact_constant
  intro y
  let A := patch y
  obtain ⟨χ,atY,onto,he⟩ := (hu.valid y).length_map hd ν (u-v)
  have hk := sq_pos_of_pos (Real.rpow_pos_of_pos (hu.valid y).scale_pos ν)
  have near : ∀ᶠ x in 𝓝 A.center, x ∈ ball A.center δ := ball_mem_nhds _ hd
  refine scalar_descent atY onto hk he
    (hu.bochner hv y (mem_ball_self hd)).2.2.1.continuousAt ?_
  exact Bochner.strong_local_max (g:=A.metric P)
    (near.mono fun _ hx => (hu.valid y).regular (ball_subset_closedBall hx))
    (near.mono fun _ hx => (hu.bochner hv y hx).2.2.1)
    (near.mono fun _ hx => (hu.bochner hv y hx).2.2.2)

end Ricci5.Kummer.RealGeometry
