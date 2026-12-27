import Ricci5.KummerCliffFibre

/-! # Two spatial derivatives for the induced entries and the fixed-angle mixed entries -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}

open Kummer.Residual (up shear)

theorem vertical_smooth (s₀ : Solution L l) (m : (t,eu x) ∈ region L A) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => HeatGauge.field (law s₀ A).m t y i.succ j.succ) x := by
  have k := ((Epoch.coeff s₀ m i.succ j.succ).smooth.self_of_nhdsWithin
    ((Epoch.interior L A).slabSet m)).space
  change ContDiffAt ℝ 2 (AtlasHeat.slice _ t) (eu x) at k
  apply (k.comp x eu.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [nearby_at m] with y n
  rw [actual s₀ n,physical_vertical]
  rfl

def cross (A : Site) (w : Spin) (i : Fin 4) (p : Epoch.BundlePoint) :=
  Epoch.metric (plate patch A.index) p (frame.e i.succ)
    (frame.e 0 + up (- (plate patch A.index).lift p.1 w))

theorem cross_smooth (s₀ : Solution L l) (m : z ∈ region L A) (w : Spin) (i : Fin 4) :
    ContDiffAt ℝ ∞ (cross A w i) (Epoch.bundle s₀ A z) := by
  have d := (Epoch.ready s₀ m).sound.regular.2
  have u := (d.comp (Epoch.bundle s₀ A z) (f:=Prod.fst) contDiffAt_fst).clm_apply
    (contDiffAt_const (c:=w))
  have a := (up (X:=C2)).contDiff.contDiffAt.comp _ u.neg
  exact ((Epoch.metric_smooth s₀ m).clm_apply contDiffAt_const).clm_apply
    (contDiffAt_const.add a)

theorem cross_value (s₀ : Solution L l) (m : (t,eu x) ∈ region L A) (i : Fin 4) :
    HeatGauge.field (law s₀ A).m t x i.succ 0 =
    cross A (Epoch.line s₀ (t,eu x)).slope i (Epoch.bundle s₀ A (t,eu x)) := by
  have h : (input s₀ A (t,eu x)).shift.β =
      -(plate patch A.index).lift (Epoch.bundle s₀ A (t,eu x)).1
        (Epoch.line s₀ (t,eu x)).slope :=
    Pencil.Sheet.shear_val _ _ _
  have u (b : C2) : shear b (frame.e i.succ) = frame.e i.succ := by
    rw [canonical_side]
    exact Residual.shear_up b _
  rw [actual s₀ m,physical,Epoch.value_eq,u,Residual.shear_apply,h,
    show Residual.q (frame.e 0) = 1 from rfl,one_smul]
  rfl

theorem mixed_smooth (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) (i : Fin 4) :
    ContDiffAt ℝ 2 (fun y => lifted s₀ t (insertSlice L.z y) i.succ 0) 0 := by
  let w := (Epoch.line s₀ (atCap L t)).slope
  have m := near_central d
  have c := Epoch.regular s₀ m (cross_smooth s₀ m w i)
  have k := (c.smooth.self_of_nhdsWithin ((Epoch.interior L _).slabSet m)).space
  change ContDiffAt ℝ 2 (AtlasHeat.slice _ t) (eu (insertSlice L.z 0)) at k
  apply ((k.comp _ eu.contDiff.contDiffAt).comp 0
    (insertSlice_smooth L.z).contDiffAt).congr_of_eventuallyEq
  filter_upwards [(insertSlice_smooth L.z).continuous.continuousAt.eventually
    (nearby_at (x:=insertSlice L.z 0) m)] with y n
  rw [lifted,cross_value s₀ n,profile]
  rfl

theorem regular_slice (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) :
    Intrinsic.Tangential (lifted s₀ t) L.z 0 :=
  ⟨fun i j => vertical_smooth s₀ (near_central d) i j,mixed_smooth s₀ d⟩

end Ricci5.Cliff
