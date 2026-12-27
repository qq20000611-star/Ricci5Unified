import Ricci5.KummerTipwisePath
import Ricci5.KummerFlatGerm
import Ricci5.KummerTipPatchPoint
import Ricci5.KummerFramePoint
import Ricci5.KummerAreaDescent
import Ricci5.KummerJetGerm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The arbitrary one-form test in the frame law identifies the point
of the resolution. The two parameters coincide at that point, unless
the metric is already independent of both parameters on a neighborhood. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

open LocalMetric (partial_germ_eq)

theorem rough_metric_germ {g G : SecondOrder.MetricField} {x : E}
    (h : g =ᶠ[𝓝 x] G) (w : E → E) : roughOne g w x = roughOne G w x := by
  have grad (i j : I) : (fun z => gradOne g w z i j) =ᶠ[𝓝 x]
      fun z => gradOne G w z i j := by
    filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    simp only [gradOne,connOne,gamma_germ hz]
  funext j
  simp only [roughOne,nablaTensor,h.self_of_nhds,gamma_germ h,
    partial_germ_eq (grad _ _),(grad _ _).self_of_nhds]

theorem patch_point_pair {P : BackgroundScale} {A : SchauderPatch} {δ : ℝ}
    {y z : Resolved} (valid : A.valid P y δ) (hd : 0 < δ) (hz : PatchAt P A z) :
    tipAt z = tipAt y ∨ z ∈ exterior P.S := by
  obtain ⟨q,test,zone⟩ := patch_point_exists valid (mem_ball_self hd)
  have e := center_site_eq valid hd test
  subst q
  cases A with
  | cap b i a => exact Or.inl (Eq.trans hz (Eq.symm zone))
  | cone b i r a => exact Or.inl (Eq.trans hz (Eq.symm zone))
  | flat a => exact Or.inr hz

set_option maxHeartbeats 1600000 in
theorem tipwise_compatible {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ ν α : ℝ} {b : Tip → ℝ} (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (hits : ∀ t, b t ∈ closedBall (1:ℝ) (1/2))
    (reg : ∀ t y, ∀ x ∈ ball (p y).center δ,
      LocalMetric.RegularAt (areaPath P p (b t) y) x) :
    DriftCompatible P p ν α δ (tipwisePath P p b) := by
  intro w y x hx z T e
  obtain ⟨q,test,zone⟩ := patch_point_exists (valid y) hx
  have eq := frame_point_eq valid hd hx e test
  subst q
  have germ : areaPath P p (b (tipAt y)) z =ᶠ[𝓝 (p z).center] tipwisePath P p b z := by
    rcases patch_point_pair (valid y) hd zone with same | ext
    · rw [tipwisePath,same]
    · exact (exterior_area_germ valid hd le sm ext (hits (tipAt y))).trans
        (exterior_area_germ valid hd le sm ext (hits (tipAt z))).symm
  have d := area_compatible valid hd (reg (tipAt y)) w y x hx z T e
  unfold driftRows at d ⊢
  rw [rough_metric_germ germ] at d
  exact d

end Ricci5.Kummer.RealGeometry
