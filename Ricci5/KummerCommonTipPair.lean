import Ricci5.KummerTipwiseDescent
import Ricci5.KummerAreaVectorChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A pair of interior readings linked by a coordinate Jacobian
tests covectors at the same point. The charts can use a single tip
parameter at that point, including when one chart is flat. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight


theorem patch_area_at_point {P : BackgroundScale} {A : SchauderPatch}
    {δ : ℝ} {y q : Resolved} (va : A.valid P y δ) (hd : 0 < δ)
    (zone : PatchAt P A q) (b : Tip → ℝ) :
    areaMatrix P (capScaleChange P (b (tipAt y))) A =
      areaMatrix P (capScaleChange P (b (tipAt q))) A := by
  obtain ⟨r,test,center⟩ := patch_point_exists va (mem_ball_self hd)
  have eq := center_site_eq va hd test
  subst r
  cases A with
  | cap t i a =>
    have e : tipAt y = tipAt q := Eq.trans center (Eq.symm zone)
    rw [e]
  | cone t i r a =>
    have e : tipAt y = tipAt q := Eq.trans center (Eq.symm zone)
    rw [e]
  | flat a => rfl

set_option maxHeartbeats 1500000 in
theorem common_tip_of_pair {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ : ℝ} {y z : Resolved} {x : E} {F : E → E}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (hx : x ∈ ball (p y).center δ) (hy : F x ∈ ball (p z).center δ)
    (df : DifferentiableAt ℝ F x)
    (pair : ∀ f v, (p y).read P 1 f x ⬝ᵥ v =
      (p z).read P 1 f (F x) ⬝ᵥ fderiv ℝ F x v) :
    ∃ t : Tip, ∀ b : Tip → ℝ, tipwisePath P p b y = areaPath P p (b t) y ∧
      tipwisePath P p b z = areaPath P p (b t) z := by
  classical
  obtain ⟨q,test,zone⟩ := patch_point_exists (valid y) hx
  obtain ⟨r,test',zone'⟩ := patch_point_exists (valid z) hy
  have eq : q = r := by
    have reg : LocalMetric.RegularAt (areaPath P p 1 y) x := by
      rw [areaPath_one]
      exact (valid y).regular (ball_subset_closedBall hx)
    obtain ⟨s⟩ := area_site (capScaleChange_S P 1) (valid y) hx reg.positive
    obtain ⟨f,hf⟩ := s.read_nonzero
    by_contra ne
    let g : OneForm := fun w => if w = q then f w else 0
    have gz := test' g 0 (by simp [g,Ne.symm ne])
    have hz : (p z).read P 1 0 = 0 := (patchReadLinear P (p z) 1).map_zero
    apply hf
    rw [test f g (by simp [g]),form_of_pair df (pair g),gz,hz,Pi.zero_apply,Matrix.mulVec_zero]
  subst r
  exact ⟨tipAt q,fun b => ⟨patch_area_at_point (valid y) hd zone b,
    patch_area_at_point (valid z) hd zone' b⟩⟩

end Ricci5.Kummer.RealGeometry
