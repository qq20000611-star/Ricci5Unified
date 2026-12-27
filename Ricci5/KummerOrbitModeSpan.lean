import Ricci5.KummerOrbitModeSlice

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instModeSpanTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} {M : IndependentMarking}
  {U V : Resolved → Two} {B : WedgeTest}

theorem ClosedProbe.collar (h : M.ClosedProbe B) : M.collarAtlas.ClosedProbe B :=
  ⟨⟨h.1.smooth,fun F G hf hg => h.1.natural F G (collar_active hf) (collar_active hg)⟩,h.2⟩

theorem ModeSlice.error_probe (s : ModeSlice P R) (b : Tip) (h : s.M.ClosedProbe B) :
    s.M.vanishingPair (s.error b) (s.M.atFrame B) := by
  have i : s.M.representsPair (s.M.comparisonField b) (s.M.atFrame B)
      ((-1/2) * ∫ z, restrictionDensity B b false z) := by
    unfold representsPair
    rw [comparison_regular_pair h.1]
    exact (comparison_dual (s.shell b) h.collar).symm
  have j := s.pair_rep s b (s.data.probe_local h.1) h.stokes (h.seed_dual b)
  simpa only [sub_self] using! i.sub_left j.symm

/-- All finite linear combinations, in particular all iterated parameter
differences, on the fixed atlas. -/
def modeErrorSpan (P : BackgroundScale) (R : ℝ) : Submodule ℝ (Resolved → Two) :=
  Submodule.span ℝ {U | ∃ (s : ModeSlice P R) (b : Tip), U = s.error b}

theorem ModeSlice.error_mem (s : ModeSlice P R) (b : Tip) : s.error b ∈ modeErrorSpan P R :=
  Submodule.subset_span ⟨s,b,rfl⟩

theorem vanishingPair.span (h : U ∈ modeErrorSpan P R)
    (k : ∀ (s : ModeSlice P R) (b : Tip), M.vanishingPair (s.error b) V) :
    M.vanishingPair U V := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s,b,rfl⟩ := hy
    exact k s b
  | zero =>
    have e : M.modePairing 0 V = 0 := by
      funext x
      simp [modePairing,framePair,formPfCross,formPf,pf]
    unfold vanishingPair
    rw [e]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | add y z _ _ hy hz =>
    have i : M.representsPair y V 0 := hy
    have j : M.representsPair z V 0 := hz
    simpa only [add_zero] using! i.add_left j
  | smul a y _ hy =>
    have e : M.modePairing (a • y) V = fun x => a * M.modePairing y V x :=
      funext fun _ => framePair_smul _ _ _ _
    unfold vanishingPair
    rw [e]
    exact ⟨hy.1.const_mul _,by rw [integral_const_mul,hy.2,mul_zero]⟩

theorem ModeSlice.span_null (s : ModeSlice P R) (h : U ∈ modeErrorSpan P R)
    (k : V ∈ modeErrorSpan P R) : s.M.vanishingPair U V := by
  apply vanishingPair.span h
  intro t b
  apply representsPair.symm (r:=0)
  apply vanishingPair.span k
  intro w c
  exact representsPair.change_atlas (w.same_atlas s) (r:=0) (w.mixed_null t c b)

theorem ModeSlice.span_probe (s : ModeSlice P R) (h : U ∈ modeErrorSpan P R)
    (cl : s.M.ClosedProbe B) : s.M.vanishingPair U (s.M.atFrame B) := by
  apply vanishingPair.span h
  intro t b
  rw [atFrame_change (s.same_atlas t)]
  exact representsPair.change_atlas (t.same_atlas s) (r:=0)
    (t.error_probe b (cl.change_atlas (s.same_atlas t)))

def ModeSlice.energy (s : ModeSlice P R) (U : Resolved → Two) (y : Resolved) :=
  s.M.formEnergy (s.M.atlas.frame y) (U y)

theorem ModeSlice.energy_of_pairs (s : ModeSlice P R)
    (sq : Integrable (s.M.modePairing U U) flatMeasure)
    (pr : ∀ V, s.M.ClosedProbe V → Integrable (s.M.modePairing U (s.M.atFrame V)) flatMeasure) :
    AEStronglyMeasurable (s.energy U) flatMeasure := by
  let v := fun y => let F := s.M.atlas.frame y; s.M.pairRows F.index F.parameter.val (U y)
  have vm (j) : AEStronglyMeasurable (fun y => v y j) flatMeasure := by
    have cl : s.M.ClosedProbe (s.M.markedTest (component j)) :=
      ⟨s.M.marked_regular rfl,fun F => congrFun (s.M.smooth_closed _ _).2 _⟩
    exact (pr _ cl).aestronglyMeasurable
  have cm (i) : AEStronglyMeasurable (fun y => ((s.M.wedgeDensity y)⁻¹ *ᵥ v y) i) flatMeasure := by
    have l (j) := (s.M.wedgeDensity_inv_smooth s.realises i j).continuous.aestronglyMeasurable.mul (vm j)
    simp only [mulVec,dotProduct,Fin.sum_univ_three]
    exact ((l 0).add (l 1)).add (l 2)
  have sm : AEStronglyMeasurable (fun y => ((s.M.wedgeDensity y)⁻¹ *ᵥ v y) ⬝ᵥ v y) flatMeasure := by
    have l (j) := (cm j).mul (vm j)
    simp only [dotProduct,Fin.sum_univ_three]
    exact ((l 0).add (l 1)).add (l 2)
  exact (aestronglyMeasurable_const (b:=(2:ℝ)) |>.mul sm).sub
    sq.aestronglyMeasurable


theorem ModeSlice.energy_measurable (s : ModeSlice P R) (h : U ∈ modeErrorSpan P R) :
    AEStronglyMeasurable (s.energy U) flatMeasure :=
  s.energy_of_pairs (s.span_null h h).1 (fun _ cl => (s.span_probe h cl).1)

def ModeSlice.rows (s : ModeSlice P R) (U : Resolved → Two) (y : Resolved) : Period :=
  let F := s.M.atlas.frame y
  fun j => framePair F (U y) (s.M.limitTriple s.A s.seq F j)

theorem ModeSlice.energy_nonneg (s : ModeSlice P R) (U : Resolved → Two) (y : Resolved) :
    0 ≤ s.energy U y := formEnergy_nonneg s.realises (s.M.atlas.frame_active y) _

theorem ModeSlice.integrated_coercive (s : ModeSlice P R)
    {r : ℝ} (k : s.M.representsPair U U r)
    (me : AEStronglyMeasurable (s.energy U) flatMeasure)
    {f : Resolved → ℝ} (i : Integrable f flatMeasure)
    (bd : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows U y) ≤ f y) :
    Integrable (s.energy U) flatMeasure ∧
      7 * (∫ y, s.energy U y ∂flatMeasure) ≤ 64 * (∫ y, f y ∂flatMeasure) - 8*r := by
  have d := (i.const_mul 64).sub (k.1.const_mul 8)
  have e : ∀ᵐ y ∂flatMeasure, 7 * s.energy U y ≤
      64 * f y - 8 * s.M.modePairing U U y := by
    filter_upwards [bd] with y hy
    apply le_sub_iff_add_le.mpr
    exact (s.sol.form_coercive s.pos s.realises s.det s.normed s.small y (U y)).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  have j : Integrable (fun y => 7 * s.energy U y) flatMeasure := by
    apply d.mono' (aestronglyMeasurable_const.mul me)
    filter_upwards [e] with y hy
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (by norm_num) (s.energy_nonneg U y))]
    exact hy
  have a := integral_mono_ae j d e
  rw [integral_sub' (i.const_mul 64) (k.1.const_mul 8)] at a
  simp only [integral_const_mul,k.2] at a
  exact ⟨by simpa [←mul_assoc] using j.const_mul (7:ℝ)⁻¹,a⟩

/-- Coercivity on the common span with the metric frozen at any parameter.
No a priori integrability of the field is needed. -/
theorem ModeSlice.span_estimate (s : ModeSlice P R) (h : U ∈ modeErrorSpan P R)
    {f : Resolved → ℝ} (i : Integrable f flatMeasure)
    (bd : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows U y) ≤ f y) :
    Integrable (s.energy U) flatMeasure ∧
      7 * (∫ y, s.energy U y ∂flatMeasure) ≤ 64 * ∫ y, f y ∂flatMeasure := by
  simpa only [mul_zero,sub_zero] using
    s.integrated_coercive (r:=0) (s.span_null h h) (s.energy_measurable h) i bd

end Ricci5.Kummer.Forms.IndependentMarking
