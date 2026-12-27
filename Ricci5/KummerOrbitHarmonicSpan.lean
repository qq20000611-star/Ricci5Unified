import Ricci5.KummerOrbitModeWindow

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
local instance instHarmonicSpanTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} {M : IndependentMarking}
    {U V : Resolved → Two} {a : Tip}

def harmonicSpan (P : BackgroundScale) (R : ℝ) (a : Tip) : Submodule ℝ (Resolved → Two) :=
  Submodule.span ℝ {U | ∃ s t : ModeSlice P R, U = s.harmonic a - t.harmonic a}

theorem ModeSlice.harmonic_mem (s t : ModeSlice P R) (a : Tip) :
    s.harmonic a - t.harmonic a ∈ harmonicSpan P R a :=
  Submodule.subset_span ⟨s,t,rfl⟩

theorem vanishingPair.harmonic_span (h : U ∈ harmonicSpan P R a)
    (k : ∀ s t : ModeSlice P R, M.vanishingPair (s.harmonic a - t.harmonic a) V) :
    M.vanishingPair U V := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s,t,rfl⟩ := hy
    exact k s t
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

theorem ModeSlice.harmonic_span_null (s : ModeSlice P R)
    (hu : U ∈ harmonicSpan P R a) (hv : V ∈ harmonicSpan P R a) :
    s.M.representsPair U V 0 := by
  apply vanishingPair.harmonic_span hu
  intro t w
  apply representsPair.symm (r:=0)
  apply vanishingPair.harmonic_span hv
  intro x y
  have h (u v : ModeSlice P R) : s.M.representsPair (u.harmonic a) (v.harmonic a) (-1/2) :=
    (u.harmonic_pair v a).change_atlas (u.same_atlas s)
  simpa only [sub_self] using! ((h t x).sub_left (h w x)).symm.sub_left
    ((h t y).sub_left (h w y)).symm

theorem ModeSlice.harmonic_span_probe (s : ModeSlice P R)
    (hu : U ∈ harmonicSpan P R a) {B : WedgeTest} (cl : s.M.ClosedProbe B) :
    s.M.vanishingPair U (s.M.atFrame B) := by
  apply vanishingPair.harmonic_span hu
  intro t w
  have h (v : ModeSlice P R) : s.M.representsPair (v.harmonic a) (s.M.atFrame B)
      ((-1/2) * ∫ z, restrictionDensity B a false z) := by
    rw [atFrame_change (s.same_atlas v)]
    exact (v.data.exceptional_dual v.sol v.realises v.det a B
      (cl.change_atlas (s.same_atlas v))).2.change_atlas (v.same_atlas s)
  simpa only [sub_self] using! (h t).sub_left (h w)

theorem ModeSlice.harmonic_span_estimate (s : ModeSlice P R)
    (hu : U ∈ harmonicSpan P R a) {f : Resolved → ℝ}
    (i : Integrable f flatMeasure)
    (bd : ∀ᵐ y ∂flatMeasure, rowSquare (s.rows U y) ≤ f y) :
    Integrable (s.energy U) flatMeasure ∧
      7 * (∫ y, s.energy U y ∂flatMeasure) ≤ 64 * ∫ y, f y ∂flatMeasure := by
  have k := s.harmonic_span_null hu hu
  have m := s.energy_of_pairs k.1 (fun _ cl => (s.harmonic_span_probe hu cl).1)
  simpa only [mul_zero,sub_zero] using s.integrated_coercive k m i bd

variable {b : ModeSite} {X Y : b.formsL2}

theorem ModeSite.stores.change (h : b.stores M U X) {N : IndependentMarking}
    (e : M.atlas = N.atlas) : b.stores N U X := by
  unfold stores
  rw [b.read_same e.symm]
  exact h

theorem ModeSite.stores.add (h : b.stores M U X) (g : b.stores M V Y) :
    b.stores M (U+V) (X+Y) := by
  filter_upwards [h,g,Lp.coeFn_add X Y] with y i j k
  rw [k,Pi.add_apply,i,j]
  simp only [read,zoomField,Pi.add_apply,map_add]

theorem ModeSite.stores.sub (h : b.stores M U X) (g : b.stores M V Y) :
    b.stores M (U-V) (X-Y) := by
  filter_upwards [h,g,Lp.coeFn_sub X Y] with y i j k
  rw [k,Pi.sub_apply,i,j]
  simp only [read,zoomField,Pi.sub_apply,map_sub]

theorem ModeSite.stores.smul (h : b.stores M U X) (r : ℝ) :
    b.stores M (r • U) (r • X) := by
  filter_upwards [h,Lp.coeFn_smul r X] with y i k
  rw [k,Pi.smul_apply,i]
  simp only [read,zoomField,Pi.smul_apply,map_smul]

end Ricci5.Kummer.Forms.IndependentMarking
