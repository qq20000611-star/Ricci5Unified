import Ricci5.KummerOrbitExceptionalSite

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

variable (s t : ModeSite) {y : Resolved}

def ModeSite.frame (hy : y ∈ s.region) : SurfaceFrame y := by
  let p : s.i.domain := ⟨s.i.chart y,s.i.chart_target ▸ s.i.chart.map_source hy.1⟩
  exact ⟨s.i,p,(s.i.chart_symm_param p).symm.trans (s.i.chart.left_inv hy.1)⟩

def ModeSite.stretch : C2 ≃L[ℝ] C2 :=
  ContinuousLinearEquiv.equivOfInverse (normalizedStretch s.r s.t)
    (Real.sqrt (s.r*s.t) • stretchMap s.r⁻¹ s.t⁻¹)
    (fun v => by
      have pos := Real.sqrt_pos.mpr (mul_pos s.hr s.ht)
      simp only [normalizedStretch,_root_.smul_apply,map_smul,inv_smul_smul₀ pos.ne']
      exact Prod.ext (inv_smul_smul₀ s.hr.ne' v.1) (inv_smul_smul₀ s.ht.ne' v.2))
    (fun v => by
      have pos := Real.sqrt_pos.mpr (mul_pos s.hr s.ht)
      simp only [normalizedStretch,_root_.smul_apply,map_smul,smul_inv_smul₀ pos.ne']
      exact Prod.ext (smul_inv_smul₀ s.hr.ne' v.1) (smul_inv_smul₀ s.ht.ne' v.2))

def ModeSite.basis (hy : y ∈ s.region) : C2 ≃L[ℝ] RTangent y :=
  s.stretch.trans (realFrame (s.frame hy)).symm

def ModeSite.matrix (y : Resolved) : C2 →L[ℝ] C2 :=
  t.stretch.symm.toContinuousLinearMap.comp
    ((fderiv ℝ (t.i.chart ∘ s.i.chart.symm) (s.i.chart y)).comp s.stretch.toContinuousLinearMap)

theorem ModeSite.matrix_apply (hs : y ∈ s.region) (ht : y ∈ t.region) (v : C2) :
    s.matrix t y v = (t.basis ht).symm (s.basis hs v) := by
  have e := realFrame_transition (s.frame hs) (t.frame ht) (s.basis hs v)
  have a : realFrame (s.frame hs) (s.basis hs v) = s.stretch v :=
    (realFrame _).apply_symm_apply _
  rw [a] at e
  exact congrArg t.stretch.symm e.symm

theorem ModeSite.matrix_continuous (hs : y ∈ s.region) (ht : y ∈ t.region) :
    ContinuousAt (s.matrix t) y := by
  have h : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (t.i.chart ∘ s.i.chart.symm) (s.i.chart y) :=
    (chart_change_hol (s.frame hs) (t.frame ht)).restrict_scalars ℝ
  have d := (h.fderiv_right (m:=1) (by simp)).continuousAt.comp
    (s.i.chart.continuousAt hs.1)
  exact continuousAt_const.clm_comp (d.clm_comp continuousAt_const)

def ModeSite.read (M : IndependentMarking) (X : Resolved → Two) (x : C2) :=
  M.zoomField s.i s.o s.r s.t X x

theorem ModeSite.read_apply (M : IndependentMarking) (X : Resolved → Two)
    (hy : y ∈ s.region) (v w : C2) :
    s.read M X (s.coord y) ![v,w] =
      X y ![realFrame (M.atlas.frame y) (s.basis hy v),realFrame (M.atlas.frame y) (s.basis hy w)] := by
  unfold read zoomField zoomPull
  rw [coord,s.zoom_back,s.i.chart.left_inv hy.1,ContinuousLinearMap.comp_apply,
    stretch_form s.hr s.ht]
  have a (z) : realFrame (M.atlas.frame y) (s.basis hy z) =
      fderiv ℝ ((M.atlas.frame y).chart ∘ s.i.chart.symm) (s.i.chart y)
        (normalizedStretch s.r s.t z) := by
    rw [realFrame_transition (s.frame hy) (M.atlas.frame y),
      show realFrame (s.frame hy) (s.basis hy z) = s.stretch z from
        (realFrame _).apply_symm_apply _]
    rfl
  rw [a,a]
  exact framePull_apply (M:=M) (s.frame hy) (X y) _ _

theorem ModeSite.read_change (M : IndependentMarking) (X : Resolved → Two)
    (hs : y ∈ s.region) (ht : y ∈ t.region) (v w : C2) :
    s.read M X (s.coord y) ![v,w] =
    t.read M X (t.coord y) ![s.matrix t y v,s.matrix t y w] := by
  rw [s.read_apply M X hs,t.read_apply M X ht,s.matrix_apply t hs ht,s.matrix_apply t hs ht,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

end Ricci5.Kummer.Forms.IndependentMarking
