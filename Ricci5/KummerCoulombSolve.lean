import Ricci5.KummerCoulombHilbert

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Distributional Coulomb gauge for the same global L² one-form. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open scoped RealInnerProductSpace

def WeakCoulomb (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector) : Prop :=
  ∀ r : Probe, Integrable (fluxTest M.atlas r.val (M.dualFlux g a)) flatMeasure ∧
    (∫ y, fluxTest M.atlas r.val (M.dualFlux g a) y ∂flatMeasure) = 0

theorem weakForm_flux (M : IndependentMarking) (g : GaugeMetric) {S : Finset Probe}
    (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe) (y : Resolved) :
    fluxTest M.atlas r.val (M.dualFlux g (weakForm M.atlas w)) y =
      ∑ j : ↥S, w j y * M.gaugeB g r j.val y := by
  change scalarDifferential M.atlas r.val y (M.dualFlux g (weakForm M.atlas w) y) = _
  rw [M.gauge_symm]
  simp only [weakForm,_root_.sum_apply,smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t => w j y * t) (M.gauge_symm g _ _ y)

theorem coulomb_solve (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
      M.WeakEquation u (weakForm M.atlas w) ∧ M.WeakCoulomb g (weakForm M.atlas w) := by
  obtain ⟨S,b,hb⟩ := M.joint_lift h g gap hu hm
  let w (j : ↥S) := -b j
  have joint (r : scalarClass) (f : rowClass) :
      sourceLinear hu f = -∑ j : ↥S, ∫ y, w j y * (M.jointLinear h g j.val (r,f)) y ∂flatMeasure := by
    rw [←hb (r,f),PiLp.inner_apply,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have e := (probe_inner (-b j) (M.jointLinear h g j.val (r,f))).2
    rw [inner_neg_left] at e
    exact neg_eq_iff_eq_neg.mp e
  refine ⟨S,w,WeakPaired.toEquation ?_,?_⟩
  · intro f hf
    let v : rowClass := ⟨f,hf⟩
    have e := joint 0 v
    have eq (j : ↥S) : M.jointLinear h g j.val (0,v) = M.probeLinear j.val v := by
      change M.gaugeLinear h g j.val 0 + M.probeLinear j.val v = _
      rw [map_zero,zero_add]
    simp only [eq] at e
    exact ⟨fun j => (probe_inner (w j) (M.probeLinear j.val v)).1,e⟩
  · intro r
    let v : scalarClass := ⟨r.val,r.property⟩
    have e := joint v 0
    have eq (j : ↥S) : M.jointLinear h g j.val (v,0) = M.gaugeLinear h g j.val v := by
      change M.gaugeLinear h g j.val v + M.probeLinear j.val 0 = _
      rw [map_zero,add_zero]
    simp only [eq,map_zero] at e
    have hi (j : ↥S) : Integrable (fun y => w j y * M.gaugeB g r j.val y) flatMeasure :=
      (probe_inner (w j) (M.gaugeLinear h g j.val v)).1
    rw [show fluxTest M.atlas r.val (M.dualFlux g (weakForm M.atlas w)) =
      fun y => ∑ j : ↥S, w j y * M.gaugeB g r j.val y from funext (M.weakForm_flux g w r)]
    refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact neg_eq_zero.mp e.symm

theorem coulomb_range_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) :
    (∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
      M.WeakEquation u (weakForm M.atlas w) ∧ M.WeakCoulomb g (weakForm M.atlas w)) ↔
        moment u = 0 :=
  ⟨fun ⟨_,_,e,_⟩ => e.zero_moment,M.coulomb_solve h g gap hu⟩

end Ricci5.Kummer.Forms.IndependentMarking
