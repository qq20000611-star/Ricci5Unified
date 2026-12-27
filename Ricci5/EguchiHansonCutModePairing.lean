import Ricci5.EguchiHansonTestGraph

/-! The fixed-scale model commutator as a bounded map from Hölder
fields on one annulus. The norm loses R⁻², after integration. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

open Ricci5.PeriodMoments Ricci5.CapMoments
open scoped ENNReal
variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α W : ℝ}

def edgeSet (a R : ℝ) := distanceR a ⁻¹' Icc (R/2) R

theorem edge_volume (ha : 0<a) (hR : 0<R) :
    chartVol ha (edgeSet a R)≤ENNReal.ofReal (Real.pi^2*(2*R)^4) := by
  have m : MeasurableSet (edgeSet a R) := (distanceR_meas a) measurableSet_Icc
  rw [chartVol,Measure.map_apply (toOpen_meas ha) m]
  have b := radial_ball_bound a (R:=2*R) (by positivity)
  rw [←endVolume_eq ha le_rfl] at b
  apply le_trans _ b
  apply measure_mono_ae
  filter_upwards [ae_box ha] with y h
  intro g
  have t : distanceR a (toOpen ha y)≤R := g.2
  rw [distanceR_pull ha h] at t
  exact ⟨⟨ha.trans h.1,by linarith⟩,mem_univ _⟩

theorem localized (ha : 0<a) (hR : 0<R) {w : Fibre ha} {v : OpenChart → Columns}
    (e : v=ᵐ[chartVol ha] w) (i) :
    ⟪defect ha hR i,w⟫=∫ y in edgeSet a R, ⟪dualResidue a R i y,v y⟫ ∂chartVol ha := by
  rw [L2.inner_def,← integral_congr_ae (show (fun y => ⟪dualResidue a R i y,v y⟫)=ᵐ[chartVol ha]
    (fun y => ⟪defect ha hR i y,w y⟫) from by
      filter_upwards [defect_rep ha hR i,e] with y d f
      rw [d,f])]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [dualResidue,cutResidue,off hR (show distanceR a y∉Icc (R/2) R from hy),
    zero_smul,smul_zero,inner_zero_left]

theorem edge_holder : ∃ K : ℝ, 0≤K ∧ ∀ {a R : ℝ} (ha : 0<a) (hR : 0<R)
    (w : P → Fibre ha) (v : P → OpenChart → Columns),
    0≤W → (∀ x∈S, v x=ᵐ[chartVol ha] w x) →
    (∀ᵐ y ∂(chartVol ha).restrict (edgeSet a R), BoxBound S α (fun x => v x y) W) →
    BoxBound S α (fun x => testMap (defect ha hR) (w x)) (K*W/R^2) := by
  obtain ⟨C,c,q⟩ := dual_uniform
  refine ⟨32*Real.pi^2*C,by positivity,?_⟩
  intro a R ha hR w v hw re b
  have vol := edge_volume ha hR
  have fin := ne_of_lt (vol.trans_lt ENNReal.ofReal_lt_top)
  have real := ENNReal.toReal_mono ENNReal.ofReal_ne_top vol
  rw [ENNReal.toReal_ofReal (by positivity)] at real
  have eq (i : Fin 3) : BoxBound S α
      (fun x => ∫ y in edgeSet a R, ⟪dualResidue a R i y,v x y⟫ ∂chartVol ha)
      (32*Real.pi^2*C*W/R^2) := by
    have u : ∀ᵐ y ∂(chartVol ha).restrict (edgeSet a R),
        BoxBound S α (fun _ => dualResidue a R i y) (C/R^6) := by
      apply ae_of_all
      intro y
      exact ⟨fun _ _ => q a R ha hR i y,fun x _ z _ => by
        rw [sub_self,norm_zero]
        positivity⟩
    apply (BoxBound.shell_pairing (q:=fun _ => dualResidue a R i) fin
      (by positivity : 0≤C/R^6) hw (fun _ _ =>
        ((Lp.memLp _).ae_eq (defect_rep ha hR i).symm).aestronglyMeasurable.restrict)
      (fun x hx => ((Lp.memLp _).ae_eq (re x hx).symm).aestronglyMeasurable.restrict) u b).mono
    apply (mul_le_mul_of_nonneg_left real (by positivity : 0≤2*(C/R^6)*W)).trans_eq
    field_simp
    <;> ring
  constructor
  · intro x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [testMap_apply,localized ha hR (re x hx)]
    exact (eq i).size x hx
  · intro x hx y hy
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply,testMap_apply,testMap_apply,localized ha hR (re x hx),localized ha hR (re y hy)]
    exact (eq i).diff x hx y hy

end ShellTests

end Ricci5.EguchiHanson.Link
