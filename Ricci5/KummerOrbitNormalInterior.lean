import Ricci5.KummerOrbitNormalSystem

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
local instance instNormalInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open QuatCalc
variable {d D B ε : ℝ}

theorem normal_symbol_zero {W : ChartTriple} {U : Two} (h : WedgeNormal W U) :
    coupledSymbol W 0 (fun _ => U) = 0 := by
  funext j
  rw [coupledSymbol_apply]
  simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,smul_zero]
  funext k
  exact (cross_commute U (W k)).trans (h k)

theorem normal_interior (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ι : Type} (z : ι → ScalePatch d D B ε)
      (V : ι → C2 → Two) (δ : ι → ℝ), (∀ i, 0 < δ i) →
      (∀ i, ContDiffOn ℝ ∞ (V i) modeBall ∧ ∀ x ∈ modeBall,
        extDeriv (V i) x = 0 ∧ WedgeNormal ((z i).exactFrame x) (V i x)) →
      (∀ r ∈ Ioo (0:ℝ) (1/2), ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
        (∫ x in closedBall (0:C2) r, ‖V i x‖^2 ∂windowHaar) ≤ C*(δ i)^2) →
      ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ V r n := by
  obtain ⟨ε,ep,ps,ss⟩ := normal_system hd hD B
  refine ⟨ε,ep,?_⟩
  intro ι z V δ dp reg seed r hr n
  let Y : ι → C2 → ChartTriple := fun i x _ => V i x
  have sm (i) (x) (hx : x ∈ modeBall) := (reg i).1.contDiffAt (isOpen_ball.mem_nhds hx)
  have cl (i) : RowsClosed (Y i) := fun _ x hx =>
    ⟨sm i x hx,((reg i).2 x hx).1,fderiv_const_apply _⟩
  have sys := ss z (removeWeight δ Y) (removeWeight_closed δ cl)
  have base : UniformMass (removeWeight δ Y) 0 := by
    intro a ha
    obtain ⟨C,cp,hC⟩ := seed a ha
    refine ⟨C,cp,?_⟩
    intro i l _ hl
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have nv (x) : ‖Y i x‖ = ‖V i x‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
      (norm_le_pi_norm (Y i x) 0)
    simp only [jetList,massOf,Pi.one_apply,one_pow,one_mul,removeWeight,Pi.smul_apply,
      norm_smul,norm_inv,mul_pow,inv_pow,Real.norm_eq_abs,abs_of_pos (dp i),nv]
    rw [integral_const_mul,inv_mul_le_iff₀ (pow_pos (dp i) 2),mul_comm]
    exact hC i
  let f := fun i => applyTriple (z i).normalSymbol (removeWeight δ Y i)
  have src (k : ℕ) : UniformMass f k := by
    intro a ha
    refine ⟨0,le_rfl,?_⟩
    intro i l _ _
    have eq : EqOn (f i) 0 modeBall := by
      intro x hx
      change (z i).normalSymbol x ((δ i)⁻¹ • Y i x) = 0
      rw [map_smul,show (z i).normalSymbol x (Y i x) = 0 from
        normal_symbol_zero ((reg i).2 x hx).2,smul_zero]
    have zero (x) (hx : x ∈ closedBall (0:C2) a) : jetList l (f i) x = 0 := by
      rw [(jet_germ l (eq.eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (closedBall_subset_ball ha.2 hx)))).self_of_nhds,jet_zero]
      rfl
    unfold massOf
    apply le_of_eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [zero x hx]
  have m := sys.linear base (src (n+1+4)) ((ps _).reindex z)
  have b := m.embed (fun i x hx => ((sys.closed i).reg x hx).contDiffWithinAt)
  apply weighted_interior dp sm _ hr
  intro a ha
  obtain ⟨C,cp,hC⟩ := b a ha
  refine ⟨C,cp,?_⟩
  intro i l sh le x hx
  let L : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj 0
  change ‖jetList l (L ∘ removeWeight δ Y i) x‖^2 ≤ C
  rw [jet_linear l L ((sys.closed i).reg x (closedBall_subset_ball ha.2 hx))]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ 0) 2).trans (hC i l sh le x hx)

end Ricci5.Kummer.Forms.IndependentMarking
