import Ricci5.KummerFlatPresentation
import Ricci5.KummerCoreBall

/-! Intrinsic balls of the flat quotient in the original length unit. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FlatHyperKahler
open Forms.IndependentMarking Hopf MeasureTheory
variable (H : FlatHyperKahler V)
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Points represented by displacements of length at most r from this
half-period in the original covering Euclidean space. -/
def tipBall (b : Tip) (r : ℝ) : Set FlatQuotient :=
  {p | ∃ v : V, ‖v‖ ≤ r ∧ quotientPoint (halfPeriod b + H.wrapV L v) = p}

def injectivityCut := (H.periodMap L).lengthUnit * @coreRadius (H.periodMap L).shape

theorem cut_pos : 0 < H.injectivityCut L :=
  mul_pos (H.periodMap L).lengthUnit_pos (@coreRadius_pos (H.periodMap L).shape)

theorem displacement (b : Tip) (z : Source) :
    let A := H.periodMap L
    letI := A.shape
    quotientPoint (halfPeriod b + H.wrapV L (A.lengthUnit • H.axes z)) = flatPoint b z ∧
    ‖A.lengthUnit • H.axes z‖^2 = A.lengthUnit^2 * mass z := by
  intro A
  let := A.shape
  constructor
  · change quotientPoint (halfPeriod b + A.projection (H.axes.symm (A.lengthUnit • H.axes z))) = _
    rw [map_smul,H.axes.symm_apply_apply,A.project_from_units]
    rfl
  · rw [norm_smul,Real.norm_of_nonneg A.lengthUnit_pos.le,mul_pow,H.axes_norm]

theorem mem_tipBall (b : Tip) (p : FlatQuotient) {r : ℝ} (hr : 0 ≤ r)
    (hs : r < H.injectivityCut L) :
    let A := H.periodMap L
    letI := A.shape
    p ∈ H.tipBall L b r ↔ radius b p < gateRadius ∧
      A.lengthUnit^2 * denominator b p ≤ r^2 := by
  intro A
  let := A.shape
  constructor
  · rintro ⟨v,hv,rfl⟩
    let z := A.lengthUnit⁻¹ • H.axes.symm v
    have eq : A.lengthUnit • H.axes z = v := by
      unfold z
      rw [map_smul,H.axes.apply_symm_apply,smul_inv_smul₀ A.lengthUnit_pos.ne']
    obtain ⟨e,m⟩ := H.displacement L b z
    rw [eq] at e m
    have lt : mass z < coreRadius^2 := by
      apply (mul_lt_mul_iff_right₀ (pow_pos A.lengthUnit_pos 2)).mp
      rw [←m,←mul_pow]
      exact pow_lt_pow_left₀ (hv.trans_lt hs) (norm_nonneg _) (by decide)
    obtain ⟨rg,_,den,_⟩ := core_data b lt
    rw [e,den,←m]
    exact ⟨rg,pow_le_pow_left₀ (norm_nonneg _) hv 2⟩
  · rintro ⟨hg,d⟩
    obtain ⟨z,hz,den,_⟩ := exists_centered_rep b p hg
    obtain ⟨e,m⟩ := H.displacement L b z
    refine ⟨_,(sq_le_sq₀ (norm_nonneg _) hr).mp ?_,e.trans hz⟩
    rw [m,←den]
    exact d

theorem closedBall_identity (b : Tip) {r : ℝ} (hr : 0 ≤ r)
    (hs : r < H.injectivityCut L) :
    let A := H.periodMap L
    letI := A.shape
    {y | ∃ (j : Bool) (q : affineDomain), chartParam b j q = y ∧
      A.lengthUnit^2 * CapMetric.radiusSq q.val ≤ r^2} = blowdown ⁻¹' H.tipBall L b r := by
  intro A
  let := A.shape
  ext y
  exact (closed_ball_iff A.lengthUnit_pos hr hs b y).trans
    (H.mem_tipBall L b (blowdown y) hr hs).symm

theorem radial_coordinates (b : Tip) {r : ℝ} (hr : 0 ≤ r)
    (hs : r < H.injectivityCut L) :
    let A := H.periodMap L
    letI := A.shape
    ∀ (j : Bool) (q : affineDomain), blowdown (chartParam b j q) ∈ H.tipBall L b r ↔
      A.lengthUnit * Real.sqrt (CapMetric.radiusSq q.val) ≤ r := by
  intro A
  let := A.shape
  intro j q
  have n : 0 ≤ CapMetric.radiusSq q.val := (mass_nonneg (linePoint j q.val)).trans_eq (line_mass j q.val)
  refine Iff.trans (H.mem_tipBall L b _ hr hs) ?_
  rw [and_iff_right (param_mem b j q).1,(cap_radius_data b j q).2,
    ←sq_le_sq₀ (mul_nonneg A.lengthUnit_pos.le (Real.sqrt_nonneg _)) hr,mul_pow,
    Real.sq_sqrt n]

end FlatHyperKahler
end Ricci5.Kummer
