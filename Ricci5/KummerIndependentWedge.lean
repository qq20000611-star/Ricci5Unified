import Ricci5.KummerRelativePeriods
import Ricci5.KummerWedgeEstimates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The wedge matrix on each independently marked cap, including the polar directions. The cap radius and cutoff vary together with the actual period length. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

open Gram
open private comp_norm comp_cross from Ricci5.KummerMarkedWedge
namespace IndependentMarking

theorem wedge (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (b : Tip) (dom : p b ∈ PoleFrame.domain (s b))
    (side : Bool) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, fromCap (M.tip b) b side x A =
      raw (capD (M.tip b).scale.a (M.tip b).scale.S x) (p b) := by
  obtain ⟨A,spec⟩ := (M.tip b).cap_wedge b side x
  have coord (i : Fin 3) :
      (star (M.tip b).rotation*component i*(M.tip b).rotation).imI=unitCoord (p b) i := by
    rw [(h b).1]
    exact (PoleFrame.spin_spec dom).2.2 i
  refine ⟨A,?_⟩
  funext i j
  have hi := spec (component i) rfl
  have hj := spec (component j) rfl
  have hij := spec (component i + component j) (by simp [component,imaginary])
  rw [coord,comp_norm] at hi hj
  rw [mul_add,add_mul,Quaternion.imI_add,coord,coord,comp_cross] at hij
  unfold fromCap mixedPf raw
  linear_combination (hij-hi-hj)/2

def capRatio (p : Period) := Real.sqrt (magnitude p / Real.pi)
def shellRatio (p : Period) := Real.sqrt (Real.sqrt (capRatio p))

theorem ratios (M : IndependentMarking) {p u : Tip → Period} {s : Tip → Bool}
    {R : ℝ} (hr : 0 < R) (h : M.Realizes (relativePeriod (R^8) p u) s) (b : Tip) :
    (M.tip b).scale.a = R^8 * capRatio (p b + u b) ∧
    (M.tip b).scale.S = R^2 * shellRatio (p b + u b) := by
  let P := (M.tip b).scale
  have e : Real.pi * P.a^2 = (R^8)^2 * magnitude (p b + u b) :=
    (h b).2.1.trans (magnitude_scale _ (by positivity))
  have hp : 0 ≤ magnitude (p b + u b) := Real.sqrt_nonneg _
  have a : P.a = R^8 * capRatio (p b + u b) := by
    apply (sq_eq_sq₀ P.ha.le (by unfold capRatio; positivity)).mp
    rw [mul_pow,capRatio,Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  refine ⟨a,?_⟩
  have b4 : P.S^4 = P.a := (h b).2.2.1
  change P.S = _
  apply (sq_eq_sq₀ P.hS.le (by unfold shellRatio; positivity)).mp
  apply (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
  rw [← pow_mul,← pow_mul,show 2*2 = (4:ℕ) by decide,b4,a,mul_pow,← pow_mul]
  have sh : shellRatio (p b + u b) ^ 4 = capRatio (p b + u b) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,shellRatio,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by unfold capRatio; positivity)]
  rw [sh]

abbrev Variables := Period × ℍ

def relativeData (v : Variables) : Relative := ((capRatio v.1,shellRatio v.1),v)
def source (R : ℝ) (i j : Fin 3) (v : Variables) :=
  physicalSource R ((R^8)^2) i j (relativeData v)

theorem source_on_cap (M : IndependentMarking) {p u : Tip → Period} {s : Tip → Bool}
    {R : ℝ} (hr : 0 < R) (h : M.Realizes (relativePeriod (R^8) p u) s)
    (b : Tip) (dom : p b + u b ∈ PoleFrame.domain (s b))
    (side : Bool) (x : C2) (w : ℍ) (hx : radiusSq x = R^2 * Quaternion.normSq w) :
    ∃ A : C2 ≃L[ℝ] C2, let Q := fromCap (M.tip b) b side x A
      (normalized Q).det = 1 ∧ ∀ i j, tracefree (normalized Q) i j = source R i j (p b+u b,w) := by
  have d := (PoleFrame.scale dom (show 0 < (R^8)^2 by positivity)).1
  obtain ⟨A,e⟩ := M.wedge h b d side x
  obtain ⟨ha,hS⟩ := M.ratios hr h b
  refine ⟨A,?_⟩
  dsimp only
  rw [e]
  exact ⟨normalized_det (capD_pos (M.tip b).scale.hS cutoffDerivativeBound_spec.1
    cutoffDerivativeBound_spec.2 (M.tip b).scale.small x) d.1,fun i j => by
      rw [relativePeriod,source_entry _ d.1,ha,hS,capD,hx]
      rfl⟩

end IndependentMarking

end Ricci5.Kummer.Forms
