import Ricci5.KummerOrbitExceptionalRestore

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

open Ricci5.PeriodMoments.PeriodForm
open QuatCalc Mode
variable {B : C2 → ChartTriple} {Γ : C2 → Connection} {p : C2} {F : C2 → Two}

theorem restored_second (h : ∀ᶠ z in 𝓝 p, Mode.ChartData B Γ z)
    (hf : ∀ᶠ z in 𝓝 p, Mode.ClosedTwoAt F z) (v : Period) (a b c d : C2) :
    second Γ (alt (restoredForm B F v)) p a b c d = second Γ (alt F) p a b c d := by
  have t : (fun q => nabla Γ (alt (restoredForm B F v)) q b c d) =ᶠ[𝓝 p]
      (fun q => nabla Γ (alt F) q b c d) := by
    filter_upwards [h.eventually_nhds,hf] with q hq fq
    exact restored_nabla hq fq v b c d
  unfold second
  rw [t.fderiv_eq]
  simp only [restored_nabla h hf.self_of_nhds]

theorem restored_coordinates {R : ChartTriple} {W : Two} (h : UnitWedge R)
    (orth : WedgeNormal R W) (v : Period) :
    wedgeCoordinates R (W + tripleMap R v) = v := by
  funext j
  have d (k l : Fin 3) : formPfCross (R k) (R l) = if k = l then 2*formPf (R 0) else 0 := by
    split
    · subst l;rw [cross_diagonal,h.equal k]
    · exact h.orth k l (by assumption)
  have e := congrFun (map_add (capSymbol R) W (tripleMap R v)) j
  change 2 * formPfCross (W + tripleMap R v) (R j) =
    2 * formPfCross W (R j) + 2 * formPfCross (tripleMap R v) (R j) at e
  rw [cross_commute W,orth j,cross_commute (tripleMap _ _),
    cross_commute (W + _),cross_linear] at e
  change formPfCross (R j) (W + tripleMap R v) / (2 * formPf (R 0)) = v j
  apply (div_eq_iff (mul_ne_zero two_ne_zero h.pos.ne')).mpr
  fin_cases j <;> simp [d] at e ⊢ <;> linarith only [e]

structure HarmonicAt (B : C2 → ChartTriple) (Γ : C2 → Connection) (H : C2 → Two)
    (p : C2) : Prop where
  closed : Mode.ClosedTwoAt H p
  coclosed : ∀ x, patchMetric B p x x = 1 → ∀ v, Mode.divergence Γ (alt H) p (axes B p x) v = 0
  harmonic : ∀ x, patchMetric B p x x = 1 →
    exteriorLap (hessianMatrix Γ (alt H) p (axes B p x)) = 0

theorem restored_harmonic (h : ∀ᶠ z in 𝓝 p, Mode.ChartData B Γ z)
    (hf : ∀ᶠ z in 𝓝 p, Mode.ClosedTwoAt F z) (ker : Mode.KernelAt B Γ F p) (v : Period) :
    HarmonicAt B Γ (restoredForm B F v) p := by
  refine ⟨restored_closed h.self_of_nhds hf.self_of_nhds v,
    restored_coclosed h hf.self_of_nhds ker v,?_⟩
  intro x hx
  have e : hessianMatrix Γ (alt (restoredForm B F v)) p (axes B p x) =
      hessianMatrix Γ (alt F) p (axes B p x) := by
    funext i j k l
    exact restored_second h hf v _ _ _ _
  rw [e]
  exact ker.harmonic x hx

end Ricci5.Kummer.Forms.IndependentMarking
