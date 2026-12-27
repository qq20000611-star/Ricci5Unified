import Ricci5.KummerOrbitPrefix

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

theorem flat_marked (M N : IndependentMarking) (w u : Torus) (x y : C2) (e : ℍ) :
    M.markedTest e (.window w) x = N.markedTest e (.window u) y := by
  ext p
  have hp : p = ![p 0,p 1] := by funext k; fin_cases k <;> rfl
  rw [hp]
  have val (Q : IndependentMarking) (t : Torus) (z : C2) :
      Q.markedTest e (.window t) z ![p 0,p 1] =
        dOne (referenceOne (Q.tip (index (.window t))).scale (.window t) e) z ![p 0,p 1] :=
    bundled_apply ((Q.tip (index (.window t))).field_exact e (.window t) z) _ _
  rw [val,val,reference_value,reference_value]
  rfl

theorem liftTwo_same {r : ℝ} (hr : 0 < r) (B : Two) : liftTwo r r B = B := by
  ext p
  change (r*r)⁻¹ * B (fun j => r • p j) = B p
  rw [B.map_smul_univ (fun _ => r) p,Fin.prod_univ_two,smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

theorem flat_row_jet (M N : IndependentMarking) (w : Torus) (o x : C2) {r : ℝ} (hr : 0 < r) :
    rowJet (M.scaledRows (.window w) o r r) x =
      (N.localRows (.window 0) 0, 0) := by
  have e : M.scaledRows (.window w) o r r = fun _ => N.localRows (.window 0) 0 := by
    funext z
    apply ContinuousLinearMap.ext
    intro B
    unfold scaledRows
    rw [ContinuousLinearMap.comp_apply,liftTwo_same (inv_pos.mpr hr)]
    funext j
    change formPfCross B (M.markedTest (component j) (.window w) _) / _ =
      formPfCross B (N.markedTest (component j) (.window 0) 0) / _
    rw [flat_marked M N w 0 _ 0]
    rfl
  simp [rowJet,e]

theorem flat_seed_deriv (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (w : Torus) [Nonempty (ChartIndex.window w).domain]
    (o : C2) (r : ℝ) (A : Mat) (j : Fin 3) {x : C2}
    (hx : x ∈ M.zoomDomain (.window w) o r r) :
    fderiv ℝ (M.zoomSeed (.window w) o r r A j) x = 0 := by
  let i := ChartIndex.window w
  have e : M.zoomSeed i o r r A j =ᶠ[𝓝 x]
      fun _ => A⁻¹ *ᵥ ((1/2:ℝ) • (1 - A * 1 * Aᵀ - (0:Mat))) j := by
    filter_upwards [(M.zoomDomain_open i o r r).mem_nhds hx] with z hz
    let y := i.chart.symm (zoom o r r z)
    obtain ⟨b,hb⟩ := M.density_model h y
    rw [(M.tip b).scale.relativeDensity_exterior (M.active i b hz.2),raw_one] at hb
    change A⁻¹ *ᵥ M.gramForcing A originTriple.val y j = _
    rw [gramForcing,M.axis_gram h,hb,M.origin_quadratic]
  exact (e.fderiv_eq (𝕜:=ℝ)).trans (fderiv_const_apply _)

end Ricci5.Kummer.Forms.IndependentMarking
