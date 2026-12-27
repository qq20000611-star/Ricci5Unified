import Ricci5.KummerRoundAbsorption

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Reflection at the south pole and the real covector transition on the two affine charts. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

def reverseEuler (x : Space4) : Space4 := ![x 0,Real.pi - x 1,-x 2,x 3]

theorem reverse_chart {a : ℝ} {x : Space4} (hx : x ∈ EguchiHanson.chart a) :
    reverseEuler x ∈ EguchiHanson.chart a :=
  ⟨hx.1,sub_pos.mpr hx.2.2,sub_lt_self _ hx.2.1⟩

theorem reverse_smooth : ContDiff ℝ ∞ reverseEuler := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [reverseEuler] <;> fun_prop

theorem reverse_point {a : ℝ} {x : Space4} (hx : x ∈ EguchiHanson.chart a) :
    affineChange (eulerPoint a (reverseEuler x)) = eulerPoint a x := by
  have ph (u v : ℝ) : phase u * phase v = phase (u+v) := by
    unfold phase
    rw [←Complex.exp_add,Complex.ofReal_add,add_mul]
  have neg (t : ℝ) : (phase t)⁻¹ = phase (-t) := by
    rw [EHBolt.phase,EHBolt.phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  have co := Real.cos_pi_div_two_sub (x 1/2)
  have si := Real.sin_pi_div_two_sub (x 1/2)
  rw [←sub_div] at co si
  have sp : (Real.sin (x 1/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2.1]) (by linarith [hx.2.2,Real.pi_pos])).ne'
  apply Prod.ext
  · change ((Real.tan ((Real.pi-x 1)/2):ℂ)*phase (- -x 2))⁻¹ =
      (Real.tan (x 1/2):ℂ)*phase (-x 2)
    rw [neg_neg,mul_inv,neg,Real.tan_eq_sin_div_cos,co,si,Real.tan_eq_sin_div_cos,
      Complex.ofReal_div,Complex.ofReal_div,inv_div]
  · change ((Real.tan ((Real.pi-x 1)/2):ℂ)*phase (- -x 2))^2 *
      (((discRoot a (x 0)*Real.cos ((Real.pi-x 1)/2)^2:ℝ):ℂ)*phase (x 3+ -x 2)) =
      ((discRoot a (x 0)*Real.cos (x 1/2)^2:ℝ):ℂ)*phase (x 3+x 2)
    rw [neg_neg,Real.tan_eq_sin_div_cos,co,si,mul_pow, mul_mul_mul_comm,
      sq (phase (x 2)),ph,ph,show x 2+x 2+(x 3 + -x 2) = x 3+x 2 by ring]
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
    field_simp

theorem south_covector (b : Tip) (w : RealCovector) {p : C2} (hp : p ∈ affineDomain)
    (hn : p.1 ≠ 0) :
    covChart w (.cap b true) p = pullOne affineChange (covChart w (.cap b false)) p := by
  let f : affineDomain := ⟨p,hp⟩
  let y := chartParam b true f
  have h := north_of_south b f hn
  let g := affineChart b false ⟨y,h⟩
  have hg : chartParam b false g = y := congrArg Subtype.val ((affineChart b false).left_inv ⟨y,h⟩)
  let i := ChartIndex.cap b true
  let j := ChartIndex.cap b false
  let F : SurfaceFrame y := i.atParam f
  let G : SurfaceFrame y := ⟨j,g,hg⟩
  let : Nonempty i.domain := ⟨f⟩
  let : Nonempty j.domain := ⟨g⟩
  have hx : p ∈ i.chart.target := i.chart_target.symm ▸ hp
  have hy : i.chart.symm p ∈ j.chart.source := by
    rw [i.chart_symm_param f]
    exact G.in_source
  have eq : (G.chart ∘ F.chart.symm) =ᶠ[𝓝 p] affineChange :=
    (cap_chart_formula b b true false hx hy).2.2
  have cv : covChart w i p = pullOne (G.chart ∘ F.chart.symm) (covChart w j) p :=
    (covChart_pull w F G).self_of_nhds
  rw [cv,pullOne,eq.self_of_nhds,eq.fderiv_eq (𝕜:=ℝ)]
  rfl

def southEuler (a : ℝ) := eulerPoint a ∘ reverseEuler

theorem two_pulls (P : BackgroundScale) (b : Tip) (w : RealCovector) {x : Space4}
    (hx : x ∈ EguchiHanson.chart P.a) (hs : (x 0)^4-P.a^4 < P.S^2) :
    pullOne (southEuler P.a) (covChart w (.cap b true)) x =
      pullOne (eulerPoint P.a) (covChart w (.cap b false)) x := by
  have h := reverse_chart hx
  have hi : southEuler P.a x ∈ affineDomain := euler_inside P h hs
  have hn : (southEuler P.a x).1 ≠ 0 := by
    change (Real.tan (reverseEuler x 1/2):ℂ) * phase _ ≠ 0
    have sn := Real.sin_pos_of_pos_of_lt_pi (show 0 < reverseEuler x 1/2 by linarith [h.2.1])
      (by linarith [h.2.2,Real.pi_pos])
    rw [Real.tan_eq_sin_div_cos]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero sn.ne' (half_cos_pos h).ne'))
      (norm_pos_iff.mp (by rw [phase_norm_one]; norm_num))
  have d := ((euler_smooth P.ha h).comp x reverse_smooth.contDiffAt).differentiableAt (by simp)
  have e : affineChange ∘ southEuler P.a =ᶠ[𝓝 x] eulerPoint P.a :=
    ((isOpen_chart P.a).eventually_mem hx).mono fun _ hz => reverse_point hz
  have de := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (((affineChange_analytic hn).restrict_scalars ℝ).differentiableAt
    (by norm_num)) d] at de
  rw [pullOne,south_covector b w hi hn,pullOne,pullOne,←de,show affineChange (southEuler P.a x) = eulerPoint P.a x from reverse_point hx]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
