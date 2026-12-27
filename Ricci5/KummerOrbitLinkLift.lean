import Ricci5.KummerOrbitConeFrame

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

open CapScale Annular
open private cap_branch from Ricci5.KummerMarkedCapForms

def linkRoot (r : ℝ) (k : ℂ) := Kummer.root ((r^2:ℝ) • k) / (r:ℂ)

theorem linkRoot_sq {r : ℝ} (hr : 0 < r) (k : ℂ) : linkRoot r k ^ 2 = k := by
  rw [linkRoot,div_pow,Kummer.root_sq,Complex.real_smul,Complex.ofReal_pow]
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

def linkLift (s : Bool) (α : ℂ) (z : C2) : C2 :=
  flatPair s z.1 (α * Complex.exp (Complex.log (z.2/α^2)/2))

theorem linkLift_smooth (s : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → ℂ} {z : E → C2} {p : E} (ha : ContDiffAt ℝ ∞ α p)
    (hz : ContDiffAt ℝ ∞ z p) (eq : α p ^ 2 = (z p).2) (nz : (z p).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => linkLift s (α y) (z y)) p := by
  have ok : (z p).2 / α p ^ 2 ∈ Complex.slitPlane := by rw [eq,div_self nz]; simp
  have d : ContDiffAt ℝ ∞ (fun y => (z y).2 / α y ^ 2) p := by
    simp only [div_eq_mul_inv]
    exact hz.snd.mul ((ha.pow 2).inv (show α p ^ 2 ≠ 0 by rwa [eq]))
  have a := ha.mul ((((Complex.contDiffAt_log ok).restrict_scalars ℝ).of_le
    (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top) |>.comp p d).div_const 2 |>.cexp)
  cases s
  · exact a.prodMk (hz.fst.mul a)
  · exact (hz.fst.mul a).prodMk a

theorem linkLift_scale (s : Bool) {r : ℝ} (hr : 0 < r) (k : ℂ) (z : C2) :
    capLift s ((r^2:ℝ) • k) (dilate r z) = r • linkLift s (linkRoot r k) z := by
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold capLift localRoot linkLift
  rw [linkRoot_sq hr]
  have div : (dilate r z).2 / ((r^2:ℝ) • k) = z.2 / k := by
    simp only [dilate,Complex.real_smul]
    rw [mul_div_mul_left _ _ (by rw [Complex.ofReal_pow]; exact pow_ne_zero _ nz)]
  rw [div]
  cases s <;> simp [flatPair,dilate,linkRoot,Complex.real_smul] <;> field_simp <;> trivial

theorem linkLift_norm (s : Bool) {α : ℂ} {z : C2} (eq : α^2 = z.2) (nz : z.2 ≠ 0) :
    flatNorm (linkLift s α z) = radiusSq z := by
  have e : linkLift s α z = flatPair s z.1 α := by simp [linkLift,eq,div_self nz]
  have n : ‖z.2‖ = Complex.normSq α := by rw [← eq,norm_pow,Complex.normSq_eq_norm_sq]
  rw [e,radiusSq,n]
  cases s <;> simp [flatNorm,flatPair,CapMetric.weight] <;> ring

theorem linkLift_deriv (s : Bool) {r : ℝ} (hr : 0 < r) {k : ℂ} {z : C2}
    (hf : DifferentiableAt ℝ (capLift s ((r^2:ℝ) • k)) (dilate r z)) (v : C2) :
    fderiv ℝ (capLift s ((r^2:ℝ) • k)) (dilate r z) (dilate r v) =
      r • fderiv ℝ (linkLift s (linkRoot r k)) z v := by
  have ds : DifferentiableAt ℝ (dilate r) z := by unfold dilate; fun_prop
  have e : capLift s ((r^2:ℝ) • k) ∘ dilate r = r • linkLift s (linkRoot r k) :=
    funext (linkLift_scale s hr k)
  have he := congrArg (fun f => fderiv ℝ f z) e
  simp only [fderiv_comp z hf ds,fderiv_const_smul_field] at he
  simpa only [ContinuousLinearMap.comp_apply,dilate_derivative,Pi.smul_apply,_root_.smul_apply]
    using DFunLike.congr_fun he v

abbrev LinkData := ℝ × ℝ × ℝ × ℍ × LinkCoeff × ℂ × C2 × C2

def linkValue (s : Bool) : LinkData × C2 → ℝ
  | ((h,t,u,q,e,α,v,w),z) => pullPair (linkLift s α) (linkMarked h t u q e) z v w

def linkData (N : Marking) (r δ : ℝ) (k : ℂ) (j : Fin 3) (v w : C2) : LinkData :=
  (max (N.scale.a/r) δ,(N.scale.a/r)^4,min (r^2/N.scale.S) (δ^2)⁻¹,
    star N.rotation,linkCoeff (star N.rotation * component j * N.rotation),linkRoot r k,v,w)

theorem link_value_germ (M : IndependentMarking) (b : Tip) (s : Bool) {r δ : ℝ}
    (hr : 0 < r) (hd : 0 < δ) {z : C2} (nz : z.2 ≠ 0) (hz : 2*δ^2 < radiusSq z)
    (j : Fin 3) (v w : C2) :
    (fun y => M.unitFrame (.cap b s) r y j ![v,w]) =ᶠ[𝓝 z]
      fun y => linkValue s (linkData (M.tip b) r δ z.2 j v w,y) := by
  let k := (r^2:ℝ) • z.2
  let N := M.tip b
  have kn : k ≠ 0 := smul_ne_zero (pow_ne_zero 2 hr.ne') nz
  have sm : ∀ᶠ p in 𝓝 (dilate r z), DifferentiableAt ℝ (capLift s k) p :=
    ((capLift_analytic s (p:=dilate r z) kn).eventually (by decide)).mono fun _ h =>
      (h.restrict_scalars ℝ).differentiableAt (by simp)
  have co : ∀ᶠ p in 𝓝 (dilate r z), ContinuousAt (fun y : C2 => localRoot k y.2) p :=
    (continuous_snd.continuousAt.eventually ((localRoot_analytic kn).eventually (by decide))).mono
      fun _ h => h.continuousAt.comp continuous_snd.continuousAt
  have ds := (dilate_continuous r).continuousAt (x:=z)
  filter_upwards [ds.eventually sm,ds.eventually co,continuous_snd.continuousAt.eventually_ne nz,
    continuousAt_const.eventually_lt radiusSq_continuous.continuousAt hz] with y hy cy ny ry
  have pn : (dilate r y).2 ≠ 0 := smul_ne_zero (pow_ne_zero 2 hr.ne') ny
  have norm : flatNorm (linkLift s (linkRoot r z.2) y) = radiusSq y := by
    have eq := lift_norm s kn pn
    rw [show k = _ from rfl,linkLift_scale s hr,flatNorm_scale,dilate_radius] at eq
    exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') eq
  rw [unitFrame,liftTwo_eval,stretch_dilate,stretch_dilate,stretch_dilate]
  change _ * bundled (N.field (component j) (.cap b s)) (dilate r y) ![_,_] = _
  rw [bundled_apply (N.field_exact _ _ _)]
  change _ * capField N.scale N.rotation (component j) b s _ _ _ = _
  rw [cap_branch N.scale N.unit N.band _ b s pn kn cy,pullPair,linkLift_scale s hr,
    linkLift_deriv s hr hy,linkLift_deriv s hr hy,link_marked_scale N hr hd (ry.trans_eq norm.symm),
    one_mul,inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
