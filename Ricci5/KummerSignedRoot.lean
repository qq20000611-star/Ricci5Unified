import Ricci5.KummerCanonicalForm
import Ricci5.KummerHolomorphicCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Holomorphic inverse of the cone encoding with a *prescribed* sign.
Only the ratio to the initial fibre value enters the logarithm. Thus
the initial point itself may lie over a negative real fibre value. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

def signedRoot (z k : ℂ) : ℂ := z * Complex.exp (Complex.log (k/z^2)/2)

theorem signedRoot_center {z : ℂ} (hz : z ≠ 0) : signedRoot z (z^2) = z := by
  simp [signedRoot,div_self (pow_ne_zero 2 hz)]

theorem signedRoot_ne_zero {z : ℂ} (hz : z ≠ 0) (k : ℂ) : signedRoot z k ≠ 0 :=
  mul_ne_zero hz (Complex.exp_ne_zero _)

theorem signedRoot_sq {z k : ℂ} (hz : z ≠ 0) (hk : k ≠ 0) : (signedRoot z k)^2 = k := by
  rw [signedRoot,mul_pow,pow_two (Complex.exp _),← Complex.exp_add,
    show Complex.log (k/z^2)/2 + Complex.log (k/z^2)/2 = Complex.log (k/z^2) by ring,
    Complex.exp_log (div_ne_zero hk (pow_ne_zero 2 hz))]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hz)

theorem signedRoot_analytic {z k : ℂ} (hk : k / z^2 ∈ Complex.slitPlane) :
    ContDiffAt ℂ ⊤ (signedRoot z) k := by
  have ht : ContDiffAt ℂ ⊤ (fun u : ℂ => u / z^2) k := contDiffAt_id.div_const _
  have hl : ContDiffAt ℂ ⊤ (Complex.log ∘ (fun u : ℂ => u / z^2)) k :=
    ContDiffAt.comp (f:=fun u : ℂ => u / z^2) k (Complex.contDiffAt_log hk) ht
  exact contDiffAt_const.mul (hl.div_const 2).cexp

theorem relative_slit {k a : ℂ} (h : ‖k-a‖ < ‖a‖) : k/a ∈ Complex.slitPlane := by
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  apply Complex.ball_one_subset_slitPlane
  rw [mem_ball_iff_norm,div_sub_one (norm_pos_iff.mp ha),norm_div,div_lt_one ha]
  exact h

/-- The two output coordinates are (z, v₁ z) in the north convention
and (v₁ z, z) in the south convention, with z determined by the lift p. -/
def signedLift (i : Bool) (p v : C2) : C2 :=
  flatPair i v.1 (signedRoot (lead i p) v.2)

theorem signedLift_center {i : Bool} {p : C2} (hp : lead i p ≠ 0) :
    signedLift i p (encodeFlat i p) = p := by
  unfold signedLift encodeFlat
  dsimp only
  rw [signedRoot_center hp]
  cases i <;> simp_all [flatPair,lead,other]

theorem signedLift_lead {i : Bool} {p : C2} (hp : lead i p ≠ 0) (v : C2) :
    lead i (signedLift i p v) ≠ 0 := by
  rw [signedLift,lead_flatPair]
  exact signedRoot_ne_zero hp _

theorem encode_signedLift {i : Bool} {p v : C2} (hp : lead i p ≠ 0) (hv : v.2 ≠ 0) :
    encodeFlat i (signedLift i p v) = v := by
  rw [signedLift,encode_flatPair _ _ _ (signedRoot_ne_zero hp _),signedRoot_sq hp hv]

theorem signedLift_analytic {i : Bool} {p v : C2}
    (hv : v.2 / (lead i p)^2 ∈ Complex.slitPlane) :
    ContDiffAt ℂ ⊤ (signedLift i p) v := by
  have h := (signedRoot_analytic hv).comp v (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
  cases i
  · exact h.prodMk (contDiffAt_fst.mul h)
  · exact (contDiffAt_fst.mul h).prodMk h

open Filter Topology in
theorem encode_signedLift_deriv {i : Bool} {p v : C2} (hp : lead i p ≠ 0)
    (hv : v.2 / (lead i p)^2 ∈ Complex.slitPlane) (w : C2) :
    fderiv ℂ (encodeFlat i) (signedLift i p v) (fderiv ℂ (signedLift i p) v w) = w := by
  have nz : v.2 ≠ 0 := by
    intro bad
    exact Complex.slitPlane_ne_zero hv (by rw [bad,zero_div])
  have eq : encodeFlat i ∘ signedLift i p =ᶠ[𝓝 v] id := by
    filter_upwards [continuousAt_snd.eventually_ne nz] with u hu
    exact encode_signedLift hp hu
  have d := eq.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp v ((encode_analytic i (signedLift_lead hp v)).differentiableAt (by simp))
    ((signedLift_analytic hv).differentiableAt (by simp)),fderiv_id] at d
  exact congrArg (fun A : C2 →L[ℂ] C2 => A w) d

end Ricci5.Kummer.RealGeometry
