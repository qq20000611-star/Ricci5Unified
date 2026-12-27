import Ricci5.KummerAffineParam
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Holomorphic lifts away from the exceptional divisor. A logarithm at the
unit gives a square-root germ at every nonzero normal coordinate, including
negative real normal coordinates. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer
open Hopf

def periods : (ℂ × ℂ) →+ Torus where
  toFun p := wrap (pair p.1 p.2)
  map_zero' := by
    rw [show pair ((0:ℂ × ℂ).1) ((0:ℂ × ℂ).2) = 0 by ext i;fin_cases i <;> rfl,wrap_origin_eq]
  map_add' p q := by
    have e : pair (p+q).1 (p+q).2 = pair p.1 p.2 + pair q.1 q.2 := by
      funext i; fin_cases i <;> rfl
    rw [e,wrap,map_add,basisWrap_add]
    rfl

def localRoot (k₀ k : ℂ) : ℂ :=
  root k₀ * Complex.exp (Complex.log (k/k₀)/2)

theorem root_ne_zero {k : ℂ} (hk : k ≠ 0) : root k ≠ 0 := by
  intro h
  apply hk
  rw [←root_sq k,h,zero_pow (by decide : 2 ≠ 0)]

theorem localRoot_center {k : ℂ} (hk : k ≠ 0) : localRoot k k = root k := by
  simp [localRoot,div_self hk]

theorem localRoot_sq {a k : ℂ} (ha : a≠0) (hk : k≠0) : (localRoot a k)^2=k := by
  rw [localRoot,mul_pow,root_sq,pow_two,← Complex.exp_add,
    show Complex.log (k/a)/2+Complex.log (k/a)/2=Complex.log (k/a) by ring,
    Complex.exp_log (div_ne_zero hk ha)]
  field_simp

theorem localRoot_analytic {k : ℂ} (hk : k ≠ 0) : ContDiffAt ℂ ⊤ (localRoot k) k := by
  have h : k/k ∈ Complex.slitPlane := by simp [div_self hk]
  have ht : ContDiffAt ℂ ⊤ (fun z : ℂ => z/k) k := contDiffAt_id.div_const _
  have hlog : ContDiffAt ℂ ⊤ (Complex.log ∘ (fun z : ℂ => z/k)) k :=
    ContDiffAt.comp (f:=fun z : ℂ => z/k) k (Complex.contDiffAt_log h) ht
  exact contDiffAt_const.mul (hlog.div_const 2).cexp

/-- Pair in the original, fixed order of the two flat complex coordinates. -/
def flatPair (south : Bool) (s z : ℂ) : ℂ × ℂ := if south then (s*z,z) else (z,s*z)

def lead (south : Bool) (u : ℂ × ℂ) : ℂ := if south then u.2 else u.1
def other (south : Bool) (u : ℂ × ℂ) : ℂ := if south then u.1 else u.2
def encodeFlat (south : Bool) (u : ℂ × ℂ) : ℂ × ℂ := (other south u / lead south u, (lead south u)^2)

theorem lead_flatPair (side : Bool) (s z : ℂ) : lead side (flatPair side s z)=z := by cases side <;> rfl
theorem encode_flatPair (side : Bool) (s z : ℂ) (hz : z≠0) : encodeFlat side (flatPair side s z)=(s,z^2) := by
  cases side <;> simp [encodeFlat,flatPair,other,lead,hz]

theorem encode_analytic (side : Bool) {u : ℂ × ℂ} (hu : lead side u≠0) :
    ContDiffAt ℂ ⊤ (encodeFlat side) u := by
  have hl : ContDiffAt ℂ ⊤ (lead side) u := by cases side; exact contDiffAt_fst; exact contDiffAt_snd
  have ho : ContDiffAt ℂ ⊤ (other side) u := by cases side; exact contDiffAt_snd; exact contDiffAt_fst
  exact (ho.div hl hu).prodMk (hl.pow 2)

theorem flatParam_flatPair (b : Tip) (side : Bool) (s z : ℂ) :
    flatParam b side (s,z^2) = quotientPoint (halfPeriod b + periods (flatPair side s z)) := by
  rw [flatParam_sq]
  cases side <;> rfl

theorem flatParam_encode (b : Tip) (side : Bool) (u : ℂ × ℂ) (hu : lead side u≠0) :
    flatParam b side (encodeFlat side u) = quotientPoint (halfPeriod b + periods u) := by
  rw [encodeFlat,flatParam_flatPair]
  have he : flatPair side (other side u/lead side u) (lead side u)=u := by
    cases side <;> simp_all [flatPair,lead,other]
  rw [he]

def capLift (side : Bool) (k₀ : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := flatPair side p.1 (localRoot k₀ p.2)

theorem capLift_analytic (side : Bool) {p : ℂ × ℂ} (hp : p.2≠0) :
    ContDiffAt ℂ ⊤ (capLift side p.2) p := by
  have h := (localRoot_analytic hp).comp p (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
  cases side
  · exact h.prodMk (contDiffAt_fst.mul h)
  · exact (contDiffAt_fst.mul h).prodMk h

theorem flatParam_capLift (b : Tip) (s : Bool) {k : ℂ} (hk : k≠0) (p : ℂ × ℂ) (hp : p.2≠0) :
    flatParam b s p = quotientPoint (halfPeriod b + periods (capLift s k p)) := by
  have e := flatParam_flatPair b s p.1 (localRoot k p.2)
  rwa [localRoot_sq hk hp] at e

theorem encode_capLift_center (s : Bool) {p : ℂ × ℂ} (hp : p.2≠0) : encodeFlat s (capLift s p.2 p)=p := by
  rw [capLift,localRoot_center hp,encode_flatPair _ _ _ (root_ne_zero hp),root_sq]

end Ricci5.Kummer
