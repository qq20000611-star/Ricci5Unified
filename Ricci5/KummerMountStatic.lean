import Ricci5.KummerMountRaw

/-! # Signed changes of axial coordinates and transverse relabellings -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Mount

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x : X} {p : Space X} {t r s : ℝ} {u : Stroke} {b : Spin} {H K : Sheet X}
    {ι : Type*} [Fintype ι] {a : Frame (Space X) ι}
    {h g : Jet (Space X)} {y z : Space X}
variable {σ : ℝ} {ψ : X → X} {U V : Space X → Form (Space X)}

def turn (σ : ℝ) (u : Stroke) : Stroke := (u.value,σ • u.slope,u.bend,u.speed)

@[simp] theorem turn_one (u : Stroke) : turn 1 u = u := by
  simp [turn,Stroke.value,Stroke.slope,Stroke.bend,Stroke.speed]

theorem curve (hs : σ^2 = 1) (u : Stroke) (s : ℝ) :
    (turn σ u).curve s = u.curve (σ*s) := by
  change u.value+s • (σ • u.slope) + (s^2/2) • u.bend =
    u.value + (σ*s) • u.slope + ((σ*s)^2/2) • u.bend
  rw [mul_pow,hs,one_mul,smul_smul,mul_comm s]

theorem tangent (hs : σ^2 = 1) (u : Stroke) (s : ℝ) :
    (turn σ u).tangent s = σ • u.tangent (σ*s) := by
  change σ • u.slope + s • u.bend = σ • (u.slope + (σ*s) • u.bend)
  rw [smul_add,smul_smul,←mul_assoc,←sq,hs,one_mul]

def map (σ : ℝ) (ψ : X → X) (p : Space X) : Space X := (σ*p.1,ψ p.2)
omit [FiniteDimensional ℝ X] in
@[simp] theorem map_zero (σ : ℝ) (ψ : X → X) (x : X) : map σ ψ (0,x) = (0,ψ x) :=
  Prod.ext (mul_zero _) rfl

omit [FiniteDimensional ℝ X] in
theorem map_diff (d : DifferentiableAt ℝ ψ p.2) (σ : ℝ) (y : Space X) :
    fderiv ℝ (map σ ψ) p y = (σ*y.1,fderiv ℝ ψ p.2 y.2) := by
  have k := ((q (X:=X)).hasFDerivAt (x:=p)).const_smul σ
  have h := k.prodMk (d.hasFDerivAt.comp p v.hasFDerivAt)
  change fderiv ℝ _ _ y = _
  rw [show fderiv ℝ (map σ ψ) p = _ from h.fderiv]
  rfl

structure Fits (H K : Sheet X) (ψ : X → X) (b : Spin) (x : X) : Prop where
  smooth : ContDiffAt ℝ ∞ ψ x
  metric : ∀ᶠ q in 𝓝 (b,x), ∀ y z, H.metric q y z =
    K.metric (q.1,ψ q.2) (fderiv ℝ ψ q.2 y) (fderiv ℝ ψ q.2 z)
  lift : ∀ᶠ q in 𝓝 (b,x), ∀ w, fderiv ℝ ψ q.2 (H.lift q w) =
    K.lift (q.1,ψ q.2) w

omit [FiniteDimensional ℝ X] in
theorem approach (u : Stroke) (x : X) :
    Tendsto (fun p : Space X => (u.curve p.1,p.2)) (𝓝 (0,x)) (𝓝 (u.value,x)) := by
  have c : ContinuousAt (fun p : Space X => (u.curve p.1,p.2)) (0,x) := by
    unfold Stroke.curve
    fun_prop
  simpa only [Stroke.at_zero] using c.tendsto

end Ricci5.Mount
