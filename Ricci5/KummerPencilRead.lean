import Ricci5.KummerPencilStroke

/-! # Two spatial derivatives and one time derivative at the phase centre -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

def along (f : Spin × X → W) (u : Stroke) (p : Space X) := f (u.curve p.1,p.2)
def value (f : Spin × X → W) (u : Stroke) (x : X) := f (u.value,x)
def first (f : Spin × X → W) (u : Stroke) (x : X) := fderiv ℝ (along f u) (0,x)
def second (f : Spin × X → W) (u : Stroke) (x : X) :=
  fderiv ℝ (fderiv ℝ (along f u)) (0,x)
def ticks (f : Spin × X → W) (u : Stroke) (x : X) :=
  fderiv ℝ f (u.value,x) (u.speed,0)

def data (f : Spin × X → W) (u : Stroke) (x : X) : Balance.Data (Space X) W :=
  ⟨value f u x,first f u x,second f u x,ticks f u x⟩

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem centre (f : Spin × X → W) (u : Stroke) (x : X) : along f u (0,x) = value f u x := by
  simp [along,value]

theorem smooth {n : WithTop ℕ∞} (k : ContDiffAt ℝ n f (u.value,x)) :
    ContDiffAt ℝ n (along f u) (0,x) := by
  apply ContDiffAt.comp (g:=f) (f:=fun p : Space X => (u.curve p.1,p.2))
  · simpa using k
  unfold Stroke.curve
  fun_prop

theorem rate (k : DifferentiableAt ℝ f (u.value,x)) :
    HasDerivAt (fun t => f (u.clock t,x)) (ticks f u x) 0 := by
  have h : HasDerivAt (fun t => (u.clock t,x)) (u.speed,0) 0 :=
    (u.time_rate 0).prodMk (hasDerivAt_const 0 _)
  have d : DifferentiableAt ℝ f (u.clock 0,x) := by simpa
  have l := d.hasFDerivAt.comp_hasDerivAt 0 h
  rw [Stroke.clock_zero] at l
  exact l

theorem symmetric (k : ContDiffAt ℝ 2 f (u.value,x)) (y z : Space X) :
    second f u x y z = second f u x z y := (smooth k).isSymmSndFDerivAt (by norm_num) y z

end Ricci5.Pencil
