import Ricci5.KummerB3RicciEstimate

/-!
# Horizontal restriction of the residual, including the regular drift

The fields are component jets in the transported splitting. The time slot
of a perturbation is its horizontal material time derivative. All
differences of connections use the unperturbed block metric.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor


structure Gauge where
  d₀ : ℝ
  y : ℝ
  dy : I → ℝ
  Y : I → ℝ
  dY : I → I → ℝ

structure Point where
  m : Slice
  reg : Field
  w : Field
  a : Gauge
  d : Five
  inverse : d*((m.base)+(reg.h+w.h)) = 1

def lie (g : Mat) (A : I → I → ℝ) (i j : I) :=
  ∑ k, (g k j*A i k + g i k*A j k)

def advect (v : Field) (a : Gauge) (i j : I) :=
  ∑ k : I, a.Y k*v.d k.succ i.succ j.succ

def heat (m : Slice) (a : Gauge) (v : Field) (i j : I) :=
  v.dt i j - m.c*v.zz i.succ j.succ - a.d₀*v.d 0 i.succ j.succ

namespace Point
variable (u : Point)
def h := u.reg.plus u.w
def metric := u.m.γ + vertical u.h.h
def velocity := u.m.S + vertical (u.h.d 0)
def baseline (i j : I) := u.m.T i j-u.m.c*(u.m.dS 0 i j-square u.m.S u.m.b i j) -
  u.a.d₀*u.m.S i j

/-- Horizontal Lie derivative of (d₀+y)ν₀+Y. The off-diagonal h₀·
survives precisely where d_X y occurs. -/
def extra (i j : I) :=
  (u.a.d₀+u.a.y)*u.velocity i j +
    u.a.dy i*u.h.h 0 j.succ + u.a.dy j*u.h.h i.succ 0 +
    advect u.h u.a i j + lie u.metric u.a.dY i j

/-- The tensor (∂t−Lχ)G + 2 Ric G − L_V G − L_{(d₀+y)ν₀+Y}G on TX.
Ric(γ) is zero. The covector in lieDeturck is verified in deturck_dual. -/
def residual (i j : I) :=
  u.m.T i j + u.h.dt i j +
  2*(ricciChange u.m.C u.m.dC i.succ j.succ +
    ricciChange (gamma u.d (u.h.first u.m))
      (changeD u.d (u.h.first u.m) (u.h.covariant u.m)) i.succ j.succ) -
  lieDeturck u.d (u.h.first u.m) (u.h.covariant u.m) i.succ j.succ -
    u.extra i j

def pure (i j : I) := principal u.m.b (horizontal u.h) i j - lie u.m.γ u.a.dY i j

def driftError (i j : I) :=
  u.a.y*u.m.S i j + u.a.y*u.h.d 0 i.succ j.succ +
    u.a.dy i*u.h.h 0 j.succ + u.a.dy j*u.h.h i.succ 0 +
    advect u.h u.a i j + lie (vertical u.h.h) u.a.dY i j

def error (i j : I) := nonlinear u.h u.m u.d i j - u.driftError i j +
    heat u.m u.a u.reg i j

theorem lie_add (g b : Mat) (A : I → I → ℝ) (i j : I) :
    lie (g+b) A i j = lie g A i j + lie b A i j := by
  simp only [lie,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem extra_eq (i j) : u.extra i j =
    u.a.d₀*u.m.S i j + u.a.d₀*u.h.d 0 i.succ j.succ +
    lie u.m.γ u.a.dY i j + u.driftError i j := by
  rw [extra,velocity,Matrix.add_apply,vertical,of_apply,metric,lie_add,driftError]
  ring

theorem horizontal_residual (i j : I) :
    u.residual i j = u.baseline i j + u.pure i j + u.error i j + heat u.m u.a u.w i j := by
  have eq := expansion u.h u.m u.d i j
  unfold modified at eq
  have e : u.h.dt i j = u.reg.dt i j + u.w.dt i j := rfl
  have f : u.h.zz i.succ j.succ = u.reg.zz i.succ j.succ + u.w.zz i.succ j.succ := rfl
  have g : u.h.d 0 i.succ j.succ = u.reg.d 0 i.succ j.succ + u.w.d 0 i.succ j.succ := rfl
  rw [f] at eq
  rw [residual,extra_eq,e,g,baseline,pure,error,heat,heat,mul_add,u.m.ricci]
  linarith only [eq]

end Point

structure GaugeBound {Ω : Type*} (p : ScaleDomain Ω) (a : Ω → Gauge) : Prop where
  drift : Est p 0 1 (fun x => (a x).d₀)
  normal : Est p 0 p.R (fun x => (a x).y)
  covector : ∀ i, Est p 1 p.R (fun x => (a x).dy i)
  vertical : ∀ i, Est p 1 p.R (fun x => (a x).Y i)
  derivative : ∀ i j, Est p 2 p.R (fun x => (a x).dY i j)

structure Data {Ω : Type*} (p : ScaleDomain Ω) (u : Ω → Point) : Prop where
  background : Background p (fun x => (u x).m)
  regular : FieldBound p p.R (fun x => (u x).reg)
  core : FieldBound p p.W (fun x => (u x).w)
  gauge : GaugeBound p (fun x => (u x).a)

end Ricci5.Kummer.Projection.Tensor
