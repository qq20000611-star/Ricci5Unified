import Ricci5.KummerB3Remainder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the metric pairing in a transported fibre chart -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

open Filter Topology Set
open scoped Matrix.Norms.Operator

def contract (h k : Mat) := ∑ i, ∑ j, h i j*k i j
def dualize (b Z : Mat) := b*Z*b
def dualD (b S : Mat) := -(b*S*b)
def dualDD (b S R : Mat) :=
  -((dualD b S*S+b*R)*b + b*S*dualD b S)

def raisedD (b S Z V : Mat) :=
  (dualD b S*Z + b*V)*b + b*Z*dualD b S

def raisedDD (b S R Z V W : Mat) :=
  ((dualDD b S R*Z + dualD b S*V) + (dualD b S*V + b*W))*b +
  (dualD b S*Z + b*V)*dualD b S +
  ((dualD b S*Z + b*V)*dualD b S + b*Z*dualDD b S R)

theorem dual_derivative {g b : ℝ → Mat} {S : Mat} {t : ℝ}
    (e : ∀ᶠ s in 𝓝 t, b s*g s = 1) (h : HasDerivAt g S t)
    (k : DifferentiableAt ℝ b t) :
    HasDerivAt b (dualD (b t) S) t := by
  have d := k.hasDerivAt.fun_mul h
  have q : HasDerivAt (fun s => b s*g s) 0 t :=
    (hasDerivAt_const _ (1 : Mat)).congr_of_eventuallyEq e
  have a := d.unique q
  have r : g t*b t = 1 := mul_eq_one_comm.mp e.self_of_nhds
  have x := congrArg (fun M => M * b t) a
  simp only [Matrix.add_mul, Matrix.mul_assoc,r,Matrix.mul_one,Matrix.zero_mul] at x
  apply k.hasDerivAt.congr_deriv
  rw [dualD,Matrix.mul_assoc]
  exact eq_neg_of_add_eq_zero_left x

theorem entry_derivative {g : ℝ → Mat} {S : Mat} {t : ℝ}
    (h : HasDerivAt g S t) (i j : I) :
    HasDerivAt (fun s => g s i j) (S i j) t :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem contract_derivative {g h : ℝ → Mat} {S U : Mat} {t : ℝ}
    (a : HasDerivAt g S t) (b : HasDerivAt h U t) :
    HasDerivAt (fun s => contract (g s) (h s))
      (contract S (h t)+contract (g t) U) t := by
  unfold contract
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ =>
    (entry_derivative a i j).fun_mul (entry_derivative b i j)

structure Curve where
  g : ℝ → Mat
  b : ℝ → Mat
  S : ℝ → Mat
  R : ℝ → Mat
  Z : ℝ → Mat
  V : ℝ → Mat
  W : ℝ → Mat
  h : ℝ → Mat
  k : ℝ → Mat
  l : ℝ → Mat
  density : ℝ → ℝ

namespace Curve
variable (q : Curve) {s : ℝ}

structure At (s : ℝ) : Prop where
  inverse : ∀ᶠ r in 𝓝 s, q.b r*q.g r = 1
  smooth : DifferentiableAt ℝ q.b s
  dg : HasDerivAt q.g (q.S s) s
  dS : HasDerivAt q.S (q.R s) s
  dZ : HasDerivAt q.Z (q.V s) s
  dV : HasDerivAt q.V (q.W s) s
  dh : HasDerivAt q.h (q.k s) s
  dk : HasDerivAt q.k (q.l s) s
  volume : HasDerivAt q.density ((q.b s*q.S s).trace*q.density s/2) s
  tf : (q.b s*q.S s).trace = 0

def J (s) := dualize (q.b s) (q.Z s)
def J' (s) := raisedD (q.b s) (q.S s) (q.Z s) (q.V s)
def J'' (s) := raisedDD (q.b s) (q.S s) (q.R s) (q.Z s) (q.V s) (q.W s)
def φ (s) := q.density s*contract (q.h s) (q.J s)
def φ' (s) := q.density s*(contract (q.k s) (q.J s)+contract (q.h s) (q.J' s))
def φ'' (s) := q.density s*(contract (q.l s) (q.J s) +
    2*contract (q.k s) (q.J' s) + contract (q.h s) (q.J'' s))

theorem moving (a : q.At s) :
    HasDerivAt q.φ (q.φ' s) s ∧ HasDerivAt q.φ' (q.φ'' s) s := by
  have db := dual_derivative a.inverse a.dg a.smooth
  have db' := ((db.fun_mul a.dS).fun_mul db).neg
  have dJ : HasDerivAt q.J (q.J' s) s := (db.fun_mul a.dZ).fun_mul db
  have dJ' : HasDerivAt q.J' (q.J'' s) s :=
    ((((db'.fun_mul a.dZ).add (db.fun_mul a.dV)).fun_mul db).add
      ((db.fun_mul a.dZ).fun_mul db'))
  have h₀ := a.volume
  rw [a.tf,zero_mul,zero_div] at h₀
  constructor
  · exact (h₀.fun_mul (contract_derivative a.dh dJ)).congr_deriv (by simp [φ'])
  · apply (h₀.fun_mul ((contract_derivative a.dk dJ).add
      (contract_derivative a.dh dJ'))).congr_deriv
    unfold φ''; ring

end Curve
end Ricci5.Kummer.Projection.Tensor
