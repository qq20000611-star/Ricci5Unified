import Ricci5.KummerB3Rigidity

/-! # Ricci-flat variation in the connection of the central metric -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology

namespace Variation
variable {d : ℝ → Mat} {A : ℝ → First I} {V : First I}

theorem rate (smooth : ∀ i j, DifferentiableAt ℝ (fun s => d s i j) 0)
    (a : A 0 = 0) (r : ∀ k i j, HasDerivAt (fun s => A s k i j) (V k i j) 0)
    (i j k : I) :
    HasDerivAt (fun s => gamma (d s) (A s) i j k) (gamma (d 0) V i j k) 0 := by
  unfold gamma
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro l _
  have h := (smooth k l).hasDerivAt.fun_mul (((r i j l).add (r j i l)).sub (r l i j))
  apply h.congr_deriv
  simp [a,koszul]

theorem zero (b : Mat) (i j k : I) : gamma b 0 i j k = 0 := by simp [gamma,koszul]

/-- Jets at a point, along the material metric curve. A and B are
first and second derivatives taken with the fixed central connection.
The last condition is Ricci flatness of the curve via Ricci change. -/
structure FlatCurve (q : NormalData) where
  inv : ℝ → Mat
  A : ℝ → First I
  B : ℝ → Second I
  center : inv 0 = 1
  first : A 0 = 0
  second : B 0 = 0
  smooth : ∀ i j, DifferentiableAt ℝ (fun s => inv s i j) 0
  velocity : ∀ k i j, HasDerivAt (fun s => A s k i j) (q.d k i j) 0
  acceleration : ∀ a k i j, HasDerivAt (fun s => B s a k i j) (q.dd a k i j) 0
  flat : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i j,
    ricciChange (gamma (inv s) (A s)) (changeD (inv s) (A s) (B s)) i j = 0

namespace FlatCurve
variable {q : NormalData} (h : FlatCurve q)
theorem inv_rate (a i j : I) :
    DifferentiableAt ℝ (fun t => inverseD (h.inv t) (h.A t) a i j) 0 := by
  simp only [inverseD,Matrix.neg_apply,Matrix.mul_apply]
  apply DifferentiableAt.neg
  apply DifferentiableAt.fun_sum
  intro l _
  apply DifferentiableAt.mul _ (h.smooth l j)
  apply DifferentiableAt.fun_sum
  exact fun k _ => (h.smooth i k).mul (h.velocity a k l).differentiableAt

theorem change_rate (a i j k : I) :
    HasDerivAt (fun s => changeD (h.inv s) (h.A s) (h.B s) a i j k)
      (gamma 1 (q.dd a) i j k) 0 := by
  have f := rate (h.inv_rate a) h.first h.velocity i j k
  have g := rate h.smooth (A := fun s => h.B s a)
    (by rw [h.second]; rfl) (h.acceleration a) i j k
  apply (f.add g).congr_deriv
  simp [inverseD,h.first,h.center,gamma]

theorem ricci_rate (i j : I) :
    HasDerivAt (fun s => 2*ricciChange (gamma (h.inv s) (h.A s))
        (changeD (h.inv s) (h.A s) (h.B s)) i j)
      (twiceLinear 1 q.dd i j) 0 := by
  unfold twiceLinear ricciChange
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  have vel := rate h.smooth h.first h.velocity
  have pair (i j k l a b) :
      HasDerivAt (fun s => gamma (h.inv s) (h.A s) i j k * gamma (h.inv s) (h.A s) l a b)
        0 0 := by
    apply ((vel i j k).fun_mul (vel l a b)).congr_deriv
    simp [h.first,zero]
  have g := HasDerivAt.fun_sum (u := Finset.univ)
    (fun l _ => (pair k l k i j l).sub (pair j l k i k l))
  apply (((h.change_rate k i j k).sub (h.change_rate j i k k)).add g).congr_deriv
  simp

include h in
theorem linearized : twiceRicci q.dd = 0 := by
  ext i j
  have e : HasDerivAt (fun s => 2*ricciChange (gamma (h.inv s) (h.A s))
      (changeD (h.inv s) (h.A s) (h.B s)) i j) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h.flat] with s hs
    simp [hs i j]
  have t := (h.ricci_rate i j).unique e
  have k := congrFun (congrFun (principal_normal q.dd) i) j
  have w (m n : I) : deturck 1 (q.dd m) n = dBianchi q.dd m n := by
    simp [deturck,dBianchi,Matrix.one_apply,koszul]
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    ring
  simp only [of_apply,principal,t,w,Ricci5.PeriodMoments.PeriodForm.lie,
    Matrix.sub_apply,Matrix.add_apply,transpose_apply] at k
  rw [Matrix.zero_apply]
  linarith

end FlatCurve
end Variation
end Ricci5.Kummer.Projection.Tensor
