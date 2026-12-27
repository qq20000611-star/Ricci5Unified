import Ricci5.KummerOuterModeParity

/-! # Leading homogeneous term along lines through a collapse event -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def slopeFactor (a : ℝ) (i : Ix) : ℝ := if i=0 then -Real.sin a else 1
def dominant (a s : ℝ) (p : Multi) := factor s a * ∏ i, slopeFactor a i ^ p i
def ray (A : E ≃L[ℝ] E) (a : ℝ) (x : Ix → ℝ) (r : ℝ) :=
  A.symm (axisPt a + r • (WithLp.toLp 2 x : E))

theorem dominant_ne (h : a ∈ Set.Ioo 0 Real.pi) (s : ℝ) (p : Multi) :
    dominant a s p ≠ 0 := by
  have q := (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  apply mul_ne_zero
  · unfold factor; split <;> simp [q]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (by unfold slopeFactor; split <;> simp [q])

theorem angle_limit (a : ℝ) (x : Ix → ℝ) (i : Ix) :
    Tendsto (fun r : ℝ => angle a i (axisPt a i + r * x i) / r) (𝓝[>] 0)
      (𝓝 (slopeFactor a i * x i)) := by
  have u : HasDerivAt (fun r : ℝ => angle a i (axisPt a i+r*x i))
      (slopeFactor a i * x i) 0 := by
    have b := ((hasDerivAt_id' (0:ℝ)).mul_const (x i)).const_add (axisPt a i)
    by_cases j : i=0
    · simpa only [angle,j,ite_true,slopeFactor,axisPt,e,PiLp.smul_apply,PiLp.single_apply,
        smul_eq_mul,mul_one,one_mul,zero_mul,add_zero] using! (b.cos.sub_const (Real.cos a))
    simpa [angle,j,Ne.symm j,slopeFactor,axisPt,e] using! b.sin
  have g : angle a i (axisPt a i) = 0 := by
    by_cases j : i=0 <;> simp [angle,j,axisPt,e]
  simpa only [zero_add,zero_mul,add_zero,g,sub_zero,smul_eq_mul,div_eq_inv_mul] using!
    (hasDerivAt_iff_tendsto_slope_zero.mp u).mono_left (nhdsGT_le_nhdsNE _)

theorem ray_leading (A : E ≃L[ℝ] E) (a s : ℝ) (p : Multi) (x : Ix → ℝ) :
    Tendsto (fun r : ℝ => mode A a s p (ray A a x r) / r ^ weightOf p) (𝓝[>] 0)
      (𝓝 (dominant a s p * ∏ i, x i ^ p i)) := by
  have l : Tendsto (fun r : ℝ => factor s (a+r*x 0)) (𝓝[>] 0) (𝓝 (factor s a)) := by
    have q : Continuous (fun r : ℝ => factor s (a+r*x 0)) := by
      unfold factor; split <;> fun_prop
    simpa using! (q.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have b := l.mul (tendsto_finsetProd (f:=fun i r => (angle a i (axisPt a i + r*x i)/r)^p i)
    (a:=fun i => (slopeFactor a i*x i)^p i) Finset.univ (fun i _ => (angle_limit a x i).pow _))
  have t : axisPt a 0 = a := by simp [axisPt,e]
  simpa only [ray,mode,ContinuousLinearEquiv.apply_symm_apply,PiLp.add_apply,PiLp.smul_apply,
    WithLp.ofLp_toLp,smul_eq_mul,t,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,
    dominant,weightOf,mul_pow,Finset.prod_mul_distrib,mul_assoc,← mul_div_assoc] using! b

end Ricci5.Outer
