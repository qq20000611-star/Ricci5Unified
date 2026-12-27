import Ricci5.KummerParametrixNonlocal

/-! # From continuous coordinate derivatives to a Fréchet derivative -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def grad (b : Ix → ℝ) : E →L[ℝ] ℝ := ∑ i, b i • EuclideanSpace.proj i

theorem grad_apply (b : Ix → ℝ) (x : E) : grad b x = ∑ i, b i * x i := by
  simp [grad]

@[simp] theorem grad_e (b : Ix → ℝ) (i : Ix) : grad b (e i) = b i := by
  simp [grad_apply,e]

theorem vec_expand (A : E →L[ℝ] ℝ) (x : E) :
    A x = ∑ i, A (e i) * x i := by
  conv => lhs; arg 2; rw [←move_full x]
  simp [move,coord,mul_comm]

theorem varying {d : Ix → Field} (a : ∀ i, Spatial i F (d i) t)
    (c : ∀ i, ContinuousAt (fun y => d i (t,y)) x) :
    HasFDerivAt (fun y => F (t,y)) (grad fun i => d i (t,x)) x := by
  let A := grad (fun i => d i (t,x))
  have b (i : Ix) : Spatial i (fun z => A z.2) (fun _ => d i (t,x)) t := by
    intro y
    simpa [A] using! ((hasDerivAt_id' (0:ℝ)).mul_const (d i (t,x))).const_add (A y)
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  have h : ∀ᶠ y in 𝓝 x, ∀ i, |d i (t,y)-d i (t,x)| < ε/5 :=
    eventually_all.mpr fun i => by
      filter_upwards [(c i) (Metric.ball_mem_nhds _ (show 0 < ε/5 by positivity))] with y a
      exact (Real.dist_eq _ _).symm.trans_lt a
  obtain ⟨r,o,k⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/6 by positivity)] with y u
  rw [Metric.mem_ball,dist_eq_norm] at u
  have q := space_mean (fun i => (a i).sub (b i)) (show 0 ≤ ε/5 by positivity)
    (le_refl ‖y-x‖) (fun i v j => (k (show dist v x < r by
      rw [dist_eq_norm]; linarith) i).le)
  simp only [Pi.sub_apply] at q
  change ‖F (t,y)-F (t,x)-A (y-x)‖ ≤ _
  rw [map_sub,Real.norm_eq_abs,sub_sub_sub_comm]
  exact q.trans_eq (by ring)

end Ricci5.AtlasHeat
