import Ricci5.KummerUpgradeApprox

/-! # Cutoffs for compact localization with a collar of exact equality -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {I : Type*} {l : Filter I} {f g : I → Field}

open Metric
variable {r : ℝ}

namespace Box
variable (w : Box T α B q z r)

def test (w : Box T α B q z r) :=
  mask z (r:=r/4) (s:=r/3) (by linarith [w.radius]) (by linarith [w.radius])

theorem test_off (a : y ∉ closedBall z (r/3)) : w.test.u =ᶠ[𝓝 y] 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds a] with x b
  exact w.test.off _ b

theorem collar (a : y ∈ closedBall z (r/3)) :
    ∀ᶠ x in 𝓝 y, w.cutoff.u x = 1 := by
  have h : y ∈ ball z (r/2) := closedBall_subset_ball (by linarith [w.radius]) a
  filter_upwards [isOpen_ball.mem_nhds h] with x b
  exact w.cutoff.one _ (ball_subset_closedBall b)

theorem within (w : Box T α B q z r) : disk T z (r/3) ⊆ disk T z r :=
  inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith [w.radius]))

theorem restrict_disk (a : y ∈ slab T) (b : y ∉ disk T z (r/3)) :
    w.test.u =ᶠ[𝓝 y] 0 := w.test_off (fun h => b ⟨h,a⟩)

theorem trial (d : ∀ y ∈ disk T z (r/3), Smooth T F y ∧ ContinuousWithinAt F (slab T) y)
    (i : ∀ y ∈ disk T z (r/3), y.1 = 0 → F y = 0) (p : 0 < T) :
    Trial T (w.test.u * F) := by
  have h (y) (m : y ∈ slab T) (b : y ∉ disk T z (r/3)) :
      w.test.u * F =ᶠ[𝓝 y] 0 :=
    ((w.restrict_disk m b).mul (EventuallyEq.refl _ F)).trans (by simp)
  have u (x) (b : x ∈ slab T) : Smooth T (w.test.u*F) x ∧
      ContinuousWithinAt (w.test.u*F) (slab T) x := by
    by_cases e : x ∈ disk T z (r/3)
    · exact ⟨(Smooth.of_c2 (w.test.smooth.contDiffAt.of_le (by simp))).mul (d x e).1,
        w.test.smooth.continuous.continuousWithinAt.mul (d x e).2⟩
    exact ⟨(Smooth.const 0).congr (h x b e),
      continuousWithinAt_const.congr_of_eventuallyEq ((h x b e).filter_mono nhdsWithin_le_nhds)
        (h x b e).eq_of_nhds⟩
  have c : ContinuousOn (w.test.u * F) (slab T) := fun y b => (u y b).2
  refine ⟨fun x => ?_,fun _ b => (u _ b).1,c,?_⟩
  · have m : (0,x) ∈ slab T := ⟨le_rfl,p.le⟩
    by_cases b : (0,x) ∈ disk T z (r/3)
    · rw [Pi.mul_apply,i _ b rfl,mul_zero]
    exact (h _ m b).eq_of_nhds
  obtain ⟨C,k⟩ := (disk_compact T z (r/3)).exists_bound_of_continuousOn (c.mono inter_subset_right)
  refine ⟨max 0 C,fun y b => ?_⟩
  by_cases m : y ∈ disk T z (r/3)
  · rw [←Real.norm_eq_abs]; exact (k _ m).trans (le_max_right _ _)
  rw [(h y b m).eq_of_nhds,Pi.zero_apply,abs_zero]; exact le_max_left _ _

end Box

end Ricci5.Upgrade
