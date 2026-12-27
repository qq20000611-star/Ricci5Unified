import Ricci5.KummerCylinderSupport

/-! # Uniform bounds for the cutoff and its first and second derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

theorem off (m : Mask z r R) (p : y ∉ closedBall z R) : m.u =ᶠ[𝓝 y] 0 :=
  (isClosed_closedBall.isOpen_compl.eventually_mem p).mono fun _ h => m.off _ h

theorem support (m : Mask z r R) (T : ℝ) : Active T m.u (disk T z R) :=
  ⟨inter_subset_right,fun y h u => ⟨Classical.byContradiction fun j => u (m.off y j),h⟩⟩

theorem support_first (m : Mask z r R) (T : ℝ) (i : Ix) :
    Active T (ds i m.u) (disk T z R) := by
  refine ⟨inter_subset_right,fun y h u => ⟨?_,h⟩⟩
  by_contra j
  exact u (by rw [(same_ds (off m j) i).eq_of_nhds,ds_zero]; rfl)

theorem support_heat (m : Mask z r R) (T : ℝ) :
    Active T (heat T m.u) (disk T z R) := by
  refine ⟨inter_subset_right,fun y h u => ⟨?_,h⟩⟩
  by_contra j
  have b (i : Ix) := (same_ds (same_ds (off m j) i) i).eq_of_nhds
  exact u (by simp [heat,(same_rate (T:=T) (off m j)).eq_of_nhds,b])

theorem heat_local (k : Fraction α) (t : 0 < T) (h : ContDiff ℝ ∞ F) :
    Local T α (heat T F) z :=
  (rate_local k t h).sub (Local.total fun i => smooth_local k (ds_smooth (ds_smooth h i) i))

theorem cutoff_bound (m : Mask z r R) (k : Fraction α) (q : 0 < ε)
    (d : UniformlyZero l f (disk T z R))
    (e : ∀ᶠ n in l, Osc (disk T z R) (f n) α ε) :
    ∀ᶠ n in l, Holder (slab T) α (m.u*f n) (2*ε) := by
  have b : Good T α m.u := ⟨_,support m T,disk_compact _ _ _,
    fun _ _ => ⟨smooth_local k m.smooth,contDiffAt_id⟩⟩
  obtain ⟨M,p,_,o⟩ := Ready.bounded b k
  have a : Bdd (slab T) m.u 1 := fun y _ => (abs_of_nonneg (m.nonneg y)).trans_le (m.bounded y)
  obtain ⟨δ,u,_,w⟩ := margin p q
  filter_upwards [d _ u,d _ q,e] with n i j h
  have s := (supported_mul (support m T) zero_le_one u.le p q.le a o i h).2
  have v := (supported_mul (support m T) zero_le_one q.le p q.le a o j h).1
  exact ⟨v.mono (by linarith),s.mono (by linarith)⟩

end Ricci5.Cylinder
