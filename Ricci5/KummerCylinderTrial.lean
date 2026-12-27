import Ricci5.KummerCylinderMask

/-! # Classical heat problems obtained by localization on a disk -/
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

theorem masked_support (m : Mask z r R) (d : y ∈ slab T) (e : y ∉ disk T z R) :
    m.u =ᶠ[𝓝 y] 0 := off m (fun h => e ⟨h,d⟩)

theorem trial (w : Mask z r R) (d : ∀ y ∈ disk T z R, Smooth T F y ∧ ContinuousWithinAt F (slab T) y)
    (i : ∀ y ∈ disk T z R, y.1 = 0 → F y = 0) (p : 0 < T) :
    Trial T (w.u * F) := by
  have h (y) (m : y ∈ slab T) (b : y ∉ disk T z R) :
      w.u * F =ᶠ[𝓝 y] 0 :=
    ((masked_support w m b).mul (EventuallyEq.refl _ F)).trans (by simp)
  have u (x) (b : x ∈ slab T) : Smooth T (w.u*F) x ∧
      ContinuousWithinAt (w.u*F) (slab T) x := by
    by_cases e : x ∈ disk T z R
    · exact ⟨(Smooth.of_c2 (w.smooth.contDiffAt.of_le (by simp))).mul (d x e).1,
        w.smooth.continuous.continuousWithinAt.mul (d x e).2⟩
    exact ⟨(Smooth.const 0).congr (h x b e),
      continuousWithinAt_const.congr_of_eventuallyEq ((h x b e).filter_mono nhdsWithin_le_nhds)
        (h x b e).eq_of_nhds⟩
  have c : ContinuousOn (w.u * F) (slab T) := fun y b => (u y b).2
  refine ⟨fun x => ?_,fun _ b => (u _ b).1,c,?_⟩
  · have m : (0,x) ∈ slab T := ⟨le_rfl,p.le⟩
    by_cases b : (0,x) ∈ disk T z R
    · rw [Pi.mul_apply,i _ b rfl,mul_zero]
    exact (h _ m b).eq_of_nhds
  obtain ⟨C,k⟩ := (disk_compact T z R).exists_bound_of_continuousOn (c.mono inter_subset_right)
  refine ⟨max 0 C,fun y b => ?_⟩
  by_cases m : y ∈ disk T z R
  · rw [←Real.norm_eq_abs]; exact (k _ m).trans (le_max_right _ _)
  rw [(h y b m).eq_of_nhds,Pi.zero_apply,abs_zero]; exact le_max_left _ _


def commutator (T : ℝ) (H F : Field) : Field :=
  heat T H * F - ∑ i, (ds i H * ds i F + ds i H * ds i F)

theorem heat_mul (a : Smooth T H y) (b : Smooth T F y) (t : 0 < T) (d : y ∈ slab T) :
    heat T (H*F) y = (H * heat T F + commutator T H F) y := by
  simp only [commutator,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,heat,
    a.rate_mul b t d,a.d2_mul b,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib]
  ring

theorem heat_mask (m : Mask z r R) (t : 0 < T) (b : ∀ y ∈ disk T z R, Smooth T F y) :
    EqOn (heat T (m.u*F)) (m.u * heat T F + commutator T m.u F) (slab T) := by
  intro y h
  by_cases d : y ∈ disk T z R
  · exact heat_mul (Smooth.of_c2 (m.smooth.contDiffAt.of_le (by simp))) (b y d) t h
  have a := masked_support m h d
  have e : m.u*F =ᶠ[𝓝 y] 0 := (a.mul (EventuallyEq.refl _ F)).trans (by simp)
  have g (i) := (same_ds (same_ds a i) i).eq_of_nhds
  have j (i) := (same_ds (same_ds e i) i).eq_of_nhds
  have l (i) := (same_ds a i).eq_of_nhds
  simp [commutator,heat,Finset.sum_apply,g,j,l,a.eq_of_nhds,
    (same_rate (T:=T) a).eq_of_nhds,(same_rate (T:=T) e).eq_of_nhds]

end Ricci5.Cylinder
