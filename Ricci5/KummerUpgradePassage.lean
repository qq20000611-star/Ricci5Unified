import Ricci5.KummerUpgradeDefect

/-! # Passing the coefficients, lower jets and principal variation to the limit -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

def variation (q : Coeff J) (i : Ix) (F : Field) (z : Y) :=
  ∑ k, ∑ j, ds i (q.A k j) z * ds k (ds j F) z

def Shifted (i : Ix) (F : Field) (s : ℝ) (z : Y) := F (slide i s z)

theorem shifted (i : Ix) (c : ContinuousWithinAt F (slab T) z) :
    Converges right T (Shifted i F) F z :=
  c.tendsto.comp (shift_lim i)

theorem variation_local (a : ∀ k j, Local T α (ds i (q.A k j)) z) (b : Second T α F z) :
    Local T α (variation q i F) z :=
  Local.total fun k => Local.total fun j => (a k j).mul ((b.space j).one k)

theorem variation_lim (k : Fraction α)
    (a : ∀ l j, First T α (q.A l j) z) (b : Second T α F z) (i : Ix) :
    Converges right T (vary q i F) (variation q i F) z := by
  refine Converges.total fun l => Converges.total fun j => ?_
  exact (diff_lim ((a l j).near.mono fun _ h => spatial_direction h i) (((a l j).one i).cont k)).mul
    (shifted i (((b.space j).one l).cont k))

theorem diff_first (k : Fraction α) (b : First T α F z) (i : Ix) :
    Converges right T (diff i F) (ds i F) z :=
  diff_lim (b.near.mono fun _ h => spatial_direction h i) ((b.one i).cont k)

theorem diff_space (k : Fraction α) (b : Second T α F z) (h : z ∈ slab T) (i j : Ix) :
    Converges right T (fun s => ds j (diff i F s)) (ds j (ds i F)) z := by
  apply (diff_first k (b.space j) i).congr _ (commute (b.smooth.self_of_nhdsWithin h).space i j)
  filter_upwards [(shift_lim i).eventually b.value.near,joint_snd.eventually b.value.near] with p a d
  exact (ds_diff a d j).symm

theorem diff_smooth (k : Fraction α) (b : ∀ᶠ y in 𝓝[slab T] z, Second T α F y) (i : Ix) :
    ∀ᶠ p in joint right T z, Smooth T (diff i F p.1) p.2 ∧
      ContinuousWithinAt (diff i F p.1) (slab T) p.2 := by
  have e : ∀ᶠ y in 𝓝[slab T] z, Smooth T F y ∧ ContinuousWithinAt F (slab T) y := by
    filter_upwards [b,self_mem_nhdsWithin] with y r m
    exact ⟨r.smooth.self_of_nhdsWithin m,r.value.zero.cont k⟩
  filter_upwards [(shift_lim i).eventually e,joint_snd.eventually e] with p a d
  exact ⟨smooth_diff a.1 d.1,cont_diff a.2 d.2⟩

end Ricci5.Upgrade
