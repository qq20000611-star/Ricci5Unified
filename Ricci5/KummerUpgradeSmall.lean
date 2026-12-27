import Ricci5.KummerUpgradeIdentify

/-! # Solving the cutoff scalar equation inside a normalized coordinate neighborhood -/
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

theorem no_lower (I : Type*) : Lower T α (0 : (I → Tower) → I → Field) := by
  intro ε p
  refine Eventually.of_forall fun _ {_} r => ⟨0,p.le,r,le_rfl,?_,?_⟩
  · intro M U _
    rw [zero_mul]
    exact Graded.zero _ _ r.frac
  intros; simp

def Small (T α B : ℝ) (q : Coeff J) :=
  ∀ i j, Good T α (q.excess i j) ∧ Bdd (slab T) (q.excess i j) (allowance B α)

theorem solve (k : Fraction α) (t : 0 < T) (p : 0 < B) (d : T ≤ B^2) (a : Small T α B q)
    (s : Good T α F) : ∃ G, Trial T G ∧ EqOn (q.principal T G) F (slab T) ∧
      ∀ z, Second T α G z := by
  let A := fun _ : Unit => q.excess
  have r : Frozen T α B A := fun _ => a
  obtain ⟨C,_,m⟩ := r.inverse k t.le p d (no_lower Unit)
  obtain ⟨M,u⟩ := source (I:=Unit) (F:=fun _ => F) k (fun _ => s)
  obtain ⟨V,v,h,_⟩ := m u
  have j := v.par ()
  refine ⟨V () [],⟨v.start (),fun _ y => Tower.smooth k j v.nn y,
    par_continuous j le_rfl,_,j.estimates.sup [] (by decide)⟩,?_,
    fun _ => Tower.second k j v.nn t⟩
  intro z x
  rw [q.principal_eq k j v.nn t x,h _ _ x]
  simp only [Pi.add_apply,Pi.zero_apply,localize,ext_eq _ x,add_zero]
  exact add_sub_cancel_right _ _

theorem same_second (h : Second T α F z) (x : F =ᶠ[𝓝[slab T] z] G) :
    Second T α G z := by
  have near : ∀ᶠ y in 𝓝[slab T] z,
      (fun t => F (t,y.2)) =ᶠ[𝓝[Icc 0 T] y.1] (fun t => G (t,y.2)) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr x] with y a
    have c : ContinuousAt (fun t => (t,y.2)) y.1 :=
      continuousAt_id.prodMk_nhds continuousAt_const
    have b : Tendsto (fun t => (t,y.2)) (𝓝[Icc 0 T] y.1) (𝓝[slab T] y) :=
      c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w)
    exact (show F =ᶠ[𝓝[slab T] y] G from a).comp_tendsto b
  refine ⟨?_,h.value.congr x,fun i => (h.space i).congr (same_diff x i),h.time.congr ?_⟩
  · filter_upwards [h.smooth,same_spatial x,near,x] with y a b c d
    exact ⟨a.space.congr_of_eventuallyEq b.symm,a.time.congr_of_eventuallyEq c.symm d.symm⟩
  filter_upwards [near,x] with y a b
  exact a.derivWithin_eq b

end Ricci5.Upgrade
