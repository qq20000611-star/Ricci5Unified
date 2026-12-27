import Ricci5.KummerUpgradeTest

/-! # A local regularity gain from convergence of the lower derivatives and the parabolic defect -/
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

variable {I : Type*} {l : Filter I} {f g : I → Field}

open Metric
variable {r : ℝ}

namespace Box
variable (w : Box T α B q z r)

variable [l.NeBot] (k : Fraction α) (p : 0 < T) (b : 0 < B) (e : T ≤ B^2)
  (a : ∀ y ∈ disk T z r, Data l T α q f F G y)
  (i : ∀ᶠ m in l, ∀ y ∈ disk T z r, y.1 = 0 → f m y = 0)

theorem principal_same (q : Coeff J) (h : z ∈ slab T) (a : F =ᶠ[𝓝[slab T] z] G) :
    q.principal T F z = q.principal T G z := by
  have b (i j : Ix) := (same_diff (same_diff a j) i).self_of_nhdsWithin h
  have c : Tendsto (fun t => (t,z.2)) (𝓝[Icc 0 T] z.1) (𝓝[slab T] z) :=
    (show ContinuousAt (fun t => (t,z.2)) z.1 from
      continuousAt_id.prodMk_nhds continuousAt_const).continuousWithinAt.tendsto_nhdsWithin
        (fun _ x => x)
  have r : rate T F z = rate T G z := (a.comp_tendsto c).derivWithin_eq
    (a.self_of_nhdsWithin h)
  simp only [Coeff.principal,r,b]

theorem forcing_one (q : Coeff J) (T : ℝ) (h : H =ᶠ[𝓝 z] (1:Field)) :
    forcing T q H F G z = G z := by
  have u (i : Ix) : ds i (1:Field) = 0 := by
    funext z; change fderiv ℝ (fun _ : E => (1:ℝ)) _ _ = _; simp
  have t : rate T (1:Field) z = 0 := by
    change derivWithin (fun _ => (1:ℝ)) _ _ = 0; simp
  have b (i j : Ix) := (same_ds (same_ds h j) i).eq_of_nhds
  simp [forcing,Coeff.principal,Coeff.cross,h.eq_of_nhds,(same_rate (T:=T) h).eq_of_nhds,
    b,fun i => (same_ds h i).eq_of_nhds,u,t]

include w k p a

omit [l.NeBot] in
theorem source :
    Good T α (forcing T q w.test.u F G) := by
  refine ⟨disk T z (r/3),⟨inter_subset_right,?_⟩,disk_compact _ _ _,?_⟩
  · intro y h j
    by_contra d
    exact j (forcing_off T q (w.restrict_disk h d) F G)
  intro y g
  have m := a y (w.within g)
  exact ⟨m.elliptic.holder k w.test.smooth p m.first m.source,contDiffAt_id⟩

include b e i

theorem gain (hz : z ∈ slab T) : Second T α F z ∧ q.principal T F z = G z := by
  obtain ⟨V,v,r',s⟩ := solve k p b e (w.small_wide k b) (w.source k p a)
  let H := forcing T q w.test.u F G
  let g := fun m => w.test.u * f m
  have d := disk_compact T z (r/3)
  have u : disk T z (r/3) ⊆ slab T := inter_subset_right
  have m (y) (j : y ∈ disk T z (r/3)) := a y (w.within j)
  have c : ContinuousOn H (disk T z (r/3)) := fun y j =>
    (((m y j).elliptic.holder k w.test.smooth p (m y j).first (m y j).source).cont k).mono u
  have t : ∀ᶠ m in l, Trial T (g m) := by
    filter_upwards [i,joint_compact (l:=l) (P:=fun i y => Smooth T (f i) y ∧ ContinuousWithinAt (f i) (slab T) y) d u (fun y j => (m y j).approx.smooth)] with j o l
    exact w.trial l (fun y x => o y (w.within x)) p
  have x : ∀ y ∈ disk T z (r/3),
      Converges l T (fun j => w.wide.principal T (g j)) H y := by
    intro y h
    apply ((m y h).elliptic.limit k w.test.smooth p (m y h).approx).congr _ rfl
    filter_upwards [joint_snd.eventually (mem_nhdsWithin_of_mem_nhds (w.collar h.1))] with v l
    exact (retain q (G:=w.cutoff.u) l _).symm
  have off : ∀ᶠ j in l, ∀ y ∈ slab T, y ∉ disk T z (r/3) → w.wide.principal T (g j) y = H y := by
    filter_upwards with j y h n
    exact (principal_off T _ (w.restrict_disk h n) _).trans
      (forcing_off T _ (w.restrict_disk h n) _ _).symm
  have y (x) (d : x ∈ slab T) :
      Tendsto (fun j => g j x) l (𝓝 ((w.test.u * F) x)) := by
    by_cases h : x ∈ disk T z (r/3)
    · exact ((m x h).approx.value.point d).const_mul _
    simp [g,show w.test.u x = 0 from (w.restrict_disk d h).eq_of_nhds]
  have o := identify (w.adapted k b) p v r' c d u t x off y
  have one : w.test.u =ᶠ[𝓝 z] (1:Field) := by
    filter_upwards [closedBall_mem_nhds z (by linarith [w.radius] : 0 < r/4)] with y h
    exact w.test.one _ h
  have eq : V =ᶠ[𝓝[slab T] z] F := by
    filter_upwards [one.filter_mono (nhdsWithin_le_nhds (s:=slab T)),self_mem_nhdsWithin] with j m r
    rw [←o r,Pi.mul_apply,m,Pi.one_apply,one_mul]
  refine ⟨same_second (s z) eq,?_⟩
  have l := w.cutoff.one z (mem_closedBall_self (by linarith [w.radius]))
  exact (principal_same q hz eq).symm.trans
    ((retain q l V).symm.trans ((r' hz).trans (forcing_one q T one)))

end Box

end Ricci5.Upgrade
