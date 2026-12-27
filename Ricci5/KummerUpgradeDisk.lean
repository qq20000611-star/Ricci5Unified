import Ricci5.KummerUpgradeBlend

/-! # Choice of a small spacetime ball and adaptation to the whole slab -/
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

def disk (T : ℝ) (z : Y) (r : ℝ) := closedBall z r ∩ slab T

theorem disk_compact (T : ℝ) (z : Y) (r : ℝ) : IsCompact (disk T z r) :=
  (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage continuous_fst)

theorem disk_nhds (d : 0 < r) : disk T z r ∈ 𝓝[slab T] z :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ d)) self_mem_nhdsWithin

def Elliptic (T α : ℝ) (q : Coeff J) (z : Y) :=
  pos q z ∧ ∀ i j, Local T α (q.A i j) z

structure Box (T α B : ℝ) (q : Coeff J) (z : Y) (r : ℝ) : Prop where
  radius : 0 < r
  elliptic : ∀ y ∈ disk T z r, Elliptic T α q y
  small : ∀ y ∈ disk T z r, ∀ i j, |q.excess i j y| ≤ allowance B α

theorem choose_box (k : Fraction α) (b : 0 < B) (m : z ∈ slab T)
    (a : ∀ᶠ y in 𝓝[slab T] z, Elliptic T α q y)
    (e : ∀ i j, q.excess i j z = 0) {P : Y → Prop} (g : ∀ᶠ y in 𝓝[slab T] z, P y) :
    ∃ r, Box T α B q z r ∧ ∀ y ∈ disk T z r, P y := by
  have v := mem_of_mem_nhdsWithin m a
  have w : ∀ᶠ y in 𝓝[slab T] z, ∀ i j, |q.excess i j y| ≤ allowance B α := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have t : Local T α (q.excess i j) z := (v.2 i j).sub (Local.const _)
    exact (t.cont k).abs.eventually (ge_mem_nhds (by
      change |q.excess i j z| < _
      rw [e,abs_zero]; exact allow_pos k b))
  obtain ⟨s,d,l⟩ := Metric.mem_nhdsWithin_iff.mp (a.and (w.and g))
  have i : disk T z (s/2) ⊆ ball z s ∩ slab T :=
    inter_subset_inter_left _ (closedBall_subset_ball (by linarith))
  exact ⟨s/2,⟨by positivity,fun _ u => (l (i u)).1,fun _ u => (l (i u)).2.1⟩,
    fun _ u => (l (i u)).2.2⟩

namespace Box
variable (w : Box T α B q z r)

def cutoff (w : Box T α B q z r) := mask z (r:=r/2) (s:=r) (by linarith [w.radius]) (by linarith [w.radius])

def wide (w : Box T α B q z r) := blend q w.cutoff.u

theorem small_wide (k : Fraction α) (b : 0 < B) : Small T α B w.wide := by
  intro i j
  rw [wide,blend_def]
  have e : Active T (fun x => w.cutoff.u x * q.excess i j x) (disk T z r) := by
    refine ⟨inter_subset_right,fun y h g => ⟨?_,h⟩⟩
    by_contra f
    apply g; simp [w.cutoff.off _ f]
  refine ⟨⟨_,e,disk_compact _ _ _,fun y u => ⟨?_,contDiffAt_id⟩⟩,?_⟩
  · exact (smooth_local k w.cutoff.smooth).mul
      (((w.elliptic y u).2 i j).sub (Local.const _))
  intro y h
  by_cases a : y ∈ closedBall z r
  · rw [abs_mul,abs_of_nonneg (w.cutoff.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.cutoff.bounded _)).trans (w.small y ⟨a,h⟩ i j)
  simpa [w.cutoff.off _ a] using (allow_pos k b).le

theorem adapted (k : Fraction α) (b : 0 < B) : Adapted T w.wide := by
  intro y h
  constructor
  · by_cases a : y ∈ closedBall z r
    · exact pos_blend (w.elliptic y ⟨a,h⟩).1 (w.cutoff.nonneg _) (w.cutoff.bounded _)
    exact blend_off _ (w.cutoff.off _ a)
  intro i
  have m := ((w.small_wide k b i i).2 _ h)
  rw [Coeff.excess,ite_eq_left rfl] at m
  have p : allowance B α ≤ 1/200 := by
    unfold allowance
    have l := roughCost_one b k
    gcongr; linarith
  linarith [(le_abs_self _).trans (m.trans p)]

end Box

end Ricci5.Upgrade
