import Ricci5.KummerOrbitDiskStep

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instDiskOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {S : Set Labels} {R : ℝ} {n : ℕ}
    {P : Labels → C2 → WedgeRows} {B : Labels → C2 → Two}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def DiskOrder (S : Set Labels) (R : ℝ) (n : ℕ) (f : Labels → C2 → E) : Prop :=
  ∀ l : List C2, l.length ≤ n → ∀ r ∈ Ioo (0:ℝ) R,
    DiskSmooth S r (fun u => jetList l (f u))

theorem DiskOrder.lower {f : Labels → C2 → E} (h : DiskOrder S R (n+1) f) :
    DiskOrder S R n f :=
  fun l hl => h l (hl.trans (Nat.le_succ n))

theorem DiskOrder.dir {f : Labels → C2 → E} (h : DiskOrder S R (n+1) f) (v : C2) :
    DiskOrder S R n (fun u => along v (f u)) :=
  fun l hl => h (v::l) (by simpa using hl)

theorem disk_rows_dir {A : C2 → WedgeRows} {f : C2 → Two} {x : C2}
    (p : ContDiffAt ℝ ∞ A x) (c : ContDiffAt ℝ ∞ f x) (v : C2) (l : List C2) :
    jetList l (along v (applyRows A f)) x =
      jetList l (applyRows A (along v f)) x + jetList l (applyRows (along v A) f) x := by
  have eq : along v (applyRows A f) =ᶠ[𝓝 x]
      applyRows A (along v f) + applyRows (along v A) f := by
    filter_upwards [(p.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y a b
    change fderiv ℝ (fun z => A z (f z)) y v = A y (fderiv ℝ f y v) + fderiv ℝ A y v (f y)
    rw [fderiv_clm_apply (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)]
    rfl
  exact (jet_germ l eq).self_of_nhds.trans (jet_add l
    (p.clm_apply (jet_smooth [v] c)) ((jet_smooth [v] p).clm_apply c))

theorem DiskOrder.rows (h : DiskOrder S R n B) (op : IsOpen S)
    (reg : DiskJoint S R P)
    (sm : ∀ u ∈ S, ∀ x ∈ ball (0:C2) R, ContDiffAt ℝ ∞ (B u) x) :
    DiskOrder S R n (fun u => applyRows (P u) (B u)) := by
  induction n generalizing B P with
  | zero =>
    intro l hl r hr
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact (h [] le_rfl r hr).apply (A:=P) op
      (fun u hu x hx => reg u hu x (closedBall_subset_closedBall hr.2.le hx))
  | succ n ih =>
    intro l hl r hr
    cases l with
    | nil =>
      exact (h [] (by simp) r hr).apply (A:=P) op
        (fun u hu x hx => reg u hu x (closedBall_subset_closedBall hr.2.le hx))
    | cons v l =>
      have le : l.length ≤ n := by simpa using hl
      have a := ih (h.dir v) reg (fun u hu x hx => jet_smooth [v] (sm u hu x hx))
      have d := ih h.lower (reg.along v) sm
      apply ((a l le r hr).add (d l le r hr)).congr
      intro u hu x hx
      have m := closedBall_subset_ball hr.2 hx
      exact (disk_rows_dir (reg.spatial _ hu _ (ball_subset_closedBall m)) (sm u hu x m) v l).symm

theorem DiskSymbol.mono (h : DiskSymbol S R P) {r : ℝ} (le : r ≤ R) : DiskSymbol S r P := by
  obtain ⟨ε,C,ep,cp,d⟩ := h.bound
  exact ⟨h.op,fun u hu x hx => h.reg u hu x (closedBall_subset_closedBall le hx),
    ε,C,ep,cp,fun u hu x hx => d u hu x (closedBall_subset_closedBall le hx)⟩

/-- Differentiation of the local equation loses no parameter orders. The
source may be nonzero, allowing further spatial differentiations. -/
theorem DiskSymbol.orders (h : DiskSymbol S R P) (n : ℕ)
    (flat : ∀ u ∈ S, FlatSystem 0 (ball (0:C2) R) (B u))
    (base : ∀ r ∈ Ioo (0:ℝ) R, DiskSmooth S r B)
    (src : DiskOrder S R n (fun u => applyRows (P u) (B u))) :
    DiskOrder S R n B := by
  induction n generalizing B with
  | zero =>
    intro l hl
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact base
  | succ n ih =>
    have reg : DiskJoint S R P := h.reg
    have small := ih flat base src.lower
    intro l hl
    cases l with
    | nil => exact base
    | cons v l =>
      have db : ∀ r ∈ Ioo (0:ℝ) R, DiskSmooth S r (fun u => along v (B u)) := by
        intro r hr
        obtain ⟨t,lt,rt⟩ := exists_between hr.2
        have ht : t ∈ Ioo (0:ℝ) R := ⟨hr.1.trans lt,rt⟩
        exact (h.mono rt.le).step hr.1 lt
          (fun u hu x hx => flat u hu x (closedBall_subset_ball rt hx))
          (base t ht) v (src [v] (by simp) t ht)
      have dc : ∀ u ∈ S, FlatSystem 0 (ball (0:C2) R) (along v (B u)) :=
        fun u hu => (flat u hu).direction isOpen_ball v
      have lo := small.rows h.op (reg.along v) (fun u hu x hx => (flat u hu x hx).1)
      have ds : DiskOrder S R n (fun u => applyRows (P u) (along v (B u))) := by
        intro k hk r hr
        apply (((src.dir v) k hk r hr).sub (lo k hk r hr)).congr
        intro u hu x hx
        have m := closedBall_subset_ball hr.2 hx
        exact sub_eq_of_eq_add (disk_rows_dir (reg.spatial _ hu _ (ball_subset_closedBall m))
          (flat u hu x m).1 v k)
      exact ih dc db ds l (by simpa using hl)


theorem DiskSymbol.homogeneous (h : DiskSymbol S R P)
    (flat : ∀ u ∈ S, FlatSystem 0 (ball (0:C2) R) (B u))
    (base : ∀ r ∈ Ioo (0:ℝ) R, DiskSmooth S r B)
    (ker : ∀ u ∈ S, ∀ x ∈ ball (0:C2) R, P u x (B u x) = 0)
    (n : ℕ) : DiskOrder S R n B := by
  apply h.orders n flat base
  intro l _ r hr
  refine ⟨fun _ => 0,contDiffOn_const,?_⟩
  intro u hu
  filter_upwards [Lp.coeFn_zero Period 2 (diskMeasure r),ae_restrict_mem measurableSet_closedBall]
    with x hx mx
  have e : applyRows (P u) (B u) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hr.2 mx)]
      with y hy using ker u hu y hy
  rw [hx,(jet_germ l e).self_of_nhds,jet_zero]

end Ricci5.Kummer.Forms.IndependentMarking
