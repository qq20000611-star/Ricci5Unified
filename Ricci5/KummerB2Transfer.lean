import Ricci5.KummerB2Schauder
import Ricci5.KummerB2Composition

/-! # Scaled covector fields in the coordinates of a local limit -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

open Schauder Schauder.SecondOrder

open ChartCompactness

variable [shape : FlatShape]
theorem Degree.ball (h : Degree R 2 u) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C, ∀ w, OnBall (u w) 0 r half C := by
  have V : Values R u := fun j => (h j).basic.value
  obtain ⟨K,k,b⟩ := Val.finite V hr
  obtain ⟨L,l,c⟩ := Val.finite (fun ij : IX × IX =>
    ((h ij.2).derivative ij.1).basic.value) hr
  obtain ⟨M,m,e⟩ := Bounded.finite (fun t : IX × IX × IX =>
    (((h t.2.2).derivative t.2.1).derivative t.1).basic) hr
  obtain ⟨_,a⟩ := h.regular.field V hr
  let C := max K (max (4*L) (16*M))
  have v₁ : K ≤ C := le_max_left _ _
  have v₂ : 4*L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have v₃ : 16*M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hit := closedBall_subset_ball (x := (0:X)) hr.2
  refine ⟨C,fun w => ⟨?_,fun _ hx => (a w).smooth_two (hit hx),?_,?_,?_⟩⟩
  · exact fun x hx => ((pi_norm_le_iff_of_nonneg k).mpr
      (fun j => by rw [Real.norm_eq_abs]; exact b j w x hx)).trans v₁
  · intro x hx
    apply le_trans _ v₂
    apply op_matrix l
    intro i j
    rw [(a w).first (hit hx)]
    exact c (i,j) w x hx
  · intro x hx
    apply le_trans _ v₃
    apply op_tensor m
    intro k i j
    rw [(a w).second (hit hx)]
    exact (e (k,i,j)).value w x hx
  intro x hx y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right v₃ (by positivity))
  exact (a w).hessian_osc (hit hx) (hit hy) m fun j i k => (e (k,i,j)).osc w x hx y hy

omit shape in
theorem shiftF {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : X → Y} {p x : X}
    (h : DifferentiableAt ℝ v (x-p)) :
    fderiv ℝ (fun y => v (y-p)) x = fderiv ℝ v (x-p) := by
  have a := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const p
  exact (h.hasFDerivAt.comp x a).fderiv

omit shape in
theorem move_ball {v F : X → X} {C : ℝ} {p : X} (a : OnBall v 0 r half C)
    (b : r < R) (e : ∀ x ∈ ball (0:X) R, F (x+p) = v x) : OnBall F p r half C := by
  have hit {x} (hx : x ∈ closedBall p r) : x-p ∈ closedBall (0:X) r := by
    simpa [mem_closedBall,dist_eq_norm] using hx
  have eq {x} (hx : x ∈ closedBall p r) : F =ᶠ[𝓝 x] fun z => v (z-p) := by
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball b hx)] with y hy
    simpa using e (y-p) (by simpa [mem_ball,dist_eq_norm] using hy)
  have one {x} (hx : x ∈ closedBall p r) : fderiv ℝ F x = fderiv ℝ v (x-p) :=
    (eq hx).fderiv_eq.trans (shiftF ((a.reg _ (hit hx)).differentiableAt (by norm_num)))
  have two {x} (hx : x ∈ closedBall p r) :
      fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ v) (x-p) := by
    have k := a.reg _ (hit hx)
    have l : fderiv ℝ F =ᶠ[𝓝 x] fun z => fderiv ℝ v (z-p) := by
      filter_upwards [(eq hx).fderiv (𝕜:=ℝ),
        (continuousAt_id.sub (continuousAt_const (y:=p))).eventually
          (k.eventually (by norm_num))] with y ey ky
      exact ey.trans (shiftF (ky.differentiableAt (by norm_num)))
    exact l.fderiv_eq.trans (shiftF ((k.fderiv_right (m:=1) (by norm_num)).differentiableAt
      (by norm_num)))
  constructor
  · intro x hx; rw [(eq hx).self_of_nhds]; exact a.value _ (hit hx)
  · intro x hx
    exact ((a.reg _ (hit hx)).comp x (contDiffAt_id.sub (contDiffAt_const (c:=p)))).congr_of_eventuallyEq
      (eq hx)
  · intro x hx; rw [one hx]; exact a.grad _ (hit hx)
  · intro x hx; rw [two hx]; exact a.second _ (hit hx)
  intro x hx y hy
  rw [two hx,two hy,← dist_sub_right x y p]
  exact a.osc _ (hit hx) _ (hit hy)

/-- Rescaled transition maps and their covector matrices on a compact
subchart of a limiting coordinate system. The matrix includes the ratio
of the weights, which are constant in each scaled chart. -/
structure Transfer {ι V : Type*} (R : ℝ) (base : ℕ → ι → V → X → X)
    (lift : ℕ → V → X → X) (p : X) where
  d : ℝ
  s : ℝ
  pos : 0 < d
  sub : s ∈ Ioo (0:ℝ) R
  index : ℕ → ι
  map : ℕ → X → X
  B : ℕ → X → Mx
  chart : Degree d 2 map
  matrix : ∀ j k, Order d 2 (fun n x => B n x j k)
  hit : ∀ n, MapsTo (map n) (ball 0 d) (closedBall 0 s)
  transition : ∀ᶠ n in atTop, ∀ v x, x ∈ ball (0:X) d →
    lift n v (x+p) = B n x *ᵥ base n (index n) v (map n x)

def Identified {ι V : Type*} (R : ℝ) (base : ℕ → ι → V → X → X)
    (S : Set X) (lift : ℕ → V → X → X) :=
  ∀ p ∈ S, Nonempty (Transfer R base lift p)

theorem Identified.bounds {ι V : Type*} {base : ℕ → ι → V → X → X} {S : Set X}
    {lift : ℕ → V → X → X} (e : Identified R base S lift) {v : ℕ → V}
    (h : Degree R 2 (fun t : ℕ × ι => base t.1 t.2 (v t.1))) :
    OpenC2Bounds S (fun n => lift n (v n)) := by
  apply open_of_local (α:=half) (by norm_num [half])
  intro p hp
  obtain ⟨t⟩ := e p hp
  have b : Degree t.d 2 (fun n x => t.B n x *ᵥ base n (t.index n) (v n) (t.map n x)) := by
    intro j
    refine Order.sum (F := fun (n:ℕ) x i => t.B n x j i * base n (t.index n) (v n) (t.map n x) i) ?_
    intro i
    exact (t.matrix j i).mul
      (((h i).comp (fun n => (n,t.index n))).pull t.chart le_rfl t.sub t.hit)
  obtain ⟨C,c⟩ := b.ball (r := t.d/2) ⟨half_pos t.pos,half_lt_self t.pos⟩
  exact ⟨_,C,half_pos t.pos,t.transition.mono fun n hn =>
    move_ball (c n) (half_lt_self t.pos) (hn (v n))⟩

end Ricci5.Kummer.AxialGauge
