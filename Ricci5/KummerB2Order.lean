import Ricci5.KummerB2Local

/-! # The algebra of uniformly bounded spatial jets -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

def Agree (R : ℝ) (f g : Ω → X → ℝ) :=
  ∀ w x, x ∈ ball (0:X) R → f w x = g w x

theorem Agree.near (e : Agree R f g) (w) {x} (hx : x ∈ ball (0:X) R) :
    f w =ᶠ[𝓝 x] g w := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (e w)

theorem Smooth.congr (h : Smooth R f) (e : Agree R f g) : Smooth R g :=
  fun w x hx => (h w x hx).congr_of_eventuallyEq (e.near w hx).symm

structure Order (R : ℝ) (n : ℕ) (f : Ω → X → ℝ) : Prop where
  smooth : Smooth R f
  bound : ∀ l : List IX, l.length ≤ n → Bounded R half (jet f l)

def Uniform (R : ℝ) (f : Ω → X → ℝ) := ∀ n, Order R n f

theorem jet_part (i : IX) (l) (f : Ω → X → ℝ) : jet (part f i) l = jet f (l++[i]) := by
  funext w; rw [jet,jet,diff_append]; rfl

theorem part_jet (i : IX) (l) (f : Ω → X → ℝ) : part (jet f l) i = jet f (i::l) := rfl

theorem Smooth.jet_part (h : Smooth R f) (i : IX) (l) :
    Agree R (AxialGauge.jet (AxialGauge.part f i) l) (AxialGauge.part (AxialGauge.jet f l) i) :=
  fun w _ hx => diff_commute isOpen_ball (h w) hx l i

namespace Order

theorem basic (h : Order R n f) : Bounded R half f := h.bound [] (Nat.zero_le _)
theorem mono (h : Order R n f) (e : m ≤ n) : Order R m f :=
  ⟨h.smooth,fun l d => h.bound l (d.trans e)⟩

theorem congr (h : Order R n f) (e : Agree R f g) : Order R n g :=
  ⟨h.smooth.congr e,fun l d => (h.bound l d).congr fun w _ hx =>
    (diff_germ (e.near w hx) l).self_of_nhds⟩

theorem derivative (h : Order R (n+1) f) (i) : Order R n (part f i) := by
  refine ⟨h.smooth.part i,fun l d => ?_⟩
  rw [jet_part]
  exact h.bound _ (by simpa using d)

theorem zero (h : Smooth R f) (b : Bounded R half f) : Order R 0 f := by
  refine ⟨h,fun l d => ?_⟩
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero d)]
  exact b

theorem succ (h : Smooth R f) (b : Bounded R half f)
    (g : ∀ i, Order R n (part f i)) : Order R (n+1) f := by
  refine ⟨h,fun l d => ?_⟩
  cases l with
  | nil => exact b
  | cons i l =>
    apply ((g i).bound l (by simpa using d)).congr
    exact h.jet_part i l

theorem step (h : Smooth R f) (b : Val R f) (g : ∀ i, Order R n (part f i)) :
    Order R (n+1) f :=
  succ h (b.holder h (fun i => (g i).basic.value) (by norm_num [half])
    (by norm_num [half])) g

theorem comp (h : Order R n f) (φ : Λ → Ω) : Order R n (fun i => f (φ i)) :=
  ⟨fun i => h.smooth (φ i),fun l d => (h.bound l d).comp φ⟩

theorem add (h : Order R n f) (k : Order R n g) : Order R n (fun w x => f w x + g w x) := by
  induction n generalizing f g with
  | zero =>
    exact zero (fun w x hx => (h.smooth w x hx).add (k.smooth w x hx)) (h.basic.add k.basic)
  | succ n ih =>
    apply succ (fun w x hx => (h.smooth w x hx).add (k.smooth w x hx)) (h.basic.add k.basic)
    intro i
    apply (ih (h.derivative i) (k.derivative i)).congr
    exact fun w _ hx => (partial_add (h.smooth.da w hx) (k.smooth.da w hx) i).symm

theorem sub (h : Order R n f) (k : Order R n g) : Order R n (fun w x => f w x - g w x) := by
  induction n generalizing f g with
  | zero =>
    exact zero (fun w x hx => (h.smooth w x hx).sub (k.smooth w x hx)) (h.basic.sub k.basic)
  | succ n ih =>
    apply succ (fun w x hx => (h.smooth w x hx).sub (k.smooth w x hx)) (h.basic.sub k.basic)
    intro i
    exact (ih (h.derivative i) (k.derivative i)).congr
      fun w _ hx => (partial_sub (h.smooth.da w hx) (k.smooth.da w hx) i).symm

theorem mul (h : Order R n f) (k : Order R n g) : Order R n (fun w x => f w x * g w x) := by
  induction n generalizing f g with
  | zero =>
    exact zero (fun w x hx => (h.smooth w x hx).mul (k.smooth w x hx)) (h.basic.mul k.basic)
  | succ n ih =>
    apply succ (fun w x hx => (h.smooth w x hx).mul (k.smooth w x hx)) (h.basic.mul k.basic)
    intro i
    exact ((ih (h.derivative i) (k.mono (Nat.le_succ n))).add
      (ih (h.mono (Nat.le_succ n)) (k.derivative i))).congr
      fun w _ hx => (partial_mul_at (h.smooth.da w hx) (k.smooth.da w hx) i).symm

theorem const {a : Ω → ℝ} {C : ℝ} (c : 0 ≤ C) (h : ∀ w, |a w| ≤ C) :
    Order R n (fun w _ => a w) := by
  induction n generalizing a C with
  | zero => exact zero (fun _ _ _ => contDiffAt_const) (Bounded.const c h)
  | succ n ih =>
    apply succ (fun _ _ _ => contDiffAt_const) (Bounded.const c h)
    intro i
    exact (ih (a := fun _ => 0) (C := 0) le_rfl (by simp)).congr
      fun _ _ _ => (partialDeriv_const _ _ _).symm

theorem scalar (R : ℝ) (n) (c : ℝ) : Order R n (fun _ : Ω => fun _ => c) :=
  const (abs_nonneg _) fun _ => le_rfl

theorem sum {ι : Type*} [Fintype ι] {F : Ω → X → ι → ℝ}
    (h : ∀ i, Order R n (fun w x => F w x i)) : Order R n (fun w x => ∑ i, F w x i) := by
  classical
  suffices ∀ s : Finset ι, Order R n (fun w x => ∑ i ∈ s, F w x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact scalar _ _ 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Order
end Ricci5.Kummer.AxialGauge
