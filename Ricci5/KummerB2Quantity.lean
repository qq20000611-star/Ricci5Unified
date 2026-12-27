import Ricci5.KummerB2Mixed

/-! # Uniform jets of scalar quantities on parameter regions -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}

abbrev Quantity (Ω : Type*) (m : ℕ) (ι : Type*) := Ω → Param m → ι → ℝ
def qp (f : Quantity Ω m ι) (l : List (Fin m)) : Quantity Ω m ι :=
  fun w p j => diff l (fun q => f w q j) p
def qd (f : Quantity Ω m ι) (i : Fin m) := qp f [i]
def liftQ (f : Quantity Ω m ι) : Field Ω m ι := fun w p i _ => f w p i

def EqualQ (U : Region Ω m) (f g : Quantity Ω m ι) :=
  ∀ w p, p ∈ U.dom w → ∀ j, f w p j = g w p j

def BoundQ (U : Region Ω m) (f : Quantity Ω m ι) :=
  ∃ C ≥ 0, ∀ w p, p ∈ U.dom w → ∀ j, |f w p j| ≤ C

def SmoothQ (U : Region Ω m) (f : Quantity Ω m ι) :=
  ∀ w p, p ∈ U.dom w → ∀ j, ContDiffAt ℝ ∞ (fun q => f w q j) p

structure POrder (U : Region Ω m) (n : ℕ) (f : Quantity Ω m ι) : Prop where
  smooth : SmoothQ U f
  bound : ∀ l : List (Fin m), l.length ≤ n → BoundQ U (qp f l)

def Full (U : Region Ω m) (f : Quantity Ω m ι) := ∀ n, POrder U n f

variable {U : Region Ω m} {f g : Quantity Ω m ι}

theorem BoundQ.add (a : BoundQ U f) (b : BoundQ U g) : BoundQ U (f+g) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨E,e,k⟩ := b
  exact ⟨C+E,by positivity,fun w p z j => (abs_add_le _ _).trans
    (add_le_add (h w p z j) (k w p z j))⟩

theorem BoundQ.mul (a : BoundQ U f) (b : BoundQ U g) : BoundQ U (f*g) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨E,e,k⟩ := b
  refine ⟨C*E,by positivity,fun w p z j => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul (h w p z j) (k w p z j) (abs_nonneg _) c

theorem qp_append (f : Quantity Ω m ι) (l) (i) : qp f (l++[i]) = qp (qd f i) l := by
  funext w p j
  rw [qp,diff_append]
  rfl

namespace POrder
theorem val (a : POrder U n f) : BoundQ U f := a.bound [] (by simp)
theorem down (a : POrder U (n+1) f) : POrder U n f :=
  ⟨a.smooth,fun l le => a.bound l (le.trans (Nat.le_succ _))⟩
theorem derivative (a : POrder U (n+1) f) (i) : POrder U n (qd f i) := by
  refine ⟨fun w p hp j => partial_smooth (a.smooth w p hp j) i,fun l le => ?_⟩
  rw [← qp_append]
  exact a.bound _ (by simp [le])
theorem congr (a : POrder U n f) (e : EqualQ U f g) : POrder U n g := by
  have h (w p) (hp : p ∈ U.dom w) (j) :
      (fun q => f w q j) =ᶠ[𝓝 p] (fun q => g w q j) :=
    eventually_of_mem ((U.opens w).mem_nhds hp) fun q hq => e w q hq j
  refine ⟨fun w p hp j => (a.smooth w p hp j).congr_of_eventuallyEq (h w p hp j).symm,?_⟩
  intro l le
  obtain ⟨C,c,b⟩ := a.bound l le
  refine ⟨C,c,fun w p hp j => ?_⟩
  rw [qp,← (diff_germ (h w p hp j) l).self_of_nhds]
  exact b w p hp j

theorem zero (a : SmoothQ U f) (b : BoundQ U f) : POrder U 0 f := by
  refine ⟨a,?_⟩
  rintro (_|⟨i,l⟩) h
  · exact b
  simp at h
theorem step (a : SmoothQ U f) (b : BoundQ U f) (c : ∀ i, POrder U n (qd f i)) :
    POrder U (n+1) f := by
  refine ⟨a,?_⟩
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => b
  | append_singleton l i _ =>
    rw [qp_append]
    exact fun h => (c i).bound l (by simpa using h)

theorem add (a : POrder U n f) (b : POrder U n g) : POrder U n (f+g) := by
  induction n generalizing f g with
  | zero =>
    exact zero (fun _ _ hp j => (a.smooth _ _ hp j).add (b.smooth _ _ hp j)) (a.val.add b.val)
  | succ n ih =>
    refine step (fun _ _ hp j => (a.smooth _ _ hp j).add (b.smooth _ _ hp j))
      (a.val.add b.val) (fun i => (ih (a.derivative i) (b.derivative i)).congr ?_)
    intro w p hp j
    exact (partial_add ((a.smooth _ _ hp j).differentiableAt (by simp))
      ((b.smooth _ _ hp j).differentiableAt (by simp)) i).symm

theorem mul (a : POrder U n f) (b : POrder U n g) : POrder U n (f*g) := by
  induction n generalizing f g with
  | zero =>
    exact zero (fun _ _ hp j => (a.smooth _ _ hp j).mul (b.smooth _ _ hp j)) (a.val.mul b.val)
  | succ n ih =>
    refine step (fun _ _ hp j => (a.smooth _ _ hp j).mul (b.smooth _ _ hp j))
      (a.val.mul b.val) (fun i => ((ih (a.derivative i) b.down).add
        (ih a.down (b.derivative i))).congr ?_)
    intro w p hp j
    exact (partial_mul_at ((a.smooth _ _ hp j).differentiableAt (by simp))
      ((b.smooth _ _ hp j).differentiableAt (by simp)) i).symm

end POrder
end Ricci5.Kummer.AxialGauge
