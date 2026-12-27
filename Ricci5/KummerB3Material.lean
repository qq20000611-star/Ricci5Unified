import Ricci5.KummerB3LieDrift

/-! # Horizontal material time slots and the sum of the three drifts -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

open Ricci5.LocalMetric.OrthogonalSlice (lieMetric)

def C1 (W : Space5 → Space5) (x : Space5) :=
  ∀ k, DifferentiableAt ℝ (fun y => W y k) x

theorem lie_add {W Y : Space5 → Space5} (w : C1 W x) (k : C1 Y x)
    (g : MetricField) (i j : D) :
    lieMetric g (W+Y) x i j = lieMetric g W x i j + lieMetric g Y x i j := by
  simp only [lieMetric,Pi.add_apply,partialDeriv,fderiv_fun_add (w _) (k _),
    _root_.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem lie_sub (hf : RegularAt f x) (hg : RegularAt g x)
    (W : Space5 → Space5) (i j : D) :
    lieMetric (delta f g) W x i j = lieMetric g W x i j - lieMetric f W x i j := by
  simp only [lieMetric,delta,Matrix.sub_apply,partialDeriv,
    fderiv_fun_sub (metric_diff hg _ _) (metric_diff hf _ _),
    _root_.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

def speed (G : ℝ → MetricField) (x : Space5) (i j : D) :=
  deriv (fun s => G s x i j) 0

def difference (F G : ℝ → MetricField) (s : ℝ) := delta (F s) (G s)

/-- Time is centred at the observation. F is the background and G the
perturbed family. The vector χ is vertical in the chosen moving chart. -/
structure TimeSlots (F G : ℝ → MetricField) (χ : Space5 → Space5)
    (x : Space5) (u : Point) : Prop where
  vertical : ∀ᶠ y in 𝓝 x, χ y 0 = 0
  regular : C1 χ x
  first : ∀ i j, DifferentiableAt ℝ (fun s => F s x i j) 0
  second : ∀ i j, DifferentiableAt ℝ (fun s => G s x i j) 0
  base : ∀ i j : I, speed F x i.succ j.succ - lieMetric (F 0) χ x i.succ j.succ = u.m.T i j
  pert : ∀ i j : I, speed (difference F G) x i.succ j.succ -
    lieMetric (delta (F 0) (G 0)) χ x i.succ j.succ = u.h.dt i j

variable {F G : ℝ → MetricField} {χ : Space5 → Space5} {u : Point}

theorem TimeSlots.sum (w : TimeSlots F G χ x u) (hf : RegularAt (F 0) x)
    (hg : RegularAt (G 0) x) (i j : I) :
    speed G x i.succ j.succ - lieMetric (G 0) χ x i.succ j.succ = u.m.T i j + u.h.dt i j := by
  rw [← w.base,← w.pert,lie_sub hf hg]
  simp only [speed,difference,delta,Matrix.sub_apply,deriv_fun_sub (w.second _ _) (w.first _ _)]
  ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
