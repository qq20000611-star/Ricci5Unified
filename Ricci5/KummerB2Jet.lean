import Ricci5.KummerB2Algebra

/-! # Commutation with arbitrary transverse derivatives -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g h : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

theorem slope_part (z : Spatial U R f) (i) :
    Agree R (part (slope U f) i) (slope U (dx f i)) := by
  intro t x hx
  have a := z.after.smooth.da t hx
  have b := z.before.smooth.da t hx
  unfold part slope
  rw [partial_scale (a.fun_sub b),partial_sub a b]
  rfl

theorem rem_part (z : Spatial U R f) (k : ∀ l, Spatial U R (F l)) (i) :
    Agree R (part (rem U f F) i) (rem U (dx f i) (fun l => dx (F l) i)) := by
  intro t x hx
  have a := z.after.smooth.da t hx
  have b := z.before.smooth.da t hx
  have c (l) := (k l).before.smooth.da t hx
  have d (l) := (c l).const_mul (t.1.inc l)
  have u : DifferentiableAt ℝ (tangent U F t) x := DifferentiableAt.fun_sum (fun l _ => d l)
  unfold part rem
  rw [partial_scale ((a.fun_sub b).fun_sub u),partial_sub (a.fun_sub b) u,partial_sub a b]
  have e : D (tangent U F t) i x = tangent U (fun l => dx (F l) i) t x := by
    rw [show tangent U F t = (fun y => ∑ l, t.1.inc l * before U (F l) t y) from rfl,
      partial_sum (F:=fun l y => t.1.inc l * before U (F l) t y) d]
    exact Finset.sum_congr rfl fun l _ => partial_scale (c l) _ _
  rw [e]
  rfl

theorem Basic.part (a : Basic U R f) (i) : Basic U R (dx f i) :=
  ⟨a.values.part i,(Uniform.derivative a.lipschitz i).congr (slope_part a.values i)⟩

theorem Second.part (a : Second U R f F) (b : Spatial U R f)
    (c : ∀ i, Spatial U R (F i)) (i) :
    Second U R (dx f i) (fun l => dx (F l) i) :=
  (Uniform.derivative a i).congr (rem_part b c i)

theorem Good.part (a : Good U R n f) (i) : Good U R n (dx f i) := by
  induction n generalizing f with
  | zero => exact a.basic.part i
  | succ n ih =>
    exact step (a.basic.part i)
      (a.second.part a.values (fun l => (a.derivative l).values) i) (fun l => ih (a.derivative l))

theorem Good.jets (a : Good U R n f) (l) : Good U R n (spatial f l) := by
  induction l with
  | nil => exact a
  | cons i l ih => exact ih.part i

theorem Second.jets (a : Second U R f F) (b : Spatial U R f)
    (c : ∀ i, Spatial U R (F i)) (l) :
    Second U R (spatial f l) (fun i => spatial (F i) l) := by
  induction l with
  | nil => exact a
  | cons i l ih => exact ih.part (Uniform.jets b _) (fun j => Uniform.jets (c j) _) i

theorem Good.commute (a : Good U R (n+1) f) (l) (i) :
    OnRegion U R (da (spatial f l) i) (spatial (da f i) l) :=
  (a.second.jets a.values (fun i => (a.derivative i).values) l).identify i

end Ricci5.Kummer.AxialGauge
