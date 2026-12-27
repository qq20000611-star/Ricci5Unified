import Ricci5.KummerB2Boxes

/-! # Uniform interior estimates, iterated at every order on smaller charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

open Schauder Schauder.SecondOrder


theorem single_le (L : X →L[ℝ] X) (i j : IX) : |L (Pi.single i 1) j| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((L.le_opNorm _).trans_eq (by simp [Pi.norm_single]))

theorem single₂_le (L : X →L[ℝ] X →L[ℝ] X) (i k j : IX) :
    |L (Pi.single k 1) (Pi.single i 1) j| ≤ ‖L‖ :=
  (single_le _ _ _).trans ((L.le_opNorm _).trans_eq (by simp [Pi.norm_single]))

variable [shape : FlatShape]
omit shape in
theorem Regular.field (k : Regular R u) (v : Values R u) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C, ∀ w, LocalField (ball 0 R) 0 r C (entries (u w)) := by
  obtain ⟨C,c,b⟩ := Val.finite v hr
  exact ⟨C,fun w => ⟨hr.1,c,isOpen_ball,closedBall_subset_ball hr.2,
    fun j x hx => (k j w x hx).contDiffWithinAt,fun j => b j w⟩⟩

theorem Satisfies.second (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (v : Values R u) (b : Forcing R F) :
    Degree R 2 u := by
  have d (i j : IX) : Val R (part (fun w x => u w x j) i) := by
    intro r hr
    obtain ⟨_,a⟩ := k.field v hr
    obtain ⟨δ,hδ,z⟩ := h.interior g k v b hr
    refine ⟨δ⁻¹,by positivity,?_⟩
    intro w x hx
    have z₀ := mem_closedBall_self (x:=x) hδ.le
    change |chartGrad (entries (u w)) j i x| ≤ _
    rw [← (a w).first (closedBall_subset_ball hr.2 hx)]
    exact (single_le _ _ _).trans ((z w x hx).grad _ z₀)
  intro j
  apply Order.step (k j) (v j)
  intro i
  apply Order.step ((k j).part i) (d i j)
  intro l
  apply Order.zero (((k j).part i).part l)
  intro r hr
  obtain ⟨_,a⟩ := k.field v hr
  obtain ⟨δ,hδ,z⟩ := h.interior g k v b hr
  let C := δ⁻¹ + 2*δ⁻¹/δ^half
  have le : δ⁻¹ ≤ C := le_add_of_nonneg_right (by positivity)
  have t (w) (x : X) (hx : x ∈ closedBall (0:X) r) :
      |D (chartGrad (entries (u w)) j i) l x| ≤ δ⁻¹ := by
    rw [← (a w).second (closedBall_subset_ball hr.2 hx)]
    exact (single₂_le _ _ _ _).trans ((z w x hx).second _ (mem_closedBall_self hδ.le))
  refine ⟨C,le_trans (by positivity) le,fun w x hx => (t w x hx).trans le,?_⟩
  intro w x hx y hy
  change |D (chartGrad (entries (u w)) j i) l x - D (chartGrad (entries (u w)) j i) l y| ≤ _
  rw [← dist_eq_norm]
  by_cases q : dist x y ≤ δ
  · rw [← (a w).second (closedBall_subset_ball hr.2 hx),
      ← (a w).second (closedBall_subset_ball hr.2 hy)]
    have s := (z w x hx).osc x (mem_closedBall_self hδ.le) y
      (mem_closedBall.mpr ((dist_comm y x).le.trans q))
    rw [dist_eq_norm (fderiv ℝ (fderiv ℝ (u w)) x)] at s
    apply le_trans _ (s.trans (mul_le_mul_of_nonneg_right le (by positivity)))
    exact single₂_le (fderiv ℝ (fderiv ℝ (u w)) x - fderiv ℝ (fderiv ℝ (u w)) y) i l j
  have ht : δ^half ≤ dist x y ^half :=
    Real.rpow_le_rpow hδ.le (le_of_not_ge q) (by norm_num [half])
  calc
    _ ≤ δ⁻¹+δ⁻¹ := (abs_sub _ _).trans (add_le_add (t _ _ hx) (t _ _ hy))
    _ = (2*δ⁻¹/δ^half)*δ^half := by rw [div_mul_cancel₀ _ (by positivity),two_mul]
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) ht (by positivity)
      ((inv_pos.mpr hδ).le.trans le)

/-- Scale first. The homogeneous constants do not depend on the site,
even when the derivative order and the smaller chart are prescribed later. -/
theorem Satisfies.gain (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (v : Values R u) (b : Degree R n F) : Degree R (n+2) u := by
  induction n generalizing u F with
  | zero => exact h.second g k v (fun j => (b j).basic)
  | succ n ih =>
    have r := ih h k v (fun j => (b j).mono (Nat.le_succ n))
    have a (i : IX) := ih (h.derivative g k i) (k.derivative i)
      (fun j => ((r j).derivative i).basic.value) (r.commutator g b i)
    exact fun j => Order.succ (k j) (r j).basic (fun i => a i j)

theorem Satisfies.all (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (v : Values R u) (b : Controlled R F) : Controlled R u :=
  fun j n => (h.gain (n := n) g k v (fun i => b i n) j).mono (by omega)

end Ricci5.Kummer.AxialGauge
