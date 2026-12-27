import Ricci5.KummerB2Differentiate

/-! # Transporting spatial estimates between fixed charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

theorem partial_comp {v : X → X} {x : X} {q : X → ℝ}
    (h : DifferentiableAt ℝ q (v x)) (k : DifferentiableAt ℝ v x) (i : IX) :
    D (q ∘ v) i x = ∑ j, D (fun y => v y j) i x * D q j (v x) := by
  rw [partialDeriv,fderiv_comp x h k,ContinuousLinearMap.comp_apply,expansion]
  apply Finset.sum_congr rfl
  intro j _
  have e : D (fun y => v y j) i x = fderiv ℝ v x (Pi.single i 1) j :=
    congrArg (fun A : X →L[ℝ] ℝ => A (Pi.single i 1)) (((ContinuousLinearMap.proj j : X →L[ℝ] ℝ).hasFDerivAt.comp x k.hasFDerivAt).fderiv)
  rw [e]; rfl

theorem Regular.smooth (h : Regular R v) (w : Ω) {x} (hx : x ∈ ball (0:X) R) :
    ContDiffAt ℝ ∞ (v w) x := contDiffAt_pi.mpr fun j => h j w x hx

theorem Degree.lip (h : Degree R (n+1) v) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C ≥ 0, ∀ w x, x ∈ closedBall (0:X) r → ∀ y ∈ closedBall (0:X) r,
      ‖v w x - v w y‖ ≤ C*‖x-y‖ := by
  choose C c b using fun j => Val.lip (h j).smooth
    (fun i => ((h j).derivative i).basic.value) hr
  obtain ⟨L,l⟩ := (finite_range C).bddAbove
  have hn := (c 0).trans (l (mem_range_self 0))
  refine ⟨L,hn,?_⟩
  intro w x hx y hy
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => by
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (b j w x hx y hy).trans
      (mul_le_mul_of_nonneg_right (l (mem_range_self j)) (norm_nonneg _)))

variable {s S : ℝ}

theorem Bounded.pull (h : Bounded R half f) (k : Degree S (n+1) v)
    (hs : s ∈ Ioo (0:ℝ) R)
    (map : ∀ w, MapsTo (v w) (ball (0:X) S) (closedBall 0 s)) :
    Bounded S half (fun w => f w ∘ v w) := by
  intro r hr
  obtain ⟨L,l,t⟩ := k.lip hr
  obtain ⟨K,b⟩ := h _ hs
  have p := b.nn
  have e (w) {x} (hx : x ∈ closedBall (0:X) r) := map w (closedBall_subset_ball hr.2 hx)
  refine ⟨K+K*L^half,by positivity,fun w x hx =>
    (b.value w _ (e w hx)).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro w x hx y hy
  apply (b.osc w _ (e w hx) _ (e w hy)).trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (t w x hx y hy) (show (0:ℝ) ≤ half by norm_num [half])) p).trans
  rw [Real.mul_rpow l (norm_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p) (by positivity)

theorem Order.pull (h : Order R n f) (k : Degree S (m+1) v) (le : n ≤ m+1)
    (hs : s ∈ Ioo (0:ℝ) R)
    (map : ∀ w, MapsTo (v w) (ball (0:X) S) (closedBall 0 s)) :
    Order S n (fun w => f w ∘ v w) := by
  have hit (w) {x} (hx : x ∈ ball (0:X) S) := closedBall_subset_ball hs.2 (map w hx)
  have a : Smooth S (fun w => f w ∘ v w) :=
    fun w x hx => (h.smooth w _ (hit w hx)).comp _ (k.regular.smooth w hx)
  have b := h.basic.pull k hs map
  induction n generalizing f with
  | zero => exact Order.zero a b
  | succ n ih =>
    apply Order.succ a b
    intro i
    have q (j) : Order S n (fun w => part f j w ∘ v w) := by
      apply ih (h.derivative j) (by omega)
      · exact fun w x hx => ((h.derivative j).smooth w _ (hit w hx)).comp _
          (k.regular.smooth w hx)
      · exact (h.derivative j).basic.pull k hs map
    apply (Order.sum (F := fun w x j => D (fun y => v w y j) i x * D (f w) j (v w x))
      (fun j => (((k j).mono le).derivative i).mul (q j))).congr
    exact fun w _ hx => (partial_comp (h.smooth.da w (hit w hx))
      ((k.regular.smooth w hx).differentiableAt (by simp)) i).symm

end Ricci5.Kummer.AxialGauge
