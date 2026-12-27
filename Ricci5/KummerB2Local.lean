import Ricci5.KummerB2Partial

/-! # Uniform scalar bounds on the interiors of the scale charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

abbrev half : ℝ := 1/2

def Smooth (R : ℝ) (f : Ω → X → ℝ) :=
  ∀ w x, x ∈ ball (0:X) R → ContDiffAt ℝ ∞ (f w) x

def Val (R : ℝ) (f : Ω → X → ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) R, ∃ C ≥ 0, ∀ w x, x ∈ closedBall (0:X) r → |f w x| ≤ C

structure OnCube (r α : ℝ) (f : Ω → X → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  value : ∀ w x, x ∈ closedBall (0:X) r → |f w x| ≤ C
  osc : ∀ w x, x ∈ closedBall (0:X) r → ∀ y ∈ closedBall (0:X) r,
    |f w x - f w y| ≤ C*‖x-y‖^α

def Bounded (R α : ℝ) (f : Ω → X → ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) R, ∃ C, OnCube r α f C

def part (f : Ω → X → ℝ) (i : IX) (w : Ω) := D (f w) i
def jet (f : Ω → X → ℝ) (l : List IX) (w : Ω) := diff l (f w)

theorem Smooth.part (h : Smooth R f) (i) : Smooth R (AxialGauge.part f i) :=
  fun w x hx => partial_smooth (h w x hx) _
theorem Smooth.jet (h : Smooth R f) (l) : Smooth R (AxialGauge.jet f l) :=
  fun w x hx => diff_smooth (h w x hx) _
theorem Smooth.da (h : Smooth R f) (w) {x} (hx : x ∈ ball (0:X) R) :
    DifferentiableAt ℝ (f w) x := (h w x hx).differentiableAt (by simp)

theorem Val.finite {ι : Type*} [Finite ι] {F : ι → Ω → X → ℝ}
    (h : ∀ i, Val R (F i)) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C ≥ 0, ∀ i w x, x ∈ closedBall (0:X) r → |F i w x| ≤ C := by
  choose C _ k using fun i => h i r hr
  obtain ⟨M,s⟩ := (finite_range C).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun i w x hx =>
    (k i w x hx).trans ((s (mem_range_self i)).trans (le_max_right _ _))⟩

theorem Val.lip (sm : Smooth R f) (g : ∀ i, Val R (part f i))
    (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C ≥ 0, ∀ w x, x ∈ closedBall (0:X) r → ∀ y ∈ closedBall (0:X) r,
      |f w x - f w y| ≤ C*‖x-y‖ := by
  obtain ⟨C,c,h⟩ := Val.finite g hr
  refine ⟨4*C,by positivity,?_⟩
  intro w x hx y hy
  rw [← Real.norm_eq_abs]
  apply (convex_closedBall (0:X) r).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z hz => sm.da w (closedBall_subset_ball hr.2 hz)) _ hy hx
  intro z hz
  simpa only [Nat.cast_ofNat] using op_bound (f:=f w) (x:=z) c (fun i => h i w z hz)

theorem Val.holder (h : Val R f) (sm : Smooth R f) (g : ∀ i, Val R (part f i))
    (a : 0 < α) (d : α ≤ 1) : Bounded R α f := by
  intro r hr
  obtain ⟨C,c,k⟩ := h _ hr
  obtain ⟨M,m,t⟩ := Val.lip sm g hr
  refine ⟨2*C+M,by positivity,fun w x hx => (k w x hx).trans (by linarith),?_⟩
  intro w x hx y hy
  rcases le_total 1 ‖x-y‖ with e|e
  · exact (abs_sub _ _).trans (le_trans (by linarith [k w x hx,k w y hy] :
      |f w x| + |f w y| ≤ 2*C+M) (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow e a.le)))
  have le : ‖x-y‖ ≤ ‖x-y‖^α := by
    rcases (norm_nonneg (x-y)).eq_or_lt with z|z
    · rw [← z]; positivity
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge z e d)
  exact (t w x hx y hy).trans (mul_le_mul (by linarith) le (norm_nonneg _) (by positivity))

namespace OnCube
variable {K L : ℝ}

theorem mono (h : OnCube r α f K) (k : K ≤ L) : OnCube r α f L :=
  ⟨h.nn.trans k,fun w x hx => (h.value w x hx).trans k,fun w x hx y hy =>
    (h.osc w x hx y hy).trans (mul_le_mul_of_nonneg_right k (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem add (h : OnCube r α f K) (k : OnCube r α g L) :
    OnCube r α (fun w x => f w x + g w x) (K+L) := by
  refine ⟨add_nonneg h.nn k.nn,fun w x hx =>
    (abs_add_le _ _).trans (add_le_add (h.value w x hx) (k.value w x hx)),?_⟩
  intro w x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.osc w x hx y hy) (k.osc w x hx y hy))

theorem sub (h : OnCube r α f K) (k : OnCube r α g L) :
    OnCube r α (fun w x => f w x - g w x) (K+L) := by
  refine ⟨add_nonneg h.nn k.nn,fun w x hx =>
    (abs_sub _ _).trans (add_le_add (h.value w x hx) (k.value w x hx)),?_⟩
  intro w x hx y hy
  rw [show f w x-g w x-(f w y-g w y)=f w x-f w y-(g w x-g w y) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.osc w x hx y hy) (k.osc w x hx y hy))

theorem mul (h : OnCube r α f K) (k : OnCube r α g L) :
    OnCube r α (fun w x => f w x * g w x) (2*K*L) := by
  have hk := h.nn
  have hl := k.nn
  refine ⟨by positivity,?_,?_⟩
  · intro w x hx
    rw [abs_mul]
    apply (mul_le_mul (h.value w x hx) (k.value w x hx) (abs_nonneg _) hk).trans
    nlinarith only [mul_nonneg hk hl]
  intro w x hx y hy
  rw [show f w x*g w x - f w y*g w y =
      (f w x-f w y)*g w x + f w y*(g w x-g w y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add
      (mul_le_mul (h.osc w x hx y hy) (k.value w x hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (h.value w y hy) (k.osc w x hx y hy) (abs_nonneg _) hk)).trans_eq
    (by ring)

end OnCube

namespace Bounded
theorem value (h : Bounded R α f) : Val R f := by
  intro r hr
  obtain ⟨C,k⟩ := h r hr
  exact ⟨C,k.nn,k.value⟩

theorem finite {ι : Type*} [Finite ι] {F : ι → Ω → X → ℝ}
    (h : ∀ i, Bounded R α (F i)) (hr : r ∈ Ioo (0:ℝ) R) :
    ∃ C ≥ 0, ∀ i, OnCube r α (F i) C := by
  choose C k using fun i => h i r hr
  obtain ⟨M,s⟩ := (finite_range C).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun i =>
    (k i).mono ((s (mem_range_self i)).trans (le_max_right _ _))⟩

theorem add (h : Bounded R α f) (k : Bounded R α g) :
    Bounded R α (fun w x => f w x + g w x) := by
  intro r hr; obtain ⟨_,v⟩ := h _ hr; obtain ⟨_,t⟩ := k _ hr; exact ⟨_,v.add t⟩
theorem sub (h : Bounded R α f) (k : Bounded R α g) :
    Bounded R α (fun w x => f w x - g w x) := by
  intro r hr; obtain ⟨_,v⟩ := h _ hr; obtain ⟨_,t⟩ := k _ hr; exact ⟨_,v.sub t⟩
theorem mul (h : Bounded R α f) (k : Bounded R α g) :
    Bounded R α (fun w x => f w x * g w x) := by
  intro r hr; obtain ⟨_,v⟩ := h _ hr; obtain ⟨_,t⟩ := k _ hr; exact ⟨_,v.mul t⟩

theorem congr (h : Bounded R α f) (e : ∀ w x, x ∈ ball (0:X) R → f w x = g w x) :
    Bounded R α g := by
  intro r hr
  obtain ⟨C,k⟩ := h _ hr
  have r (w) x (hx : x ∈ closedBall (0:X) r) := e w x (closedBall_subset_ball hr.2 hx)
  refine ⟨C,k.nn,fun w x hx => (r w x hx) ▸ k.value w x hx,?_⟩
  intro w x hx y hy
  rw [← r w x hx,← r w y hy]
  exact k.osc w x hx y hy

theorem const {a : Ω → ℝ} {C : ℝ} (c : 0 ≤ C) (h : ∀ w, |a w| ≤ C) :
    Bounded R α (fun w _ => a w) := by
  intro r _
  exact ⟨C,c,fun w _ _ => h w,fun _ _ _ _ _ => by
    rw [sub_self,abs_zero]; positivity⟩

theorem comp (h : Bounded R α f) (φ : Λ → Ω) : Bounded R α (fun i => f (φ i)) := by
  intro r hr
  obtain ⟨C,k⟩ := h _ hr
  exact ⟨C,k.nn,fun i => k.value (φ i),fun i => k.osc (φ i)⟩

end Bounded
end Ricci5.Kummer.AxialGauge
