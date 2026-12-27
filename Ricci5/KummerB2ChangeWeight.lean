import Ricci5.KummerB2Atlas

/-! # Changing weights away from the collapsing limit -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

namespace Atlas
variable {A : Atlas Ω ι V} {S T : Set Ω} {w : Ω} {v : V}

def ChartEstimate (A : Atlas Ω ι V) (S : Set Ω) (ν : ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) A.R, ∃ C ≥ 0, ∀ w ∈ S, ∀ v M, A.Test (ν+2) w (A.op w v) M →
    ∀ i x, x ∈ closedBall (0:X) r → ‖A.W ν w i v x‖ ≤ C*M

theorem ChartEstimate.mono (h : A.ChartEstimate S ν) (k : T ⊆ S) : A.ChartEstimate T ν := by
  intro r hr
  obtain ⟨C,c,e⟩ := h r hr
  exact ⟨C,c,fun w hw => e w (k hw)⟩

theorem ChartEstimate.union (h : A.ChartEstimate S ν) (k : A.ChartEstimate T ν) :
    A.ChartEstimate (S ∪ T) ν := by
  intro r hr
  obtain ⟨C,c,e⟩ := h r hr
  obtain ⟨B,b,d⟩ := k r hr
  refine ⟨max C B,c.trans (le_max_left ..),?_⟩
  rintro w (hw|hw) v M test i x hx
  · exact (e w hw v M test i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) test.nn)
  exact (d w hw v M test i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) test.nn)

theorem W_shift (A : Atlas Ω ι V) (w : Ω) (i : ι) (v : V) (δ ν t : ℝ) :
    A.W (δ+t) w i v = (A.s w i)^(δ-ν) • A.W (ν+t) w i v := by
  simp only [W,LinearMap.smul_apply,smul_smul,← Real.rpow_add (A.radius w i)]
  ring_nf

theorem Test.shift (h : A.Test (ν+2) w v M) (b : 0 ≤ N)
    (k : ∀ i, A.s w i ^ (δ-ν) ≤ N) : A.Test (δ+2) w v (N*M) := by
  refine ⟨mul_nonneg b h.nn,fun j => ⟨mul_nonneg b h.nn,?_,?_⟩⟩
  · intro i x hx
    simp only [W_shift A w i v δ ν 2,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (A.radius _ _) _)]
    exact mul_le_mul (k i) ((h.bound j).value i x hx) (abs_nonneg _) b
  intro i x hx y hy
  simp only [W_shift A w i v δ ν 2,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (A.radius _ _) _),mul_assoc]
  exact mul_le_mul (k i) ((h.bound j).osc i x hx y hy) (abs_nonneg _) b

theorem powers {a b : ℝ} (ha : 0 < a) (k : ∀ w ∈ S, ∀ i, A.s w i ∈ Icc a b) (t : ℝ) :
    ∃ C ≥ 0, ∀ w ∈ S, ∀ i, A.s w i ^ t ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun z : ℝ => z ^ t) (Icc a b) from
      continuousOn_id.rpow_const fun z hz => Or.inl (ha.trans_le hz.1).ne')
  exact ⟨max 0 C,le_max_left ..,fun w hw i =>
    (hC (mem_image_of_mem _ (k w hw i))).trans (le_max_right ..)⟩

theorem ChartEstimate.change (h : A.ChartEstimate S ν) {a b : ℝ} (ha : 0 < a)
    (k : ∀ w ∈ S, ∀ i, A.s w i ∈ Icc a b) (δ : ℝ) : A.ChartEstimate S δ := by
  obtain ⟨B,b',d⟩ := powers ha k (δ-ν)
  obtain ⟨L,l',m⟩ := powers ha k (ν-δ)
  intro r hr
  obtain ⟨C,c,e⟩ := h r hr
  refine ⟨B*(C*L),by positivity,?_⟩
  intro w hw u F test i x hx
  have z := e w hw u _ (test.shift l' (m w hw)) i x hx
  have q := A.W_shift w i u δ ν 0
  simp only [add_zero] at q
  rw [q,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos
    (Real.rpow_pos_of_pos (A.radius _ _) _),mul_assoc,mul_assoc]
  exact mul_le_mul (d w hw i) z (norm_nonneg _) b'

end Atlas
end Ricci5.Kummer.AxialGauge
