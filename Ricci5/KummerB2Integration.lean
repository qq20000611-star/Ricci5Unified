import Ricci5.KummerB2Full
import Ricci5.KummerB2Annuli

/-! # Differentiating a marked integral through every order

First use a uniform second-order error at a fixed centre. Integration of
this error gives a Fréchet derivative, with no parameter-dependent
choice of a partition of unity. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}

open MeasureTheory
variable {Y : Type*} [MeasurableSpace Y] {μ : Ω → Measure Y}
  {U : Region Ω m} {f : Quantity Ω m Y}

def Measured (U : Region Ω m) (μ : Ω → Measure Y) (f : Quantity Ω m Y) :=
  ∀ w p, p ∈ U.dom w → AEStronglyMeasurable (f w p) (μ w)

def total (μ : Ω → Measure Y) (f : Quantity Ω m Y) (w : Ω) (p : Param m) :=
  ∫ y, f w p y ∂μ w

namespace Measured

theorem derivative (b : Measured U μ f) (h : Full U f) (i) :
    Measured U μ (qd f i) := by
  classical
  intro w p hp
  let q (n : ℕ) := p+(n:ℝ)⁻¹ • (Pi.single i 1 : Param m)
  have t : Tendsto q atTop (𝓝 p) := by
    simpa [q] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).smul_const
        (Pi.single i 1 : Param m) |>.const_add p
  let F (n : ℕ) := if q n ∈ U.dom w then (n:ℝ) • (f w (q n)-f w p) else 0
  refine aestronglyMeasurable_of_tendsto_ae atTop (f:=F) ?_ (ae_of_all _ fun y => ?_)
  · intro n
    unfold F
    split
    · exact ((b w _ (by assumption)).sub (b w _ hp)).const_smul _
    exact aestronglyMeasurable_zero
  have k := ((h.smooth w p hp y).differentiableAt (by simp)).hasFDerivAt.lim
    (Pi.single i 1) (c:=fun n : ℕ => (n:ℝ)) (l:=atTop)
    (by simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply k.congr'
  filter_upwards [t.eventually ((U.opens _).mem_nhds hp)] with n hn
  unfold F
  rw [ite_eq_left (show q n ∈ U.dom w from hn)]
  rfl

theorem parameters (b : Measured U μ f) (h : Full U f) (l) :
    Measured U μ (qp f l) := by
  induction l with
  | nil => exact b
  | cons i l ih => exact ih.derivative (h.parameters l) i

variable [∀ w, IsFiniteMeasure (μ w)]
theorem integrable (b : Measured U μ f) (h : Full U f)
    (w p) (hp : p ∈ U.dom w) : Integrable (f w p) (μ w) := by
  obtain ⟨C,_,e⟩ := h.val
  exact Integrable.of_bound (b w p hp) C (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact e w p hp y)

theorem has (b : Measured U μ f) (h : Full U f) (w p) (hp : p ∈ U.dom w) :
    HasFDerivAt (total μ f w) (lin (fun i => total μ (qd f i) w p)) p := by
  obtain ⟨C,_,e⟩ := Uniform.val (h.lift 1 1).second (1/2) (by constructor <;> norm_num)
  apply quadratic (C:=C*(μ w).real univ)
  filter_upwards [(U.opens w).mem_nhds hp] with q hq
  let B : Fin m → Y → ℝ := fun i y => (q-p) i * qd f i w p y
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (B i) (μ w) :=
    ((b.derivative h i).integrable (h.derivative i) w p hp).const_mul _
  have d : lin (fun i => total μ (qd f i) w p) (q-p) =
      ∫ y, ∑ i, B i y ∂μ w := by
    rw [lin_apply,integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  rw [d,total,total,← integral_sub (b.integrable h w q hq) (b.integrable h w p hp),
    ← integral_sub (f:=fun y => f w q y - f w p y) ((b.integrable h w q hq).sub (b.integrable h w p hp))
      (integrable_finsetSum _ hi),← Real.norm_eq_abs,mul_right_comm]
  apply norm_integral_le_of_norm_le_const
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  apply unscale
  · intro a
    simp only [B,sub_eq_zero.mp (norm_eq_zero.mp a),sub_self,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero]
  exact e (⟨w,p,q,hp,hq⟩,y) 0 (mem_closedBall_self (by norm_num))

end Measured
end Ricci5.Kummer.AxialGauge
