import Ricci5.KummerB1Gluing
import Ricci5.KummerB1Example

/-! Application on the oblique lattice, this time with sixteen distinct prescribed gluing periods. -/

noncomputable section
open Set Function MeasureTheory
namespace Ricci5.Kummer.B1Example
open PeriodFrame PeriodChart Forms Forms.IndependentMarking
open Forms.IndependentMarking.Length

def number : Tip ≃ Fin 16 := Fintype.equivFinOfCardEq card_tip

def direction (b : Tip) : Period := ![1, ((number b).val : ℝ) / 16, 0]

def inputs (a : ℝ) : Labels := fun b => a^2 • direction b

theorem separated {a : ℝ} (ha : 0 < a) : Injective (inputs a) := by
  intro b b' h
  have e := congrFun h 1
  change a^2 * (((number b).val:ℝ)/16) = a^2 * (((number b').val:ℝ)/16) at e
  have r := mul_left_cancel₀ (pow_pos ha 2).ne' e
  apply number.injective
  apply Fin.ext
  exact_mod_cast (show ((number b).val:ℝ) = (number b').val from by linarith only [r])

theorem band {a : ℝ} (ha : 0 < a) (b : Tip) :
    magnitude (inputs a b) ∈ Icc (1*a^2) (2*a^2) := by
  have h : ((number b).val : ℝ) < 16 := by exact_mod_cast (number b).isLt
  have e : (magnitude (direction b))^2 = 1 + (((number b).val:ℝ)/16)^2 := by
    rw [magnitude_sq,horizontal_sq]
    norm_num [direction]
  have q : 0 ≤ magnitude (direction b) := Real.sqrt_nonneg _
  have lo : 1 ≤ magnitude (direction b) := (sq_le_sq₀ zero_le_one q).mp (by
    rw [e,one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have hi : magnitude (direction b) ≤ 2 := by
    apply (sq_le_sq₀ q (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [e]
    have k := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ((number b).val:ℝ)/16)
      (show ((number b).val:ℝ)/16 ≤ 1 by linarith only [h]) 2
    linarith only [k]
  rw [inputs,magnitude_scale _ (pow_pos ha 2),mul_comm (a^2) (magnitude _)]
  exact ⟨mul_le_mul_of_nonneg_right lo (sq_nonneg _),mul_le_mul_of_nonneg_right hi (sq_nonneg _)⟩

/-- Both period integrals are evaluated on the same marked surface. The
bound on the difference holds for every derivative, on one fixed ball. -/
theorem prescribed_inputs :
    let A := H.periodMap Λ
    letI := A.shape
    let l := A.lengthUnit
    ∃ r a₀ : ℝ, ∃ D : ℕ → ℝ, 0 < r ∧ 0 < a₀ ∧ (∀ n, 0 < D n) ∧
      ∀ a ∈ Ioo (0:ℝ) a₀, Injective (inputs a) ∧
      ∃ (R : ℝ) (P : BackgroundScale) (t : Labels → ModeSlice P R),
      InputPeriods l a (inputs a) r D t ∧
      ∀ v ∈ Metric.ball (0:Labels) r,
        (∀ b side j, (∫ z : ℂ, l^2 * (t v).M.density b side j z) =
          inputs a b j + a^2 * v b j) ∧
        (∀ side n, ‖iteratedFDeriv ℝ n (fun w => Length.exact l (t w) side -
          (inputs a + a^2 • w)) v‖ ≤ D n * a^6) ∧
        LinearIndependent ℝ ((t v).M.modeFamily (t v).A (t v).seq (t v).Q) := by
  intro A
  let := A.shape
  intro l
  obtain ⟨_,_,_,_,d,ε,a₀,K,L,D,M,B,ρ,rp,_,ap,_,_,_,dp,_,_,_,family⟩ :=
    b1_gluing H Λ zero_lt_one (show (0:ℝ) < 2 by norm_num)
  refine ⟨d.d/2,a₀,D,rp,ap,dp,?_⟩
  intro a ha
  obtain ⟨R,P,s,g,_,_,_,_,_,ip,_,_,_,_,_,_,geom⟩ := family a ha (inputs a) (band ha.1)
  refine ⟨separated ha.1,R,P,_,ip,?_⟩
  intro v hv
  obtain ⟨_,eq,_,lin,_⟩ := geom v hv
  exact ⟨fun b side j => congrFun (congrFun (eq side).1 b) j,fun side =>
    (ip.2 side).jets v hv,lin⟩

end Ricci5.Kummer.B1Example
