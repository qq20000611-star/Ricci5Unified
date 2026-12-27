import Ricci5.CapParabolicHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! The lower-order feedback in the projected Dirichlet problem is small
on a short strip. Its two inputs are the section and its first axial
derivative, both of which vanish initially for zero Dirichlet evolution. -/
noncomputable section
open Set
namespace Ricci5.PeriodMoments

private theorem split_power {d b α : ℝ} (hd : 0≤d) (hb : 0<b) (ha : 0<α) (ha' : α<1) :
    min d b≤b^(1-α)*d^α := by
  have hsum {x : ℝ} (hx : 0≤x) : x^(1-α)*x^α=x := by
    rcases hx.eq_or_lt with e | e
    · rw [←e,Real.zero_rpow (by linarith : 1-α≠0),zero_mul]
    · rw [←Real.rpow_add e,sub_add_cancel,Real.rpow_one]
  by_cases le : d≤b
  · rw [min_eq_left le]
    exact (hsum hd).symm.le.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd le (by linarith)) (Real.rpow_nonneg hd _))
  · rw [min_eq_right (le_of_not_ge le)]
    exact (hsum hb.le).symm.le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le (le_of_not_ge le) ha.le)
      (Real.rpow_nonneg hb.le _))

/-- A spatially Lipschitz jet with zero initial trace and temporal exponent
γ≥1/2 has a parabolic α-Hölder constant of order h^(γ(1-α)). -/
theorem short_strip_jet {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    {h α γ K : ℝ} (hh : 0<h) (hh' : h≤1) (hα : 0<α) (hα' : α<1)
    (hγ : 1/2≤γ) (hK : 0≤K) (J : ℝ → X → V)
    (initial : ∀ x, J 0 x=0)
    (space : ∀ t∈Icc 0 h, ∀ x y, ‖J t x-J t y‖≤K*dist x y)
    (time : ∀ t∈Icc 0 h, ∀ s∈Icc 0 h, ∀ x, ‖J t x-J s x‖≤K*|t-s|^γ) :
    (∀ t∈Icc 0 h, ∀ x, ‖J t x‖≤K*h^γ) ∧
    ∀ t∈Icc 0 h, ∀ s∈Icc 0 h, ∀ x y,
      ‖J t x-J s y‖≤2*K*h^(γ*(1-α))*(dist x y+Real.sqrt |t-s|)^α := by
  have gpos : 0≤γ := by linarith
  have bpos := Real.rpow_pos_of_pos hh γ
  have size (t : ℝ) (ht : t∈Icc 0 h) (x : X) : ‖J t x‖≤K*h^γ := by
    have v := time t ht 0 ⟨le_rfl,hh.le⟩ x
    rw [initial,sub_zero,sub_zero,abs_of_nonneg ht.1] at v
    exact v.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 gpos) hK)
  refine ⟨size,?_⟩
  intro t ht s hs x y
  let d := dist x y+Real.sqrt |t-s|
  have d₀ : 0≤d := add_nonneg dist_nonneg (Real.sqrt_nonneg _)
  have small : |t-s|≤1 := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  have time' : |t-s|^γ≤Real.sqrt |t-s| := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) small (by norm_num) hγ
  have spatial := space t ht x y
  have temporal := (time t ht s hs y).trans (mul_le_mul_of_nonneg_left time' hK)
  have lip : ‖J t x-J s y‖≤K*d := by
    rw [show J t x-J s y=(J t x-J t y)+(J t y-J s y) by abel]
    exact (norm_add_le _ _).trans ((add_le_add spatial temporal).trans_eq (mul_add ..).symm)
  have amp := (norm_sub_le (J t x) (J s y)).trans (add_le_add (size t ht x) (size s hs y))
  have both : ‖J t x-J s y‖≤2*K*min d (h^γ) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0≤2*K)]
    exact le_min (lip.trans (by nlinarith [mul_nonneg hK d₀])) (by linarith [amp])
  have interp := mul_le_mul_of_nonneg_left (split_power d₀ bpos hα hα') (by positivity : 0≤2*K)
  rw [←Real.rpow_mul hh.le] at interp
  exact both.trans (interp.trans_eq (mul_assoc ..).symm)

end Ricci5.PeriodMoments
