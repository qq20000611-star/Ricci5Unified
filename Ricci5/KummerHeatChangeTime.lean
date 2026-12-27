import Ricci5.KummerHeatChangeGradient

/-! # Time regularity along spatial paths of bounded speed -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

open Metric

theorem tick_path (a : First T α F z) (k : Fraction α) (m : slab T ∈ 𝓝 z)
    {L : ℝ} (l : 0 ≤ L) :
    ∃ S ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ Bdd S F C ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 0 < r → |y.1-x.1| ≤ r^2 → dist y.2 x.2 ≤ L*r^2 →
        |F y - F x| ≤ C * r^(1+α) := by
  obtain ⟨S,w,A,b,u⟩ := spatial_lip a k m
  obtain ⟨Q,d,M,p,v,o⟩ := a.half
  rw [nhdsWithin_eq_nhds.mpr m] at d
  obtain ⟨δ,t,f⟩ := Metric.mem_nhds_iff.mp d
  let R := S ∩ ball z δ
  refine ⟨R,inter_mem w (ball_mem_nhds _ t),A*L+2*M,by positivity,
    fun x h => (v _ (f h.2)).trans (by nlinarith),?_⟩
  intro x h y g r e j c
  rcases le_total r 1 with l₁|l₁
  · have w : (y.1,x.2) ∈ Q := by
      apply f
      have v₁ := h.2
      have v₂ := g.2
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at v₁ v₂ ⊢
      exact ⟨v₂.1,v₁.2⟩
    have v₁ := o (f h.2) w e ⟨by simp only [sub_self,norm_zero]; exact e.le,j⟩ rfl
    have v₂ := (u x h.1 y g.1).trans (mul_le_mul_of_nonneg_left c b)
    have s : r^2 ≤ r^(1+α) := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge e l₁ (by norm_num; linarith [k.lt])
    apply (abs_sub_le _ (F (y.1,x.2)) _).trans
    refine (add_le_add v₂ v₁).trans ?_
    rw [←mul_assoc,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left s (by positivity))
      (by gcongr; linarith)
  exact (abs_sub _ _).trans ((add_le_add (v _ (f g.2)) (v _ (f h.2))).trans
    ((show M+M ≤ A*L+2*M by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow l₁ (by linarith [k.pos])))))

end Ricci5.HeatChange
