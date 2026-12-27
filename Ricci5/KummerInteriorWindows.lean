import Ricci5.KummerLocalHodgeCharts
import Ricci5.KummerSchauderPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior estimates measured at the distance to the boundary. A cube of
radius t/2 can be used whenever six times t fits between the centre and the
boundary. The same bound then controls the larger cube at a fixed cost. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def Fits (o : E) (R : ℝ) (x : E) (t : ℝ) : Prop := 0<t ∧ dist x o+6*t≤R

theorem Fits.radius {o x : E} {R t : ℝ} (h : Fits o R x t) : t≤R := by
  linarith [h.1,h.2,dist_nonneg (x:=x) (y:=o)]

theorem Fits.outer {o x : E} {R t : ℝ} (h : Fits o R x t) : closedBall x (3*t)⊆closedBall o R := by
  intro p hp
  rw [mem_closedBall] at hp ⊢
  linarith [dist_triangle p x o,h.1,h.2]

theorem Fits.recenter {o x p : E} {R t : ℝ} (h : Fits o R x t) (hp : p∈closedBall x (3*t)) :
    Fits o R p (t/2) := by
  refine ⟨by linarith [h.1],?_⟩
  rw [mem_closedBall] at hp
  linarith [dist_triangle p x o,h.2]

def ScaledBounds (g : E → ℝ) (S : Set E) (t α A : ℝ) : Prop :=
  (∀ x∈S, t*|g x|≤A) ∧ ∀ x∈S, ∀ y∈S, t^(1+α)*|g x-g y|≤A*‖x-y‖^α

def InteriorBounds (g : I → I → E → ℝ) (o : E) (R α A : ℝ) : Prop :=
  0≤A ∧ ∀ x t, Fits o R x t → ∀ j i, ScaledBounds (g j i) (closedBall x (t/2)) t α A

/-- Nearby pairs are compared in a half-scale window at their first point.
For separated pairs the two amplitude bounds suffice. -/
theorem InteriorBounds.enlarge {g : I → I → E → ℝ} {o x : E} {R t α A : ℝ}
    (h : InteriorBounds g o R α A) (fit : Fits o R x t) (ha : 0<α) (ha' : α<1) (j i : I) :
    ScaledBounds (g j i) (closedBall x (3*t)) t α (16*A) := by
  have ht := fit.1
  have hA := h.1
  have h2 : (2:ℝ)^(1+α)≤4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have h4 : (4:ℝ)^α≤4 := by
    calc
      _ ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha'.le
      _ = _ := Real.rpow_one _
  have amp {p : E} (hp : p∈closedBall x (3*t)) : t*|g j i p|≤2*A := by
    have hh := (h.2 p (t/2) (fit.recenter hp) j i).1 p (mem_closedBall_self (by linarith))
    linarith
  refine ⟨fun p hp => (amp hp).trans (by linarith),fun p hp q hq => ?_⟩
  let d:=‖p-q‖
  have hd : 0≤d := norm_nonneg _
  have hdα := Real.rpow_nonneg hd α
  by_cases near : d≤(t/2)/2
  · have hq' : q∈closedBall p ((t/2)/2) := by rw [mem_closedBall,dist_comm,dist_eq_norm]; exact near
    have hh := (h.2 p (t/2) (fit.recenter hp) j i).2 p (mem_closedBall_self (by linarith)) q hq'
    have hs : t^(1+α)=(2:ℝ)^(1+α)*(t/2)^(1+α) := by
      rw [←Real.mul_rpow (by norm_num) (by linarith : 0≤t/2),show 2*(t/2)=t by ring]
    rw [hs,mul_assoc]
    exact (mul_le_mul h2 hh (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)) (by norm_num)).trans
      (by change 4*(A*d^α)≤16*A*d^α; nlinarith [mul_nonneg hA hdα])
  · have hd' : t≤4*d := by linarith [lt_of_not_ge near]
    have hpow : t^α≤4*d^α := by
      calc
        _ ≤ (4*d)^α := Real.rpow_le_rpow ht.le hd' ha.le
        _ = 4^α*d^α := Real.mul_rpow (by norm_num) hd
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hdα
    have hdif : t*|g j i p-g j i q|≤4*A := by
      have b := mul_le_mul_of_nonneg_left (abs_sub (g j i p) (g j i q)) ht.le
      linarith [amp hp,amp hq]
    calc
      _ = (t*|g j i p-g j i q|)*t^α := by rw [Real.rpow_add ht,Real.rpow_one]; ring
      _ ≤ (4*A)*(4*d^α) := mul_le_mul hdif hpow (Real.rpow_nonneg ht.le _) (by positivity)
      _ = _ := by ring

theorem least_interior_bound {g : I → I → E → ℝ} {o : E} {R α : ℝ}
    (he : ∃ A, InteriorBounds g o R α A) :
    ∃ A, InteriorBounds g o R α A ∧ ∀ B, InteriorBounds g o R α B → A≤B := by
  let S : Set ℝ := {B | InteriorBounds g o R α B}
  have hn : S.Nonempty := he
  have hl : BddBelow S := ⟨0,fun _ h => h.1⟩
  have h0 : 0≤sInf S := le_csInf hn (fun _ h => h.1)
  refine ⟨sInf S,⟨h0,fun x t ht j i => ⟨fun p hp => le_csInf hn (fun B hB => (hB.2 x t ht j i).1 p hp),?_⟩⟩,
    fun _ h => csInf_le hl h⟩
  intro p hp q hq
  by_cases e : p=q
  · subst q
    rw [sub_self,abs_zero,mul_zero]
    exact mul_nonneg h0 (Real.rpow_nonneg (norm_nonneg _) _)
  · have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) α
    apply (div_le_iff₀ hpos).mp
    exact le_csInf hn (fun B hB => (div_le_iff₀ hpos).mpr ((hB.2 x t ht j i).2 p hp q hq))

end Ricci5.Kummer.Schauder
