import Ricci5.KummerA5Pointwise

/-! # Freeze only the spatial variable at each sampled source time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def fixedFoot (p : Params) (b : ℝ) (u : Point) (y : Y) : Point :=
  ((foot p b u y).1,u.2)

def shiftCost (p : Params) := (1+p.gainT)^(p.γ-p.α)/p.a
theorem shiftCost_pos (p : Params) : 0 < shiftCost p := by
  have := p.gain_pos; have := p.speed; unfold shiftCost; positivity

variable {p : Params} {c b r M : ℝ} {f : Fn} {u : Point} {y : Y}

theorem foot_dx (p : Params) (u : Point) (y : Y) (d : 0 < b) :
    distP (fixedFoot p b u y) (foot p b u y) ≤ b * size y := by
  have v : (foot p b u y).2 = u.2 - b * coord y.2 0 := by
    simp [foot,down,up,δ,coord,e]
  simp only [distP,fixedFoot,sub_self,abs_zero,Real.sqrt_zero,add_zero,v,
    sub_right_comm u.2 _ u.2,zero_sub,abs_neg,abs_mul,abs_of_pos d]
  exact mul_le_mul_of_nonneg_left ((coord_le _ _).trans (size_space _)) d.le

theorem fixed_eq (p : Params) (f : Fn) (g : up p u - δ b y ∈ slab p.length) :
    sample b (freeze (lifted p f) (up p u).2) (up p u) y =
      f (fixedFoot p b u y) / p.a := by
  rw [sample,freeze,lifted_eq f (show ((up p u-δ b y).1,(up p u).2) ∈ slab p.length from g)]
  simp only [down,up,foot,fixedFoot,coord_one]

theorem AllF.shift (a : AllF p c f M) (m : 0 ≤ M)
    (g : Region p c r b r u) (y : Y) :
    |sample b (lifted p f) (up p u) y -
      sample b (freeze (lifted p f) (up p u).2) (up p u) y| ≤
      shiftCost p * M * r^(p.γ-p.α) * b^p.α * size y ^ p.k := by
  have d := g.pos
  have j := g.rad
  have z := size_pos y
  have q := p.gain_pos
  have w := shiftCost_pos p
  by_cases t : up p u - δ b y ∈ slab p.length
  · let L := (1+p.gainT)*r*size y
    have l : 0 < L := by unfold L; positivity
    have x := g.box.join (foot_close p u y d) (show foot p b u y ∈ p.strip from down_mem t)
    have v : Box p c L (foot p b u y) := x.inc g.extent
    have e : r ≤ L := by
      apply le_trans _ (g.extent (y:=y)); exact le_add_of_nonneg_right (by positivity)
    have i : Box p c L (fixedFoot p b u y) := v.corner (g.box.inc e)
    have s := (a l).osc i v (mul_pos d z) (foot_dx p u y d)
    rw [fixed_eq p f t,sample,lifted_eq f t,←sub_div,abs_div,abs_of_pos p.speed]
    apply (div_le_div_of_nonneg_right s p.speed.le).trans
    calc
      _ = shiftCost p * M * r^(p.γ-p.α) * b^p.α * size y ^ p.γ := by
        unfold L shiftCost
        rw [Real.mul_rpow (by positivity : 0 ≤ (1+p.gainT)*r) z.le,
          Real.mul_rpow (by positivity) j.le,Real.mul_rpow d.le z.le]
        conv => rhs; rw [show size y^p.γ = size y^(p.γ-p.α) * size y^p.α by
          rw [←Real.rpow_add z,sub_add_cancel]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (γ_size _ _) (by positivity)
  rw [sample,sample,freeze,lifted_off _ t,lifted_off _ (show
    ((up p u-δ b y).1,(up p u).2) ∉ slab p.length from t),sub_zero,abs_zero]
  positivity

end Ricci5.Kummer.Terminal
