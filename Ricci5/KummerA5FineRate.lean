import Ricci5.KummerA5Freeze

/-! # Extra Hölder factor for every packet containing a spatial derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def sharpCost (p : Params) := upto 4 (fun w => shiftCost p * mass (jet K w) p.k / μ₀)
theorem sharpCost_pos (p : Params) : 0 < sharpCost p := upto_pos _ _

structure Strong (p : Params) (c : ℝ) (f : Fn) (M : ℝ) : Prop where
  nn : 0 ≤ M
  data : Data (lifted p f)
  boxes : AllF p c f M

variable {p : Params} {c b r M : ℝ} {f : Fn} {u : Point} {w : Word} {j : ℕ}

namespace Strong
variable (a : Strong p c f M)
include a

theorem rate (g : Region p c r b r u) (s : HasSpace w) (l : degree w ≤ 4) :
    |piece b (lifted p f) w (up p u)| ≤ sharpCost p * M * r^(p.γ-p.α) *
      b^(2+p.α-degree w) := by
  have d := g.pos
  have h := g.rad
  have m := a.nn
  have j := mass_pos
  have e := cancelled_slot bandK.kernel a.data s d (up p u) (a.boxes.shift m g)
  have t : shiftCost p * mass (jet K w) p.k / μ₀ ≤ sharpCost p :=
    upto_le (fun w => shiftCost p * mass (jet K w) p.k / μ₀) l
  rw [piece,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < b^2 / μ₀),
    abs_of_pos (by positivity : 0 < (b^degree w)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
    (by positivity)) (by positivity)).trans
  calc
    _ = shiftCost p * mass (jet K w) p.k / μ₀ * M * r^(p.γ-p.α) *
        b^(2+p.α-degree w) := by
      rw [Real.rpow_sub d,Real.rpow_add d,Real.rpow_two,Real.rpow_natCast]; ring
    _ ≤ _ := by gcongr

theorem spatial (g : Region p c r b r u) (s : 1 ≤ j) (l : j ≤ 4) :
    |wave p f b j u| ≤ sharpCost p * M * r^(p.γ-p.α) * b^(2+p.α-j) := by
  have a' : HasSpace (sp j) := by
    cases j with
    | zero => omega
    | succ i => exact HasSpace.head _ _
  simpa only [wave,sp_degree] using a.rate g a' (by simpa using l)

theorem temporal (g : Region p c r b r u) (s : 1 ≤ j) (l : j ≤ 2) :
    |waveT p f b j u| ≤ p.a * (sharpCost p * M * r^(p.γ-p.α)) * b^(p.α-j) := by
  have a' : HasSpace (none::sp j) := by
    cases j with
    | zero => omega
    | succ i => exact (HasSpace.head _ _).cons none
  have v := a.rate g a' (by simp [cost]; omega)
  simp only [degree_cons,cost,sp_degree,Nat.cast_add,Nat.cast_ofNat,
    show 2+p.α-(2+j) = p.α-j by ring] at v
  rw [waveT,abs_mul,abs_of_pos p.speed,mul_assoc p.a]
  exact mul_le_mul_of_nonneg_left v p.speed.le
end Strong

end Ricci5.Kummer.Terminal
