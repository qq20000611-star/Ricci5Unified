import Ricci5.KummerA5Reweight

/-! # Absolute convergence of the differentiated Gaussian packets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def packetMass (p : Params) (f : Fn) (u : Point) (j : ℕ) (b : ℝ) :=
  b^2 / μ₀ * ((b^j)⁻¹ * ∫ y, |packetFn p f u b j y|)

structure AbsoluteJet (p : Params) (f : Fn) (u : Point) (j : ℕ) : Prop where
  mem : u ∈ p.strip
  temp : Tempered (lifted p f)
  sum : Summable (fun i => packetMass p f u j (level p i))

variable {p : Params} {f : Fn} {u : Point} {j n : ℕ} {c b r ε M : ℝ}

theorem packetMass_nn (p : Params) (f : Fn) (u : Point) (j : ℕ) (d : 0 < b) :
    0 ≤ packetMass p f u j b := by
  have v := mass_pos
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (integral_nonneg fun _ => abs_nonneg _))

theorem packetMass_eq (p : Params) (f : Fn) (u : Point) (j : ℕ) (d : 0 < b) :
    packetMass p f u j b = wave p (fun x => |reweight p f u j x|) b 0 u := by
  simp only [wave,piece,sp_degree,pow_zero,inv_one,one_mul,avg]
  change _ = b^2/μ₀ * (∫ y, packetFn p (fun x => |reweight p f u j x|) u b 0 y)
  simp_rw [packet_abs,packet_reweight p f u d j,abs_mul,
    abs_of_pos (show 0 < (b^j)⁻¹ by positivity),integral_const_mul]
  rfl

theorem Input₁.packetMass_bound (a : Input₁ p c ε f M) (g : Region p c ε b r u)
    (l : j ≤ p.k+2) :
    packetMass p f u j b ≤ expense p c ε * M * r^p.γ * b^((2:ℝ)-j) := by
  have d := g.pos
  have h := g.rad
  have v := mass_pos
  have m := a.nn
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (a.absolute_average g (bandK.all (sp j))) (by positivity : 0 ≤ (b^j)⁻¹))
    (by positivity : 0 ≤ b^2/μ₀)).trans
  calc
    _ = (fee p c ε (jet K (sp j)) / μ₀) * M * r^p.γ * b^((2:ℝ)-j) := by
      rw [Real.rpow_sub d,Real.rpow_two,Real.rpow_natCast]; ring
    _ ≤ _ := by have := (expense_le a.radius p c l).1; gcongr

theorem Input₁.terminal_absolute (a : Input₁ p c ε f M) (l : j ≤ p.k) :
    AbsoluteJet p f (event p c) j := by
  refine ⟨(Box.event p c (r:=1) zero_le_one).mem,a.temp,?_⟩
  apply Summable.of_nonneg_of_le (fun i => packetMass_nn _ _ _ _ (level_pos p i)) _
    ((geo_summable p.base_pos (exponent_low l)).mul_left (expense p c ε * M))
  intro i
  have d := level_pos p i
  have h := a.packetMass_bound (j:=j) ⟨d,le_rfl,level_le p i,Box.event p c d.le,Or.inr rfl⟩
    (by omega)
  rw [mul_assoc _ (level p i^p.γ),←Real.rpow_add d,
    show p.γ + (2-(j:ℝ)) = exponent p j by unfold Params.γ exponent; ring] at h
  exact h

theorem Input₁.local_absolute (a : Input₁ p c ε f M) (l : level p n ≤ ε)
    (e : Box p c (level p n) u) (q : j ≤ 1) : AbsoluteJet p f u j := by
  refine ⟨e.mem,a.temp,(summable_nat_add_iff n).mp ?_⟩
  simp only [level,Nat.add_comm _ n,scale_add p.base n]
  apply Summable.of_nonneg_of_le
    (fun i => packetMass_nn _ _ _ _ (scale_pos (level_pos p n) i)) _
    ((geo_summable (level_pos p n) (small_order q)).mul_left (expense p c ε*M*level p n^p.γ))
  intro i
  exact a.packetMass_bound ⟨scale_pos (level_pos _ _) i,scale_le (level_pos _ _) i,
    level_le _ _,e,Or.inl l⟩ (by omega)

end Ricci5.Kummer.Terminal
