import Ricci5.KummerA5Joint

/-! # The two low derivatives as absolutely convergent integrals on the entire strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn} {u : Point} {M b : ℝ} {j : ℕ}

def gaussianCost (p : Params) (M : ℝ) (j : ℕ) :=
  (∫ y, |jet K (sp j) y|) * (roughFactor p * M) / μ₀

theorem GlobalF.packet_mass (a : GlobalF p f M) (m : 0 ≤ M) (u : Point)
    (j : ℕ) (d : 0 < b) :
    packetMass p f u j b ≤ gaussianCost p M j * b^((2:ℝ)-j) := by
  let H := jet K (sp j)
  have l := a.lift m
  have g := bandK.all (sp j)
  have t : Integrable H := g.rapid.integrable g.smooth.continuous.measurable
  have e : (∫ y, |packetFn p f u b j y|) ≤ (∫ y, |jet K (sp j) y|) * (roughFactor p*M) := by
    rw [←integral_mul_const]
    apply integral_mono ((of_bounded l.data).packetFn_int u d j).abs (t.abs.mul_const _)
    intro y
    change |packetFn p f u b j y| ≤ |jet K (sp j) y| * (roughFactor p*M)
    rw [packetFn,abs_mul]
    exact mul_le_mul_of_nonneg_left (l.bound _) (abs_nonneg _)
  have s := mass_pos
  rw [packetMass,gaussianCost,Real.rpow_sub d,Real.rpow_two,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ (b^j)⁻¹)) (by positivity : 0 ≤ b^2/μ₀)).trans_eq
  ring

theorem GlobalF.absolute_jet (a : GlobalF p f M) (m : 0 ≤ M) (e : u ∈ p.strip)
    (l : j ≤ 1) : AbsoluteJet p f u j := by
  refine ⟨e,of_bounded (a.lift m).data,?_⟩
  apply Summable.of_nonneg_of_le (fun i => packetMass_nn _ _ _ _ (level_pos p i)) _
    ((geo_summable p.base_pos (small_order l)).mul_left (gaussianCost p M j))
  exact fun i => a.packet_mass m _ _ (level_pos p i)

theorem lagJet_zero (p : Params) (f : Fn) (u : Point) :
    lagJet p f u 0 = convolution p f u := by
  ext h
  simp only [lagJet,integrand,iteratedDeriv_zero,convolution]

theorem GlobalF.integral (a : GlobalF p f M) (m : 0 ≤ M) (e : u ∈ p.strip) :
    IntegrableOn (convolution p f u) (past p u) ∧ flow p f 0 u = integralHeat p f u := by
  simpa only [lagJet_zero,integralHeat,past] using!
    (a.absolute_jet m e (j:=0) (by decide)).lag_integral

end Ricci5.Kummer.Terminal
