import Ricci5.KummerA5GaussianJet

/-! # Transferring the axial derivatives to a source depending on the evaluation point -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def reweight (p : Params) (f : Fn) (u : Point) (j : ℕ) : Fn :=
  fun v => ratio p j (u.1-v.1) (u.2-v.2) * f v

def packetFn (p : Params) (f : Fn) (u : Point) (b : ℝ) (j : ℕ) : AxisHeat.Field :=
  fun y => jet K (sp j) y * sample b (lifted p f) (up p u) y

variable {p : Params} {u : Point} {f : Fn} {j : ℕ} {b : ℝ}

theorem packet_reweight (p : Params) (f : Fn) (u : Point) (d : 0 < b) (j : ℕ)
    (y : AxisHeat.Y) :
    packetFn p (reweight p f u j) u b 0 y = (b^j)⁻¹ * packetFn p f u b j y := by
  obtain ⟨t,w⟩ := y
  rw [packetFn,packetFn,sp,jet_nil,original_eq,original_eq,axial_gaussian p d _ j]
  unfold original
  by_cases m : (u.1 - b^2 / p.a * t, u.2 - b*coord w 0) ∈ p.strip
  · rw [indicator_of_mem m,indicator_of_mem m]
    simp only [reweight,sub_sub_cancel]
    field_simp
  simp [m]

theorem K_nn (y : AxisHeat.Y) : 0 ≤ K y := by
  by_cases v : 0 < y.1
  · rw [K,heat_apply]
    exact mul_nonneg (mul_nonneg (cut_nn _) (Real.rpow_nonneg v.le _)) (Real.exp_pos _).le
  rw [bandK.supported y (fun e => v (window_pos e))]

theorem packet_abs (p : Params) (f : Fn) (u : Point) (b : ℝ) (y : AxisHeat.Y) :
    packetFn p (fun x => |f x|) u b 0 y = |packetFn p f u b 0 y| := by
  obtain ⟨t,w⟩ := y
  rw [packetFn,packetFn,sp,jet_nil,abs_mul,abs_of_nonneg (K_nn _),original_eq,original_eq,
    original,original,abs_div,abs_of_pos p.speed]
  by_cases m : (u.1 - b^2 / p.a * t, u.2 - b*coord w 0) ∈ p.strip <;> simp [m]

theorem Tempered.packetFn_int (a : Tempered (lifted p f)) (u : Point) (d : 0 < b)
    (j : ℕ) : Integrable (packetFn p f u b j) := a.packet (bandK.kernel.jet (sp j)) d _

theorem Tempered.reweight_int (a : Tempered (lifted p f)) (u : Point) (d : 0 < b)
    (j : ℕ) : Integrable (packetFn p (reweight p f u j) u b 0) := by
  rw [funext (packet_reweight p f u d j)]
  exact (a.packetFn_int u d j).const_mul _

theorem wave_reweight (p : Params) (f : Fn) (u : Point) (d : 0 < b) (j : ℕ) :
    wave p (reweight p f u j) b 0 u = wave p f b j u := by
  simp only [wave,piece,sp_degree,pow_zero,inv_one,one_mul,avg]
  change b^2/μ₀ * (∫ y, packetFn p (reweight p f u j) u b 0 y) =
    b^2/μ₀ * ((b^j)⁻¹ * (∫ y, packetFn p f u b j y))
  rw [funext (packet_reweight p f u d j),integral_const_mul]

end Ricci5.Kummer.Terminal
