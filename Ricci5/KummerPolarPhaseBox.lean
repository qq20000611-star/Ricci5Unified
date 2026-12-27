import Ricci5.KummerEulerSmooth
import Mathlib.MeasureTheory.Function.Jacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Half-open periods for both Euler angles, including the phase shift of the fibre. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open Real MeasureTheory

abbrev turns := Ioc (0:ℝ) (2*π)

theorem phase_congr_iff (x y : ℝ) :
    phase x = phase y ↔ ∃ n : ℤ, x = y + (n:ℝ)*(2*π) := by
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    have k := congrArg Complex.im h
    simpa [Complex.mul_im,Complex.mul_re,mul_assoc] using k
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [h]
    push_cast
    ring

theorem turn_unique {x y : ℝ} (hx : x ∈ turns) (hy : y ∈ turns) {n : ℤ}
    (eq : x = y + (n:ℝ)*(2*π)) : x = y := by
  rcases lt_trichotomy n 0 with hn|hn|hn
  · have e : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [eq,hx.1,hy.2,mul_le_mul_of_nonneg_right e pi_pos.le]
  · simp [hn] at eq
    exact eq
  · have e : 1 ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    linarith only [eq,hx.2,hy.1,mul_le_mul_of_nonneg_right e pi_pos.le]

theorem phase_turn (t : ℝ) : ∃ x ∈ turns, ∃ n : ℤ, t = x + (n:ℝ)*(2*π) := by
  have hp : 0 < 2*π := by positivity
  refine ⟨toIocMod hp 0 t,by simpa using toIocMod_mem_Ioc hp 0 t,toIocDiv hp 0 t,?_⟩
  have h := self_sub_toIocMod hp 0 t
  rw [zsmul_eq_mul] at h
  linarith

theorem phase_norm_one (t : ℝ) : ‖phase t‖ = 1 := by
  have h := phase_unit t
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (phase t)]

theorem phase_coords (z w : ℂ) : ∃ p ∈ turns, ∃ q ∈ turns,
    (‖z‖:ℂ) * phase (-p) = z ∧ (‖w‖:ℂ) * phase (q+p) = w := by
  obtain ⟨p,hp,n,hn⟩ := phase_turn (-z.arg)
  obtain ⟨q,hq,m,hm⟩ := phase_turn (w.arg-p)
  have h1 : phase (-p) = phase z.arg := (phase_congr_iff _ _).mpr ⟨n,by linarith⟩
  have h2 : phase (q+p) = phase w.arg := (phase_congr_iff _ _).mpr
    ⟨-m,by push_cast; linarith⟩
  exact ⟨p,hp,q,hq,by rw [h1]; exact Complex.norm_mul_exp_arg_mul_I z,
    by rw [h2]; exact Complex.norm_mul_exp_arg_mul_I w⟩


end Ricci5.Kummer.EHBolt
