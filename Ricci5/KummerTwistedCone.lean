import Ricci5.KummerTwistedSmooth

/-! # Smooth metric tensors at zero transverse area off the axis -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

theorem uncut_regular (k : 0 < flatNorm (A l)) (a : ContDiffAt ℝ ∞ c l)
    (d : ContDiffAt ℝ ∞ A l) (e : ContDiffAt ℝ ∞ B l) :
    ContDiffAt ℝ ∞ (fun p => ALE.uncutEnergy (c p) (A p) (B p)) l := by
  have u : ContDiffAt ℝ ∞ (fun p => flatNorm (A p)) l := by unfold flatNorm; fun_prop
  have g := add_pos_of_pos_of_nonneg (sq_pos_of_pos k) (sq_nonneg (c l))
  have r : ContDiffAt ℝ ∞ (fun p => ALE.rad (c p) (flatNorm (A p))^2) l := by
    simp only [ALE.rad_sq]
    exact ((u.pow 2).add (a.pow 2)).sqrt g.ne'
  have z : ALE.rad (c l) (flatNorm (A l))^2 ≠ 0 := by
    rw [ALE.rad_sq]; exact (Real.sqrt_pos.mpr g).ne'
  have h : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply ContDiffAt.add
  · apply ContDiffAt.mul (r.div (u.pow 2) (pow_ne_zero _ k.ne'))
    unfold CanonicalForm.area; fun_prop
  · apply ContDiffAt.mul (contDiffAt_const.div r z)
    unfold radialLinear; fun_prop

theorem cone_symm (b : ℝ) (q : C2) : Symm (cone b q) := by
  intro x y; exact bil_symm _ _ _

theorem cone_zero (k : 0 < flatNorm q) : cone 0 q = euclid := by
  have g (j : C2) : cone 0 q j j = euclid j j := by
    rw [cone_diag,euclid_diag]
    have u := ALE.metric_scale zero_lt_one k 0 j
    simpa only [one_smul,zero_pow (by norm_num : 2 ≠ 0),zero_div,zero_mul,sub_eq_zero] using u
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro j
  rw [(cone_symm _ _).polar,g,g,g,←euclid_symm.polar]

theorem active (b : ℝ) (h : 0 ≤ b) (k : 0 < flatNorm q) : Positive (cone b q) := by
  rcases h.eq_or_lt with rfl|e
  · rw [cone_zero k]; exact flat_positive
  exact cone_positive e k

theorem resize (k : 0 < r) (b : ℝ) (q : C2) : cone b (r • q) = cone (b/r^2) q := by
  have g (w : C2) :
      ALE.uncutEnergy b (r • q) w = ALE.uncutEnergy (b/r^2) q w := by
    rw [ALE.uncut_scale k,ALE.uncutEnergy,ALE.rad_sq,ALE.root,div_pow,←pow_mul]
  apply ContinuousLinearMap.ext; intro i
  apply ContinuousLinearMap.ext; intro j
  rw [(cone_symm _ _).polar,(cone_symm _ q).polar]
  simp only [cone_diag,g]

end Ricci5.Twisted
