import Ricci5.KummerHorizonEnergy

/-! # Smoothness in the unnormalized period vector even across its zero -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Kummer.Forms
open scoped Quaternion InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : V → ℝ} {D : V → Spin} {Q : V → C2} {p : V}

omit [FlatShape]

def pure : Spin →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun v := imaginary (v 0) (v 1) (v 2)
  map_add' := by intro v w; ext <;> simp [imaginary]
  map_smul' := by intro r v; ext <;> simp [imaginary]
}

theorem axis_smooth (n : ContDiffAt ℝ ∞ D p) (g : ContDiffAt ℝ ∞ Q p) (w : C2) :
    ContDiffAt ℝ ∞ (fun y => axis (D y) (Q y) w) p := by
  change ContDiffAt ℝ ∞ (fun y => ⟪pure (D y)*quat (Q y),quat w⟫_ℝ) p
  apply ContDiffAt.inner ℝ <;> fun_prop

theorem energy_smooth (k : 0 < flatNorm (Q p)) (n : ContDiffAt ℝ ∞ D p)
    (g : ContDiffAt ℝ ∞ Q p) (w : C2) :
    ContDiffAt ℝ ∞ (fun y => energy (D y) (Q y) w) p := by
  have z : ContDiffAt ℝ ∞ (fun y => square (D y)) p := by unfold square; fun_prop
  have l : ContDiffAt ℝ ∞ (fun y => flatNorm (Q y)) p := by
    simp only [flatNorm,Complex.normSq_eq_norm_sq]
    exact ((contDiff_norm_sq ℂ).contDiffAt.comp _ g.fst).add
      ((contDiff_norm_sq ℂ).contDiffAt.comp _ g.snd)
  have u : ContDiffAt ℝ ∞ (fun y => fibre (D y) (Q y) w) p := by
    have d : ContDiffAt ℝ ∞ (fun y => (radialLinear (Q y) w).re) p := by
      simp only [re_flat]; apply ContDiffAt.inner ℝ <;> fun_prop
    exact (z.mul (d.pow 2)).add ((axis_smooth n g w).pow 2)
  have e : 0 ≤ square (D p) := by rw [square_eq]; exact sq_nonneg _
  have a := ALE.root_pos e k
  have b : ContDiffAt ℝ ∞ (fun y => ALE.root (square (D y)) (flatNorm (Q y))) p :=
    ((l.pow 2).add z).sqrt (by exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos k) e).ne')
  have d : ContDiffAt ℝ ∞ (fun y => ALE.deficit (square (D y)) (flatNorm (Q y))) p :=
    contDiffAt_const.div (b.mul (b.add l)) (mul_pos a (add_pos a k)).ne'
  have f : ContDiffAt ℝ ∞ (fun y => ALE.surplus (square (D y)) (flatNorm (Q y))) p :=
    contDiffAt_const.div (l.mul (b.add l)) (mul_pos k (add_pos a k)).ne'
  exact ((f.mul ((z.mul (l.mul contDiffAt_const)).sub u)).sub (d.mul u)).div l k.ne'

end Ricci5.Horizon
