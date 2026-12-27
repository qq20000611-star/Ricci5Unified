import Ricci5.KummerMarkRegular

/-! # Joint regularity of the untapered metric and its spacetime shifts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {n : WithTop ℕ∞}

variable [FlatShape]

theorem generator_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (e : ContDiffAt ℝ ∞ g p₀) :
    ContDiffAt ℝ ∞ (fun p => generator (f p) (g p) (A p)) p₀ := by
  have l := back_smooth h a d
  exact (arm_smooth h a l e).sub ((dgo h a l).clm_apply
    (cover_smooth h.pos ((ALE.regular.area h.1).comp _ a) l (spin_smooth h a e)))

theorem uncut_smooth (h : 0 < c p₀) (k : 0 < flatNorm (A p₀))
    (a : ContDiffAt ℝ ∞ c p₀) (d : ContDiffAt ℝ ∞ A p₀) (e : ContDiffAt ℝ ∞ B p₀) :
    ContDiffAt ℝ ∞ (fun p => ALE.uncutEnergy (c p) (A p) (B p)) p₀ := by
  have r := (rad_smooth h a d).pow 2
  have u : ContDiffAt ℝ ∞ (fun p => flatNorm (A p)) p₀ := by unfold flatNorm; fun_prop
  have l : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  apply ContDiffAt.add
  · apply ContDiffAt.mul (r.div (u.pow 2) (pow_ne_zero _ k.ne'))
    unfold CanonicalForm.area; fun_prop
  · apply ContDiffAt.mul (contDiffAt_const.div r (pow_ne_zero _ (ALE.rad_pos h _).ne'))
    unfold radialLinear; fun_prop

theorem length_smooth (h : Band (f p₀)) (k : 0 < flatNorm (A p₀))
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) (e : ContDiffAt ℝ ∞ B p₀) :
    ContDiffAt ℝ ∞ (fun p => length (f p) (A p) (B p)) p₀ :=
  uncut_smooth h.pos (by rwa [h.back_mass]) ((ALE.regular.area h.1).comp _ a)
    (back_smooth h a d) ((dback h a d).clm_apply e)

end Ricci5.Mark
