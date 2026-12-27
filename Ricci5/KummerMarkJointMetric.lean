import Ricci5.KummerMarkPositive
import Ricci5.KummerALEAffineRegular

/-! # Smooth parameter dependence through the exceptional divisor -/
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

open Kummer.EHBolt

def innerField (side : Bool) (v w : Spin) (p : C2) :=
  - ALE.affineField side (magnitude v) (spin v w) p

theorem marked_smooth (h : Band (f p₀)) (k : 0 < flatNorm (A p₀))
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun z => marked (f z) (A z)) p₀ := by
  apply form_smooth (fun _ => marked_symm _ _)
  intro j
  simp_rw [marked_diag]
  exact length_smooth h k a d contDiffAt_const

theorem innerField_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (e : ContDiffAt ℝ ∞ g p₀) (side : Bool) :
    ContDiffAt ℝ ∞ (fun z => innerField side (f z) (g z) (A z)) p₀ :=
  (ALE.field_smooth (B:=magnitude ∘ f) (P:=A) h.pos ((ALE.regular.area h.1).comp _ a) d (spin_smooth h a e)
     le_rfl side).neg

theorem affine_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) :
    ContDiffAt ℝ ∞ (fun z => affine (f z) (A z)) p₀ := by
  apply form_smooth (fun _ => affine_symm _ _)
  intro j
  simp_rw [affine_diag,metricSquare]
  have e : ContDiffAt ℝ ∞ (fun z => EHBolt.momentum (magnitude (f z)) (A z)) p₀ := by
    simp_rw [EHBolt.momentum,add_comm (magnitude _ ^ 2)]
    exact ALE.scaleSq_smooth h.pos ((ALE.regular.area h.1).comp _ a) d le_rfl
  have w := weight_smooth.contDiffAt.comp _ d.fst
  have s : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  refine ((e.div (w.pow 2) (pow_ne_zero _ (weight_pos _).ne')).mul contDiffAt_const).add ?_
  apply ContDiffAt.mul (contDiffAt_const.div (contDiffAt_const.mul e)
    (mul_pos (by norm_num : (0:ℝ) < 4) (momentum_pos h.pos _)).ne')
  simp_rw [vertical,complex_weight,coefficient]
  fun_prop

end Ricci5.Mark
