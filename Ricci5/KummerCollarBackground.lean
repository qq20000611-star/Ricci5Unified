import Ricci5.KummerCollarRegular
import Ricci5.KummerCollarDeck

/-! # The background on the punctured cover with fixed outer splice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {D : E → Spin →L[ℝ] Spin}

def metric (S : ℝ) (v : Spin) (x : C2) : Tensor :=
  (1 - fraction S x) • euclid + fraction S x • leaf v (guide v) x

def liftMap (S : ℝ) (v : Spin) (x : C2) :=
  fraction S x • shift v (guide v) (fderiv ℝ guide v) x

theorem smooth (h : Band (f p₀)) (m : 0 < flatNorm (A p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (S : ℝ) :
    ContDiffAt ℝ ∞ (fun z => metric S (f z) (A z)) p₀ ∧
    ContDiffAt ℝ ∞ (fun z => liftMap S (f z) (A z)) p₀ := by
  have l : ContDiffAt ℝ ∞ (fun z => fraction S (A z)) p₀ :=
    Radial.cutoff_smooth.contDiffAt.comp _ (f:=fun z => flatNorm (A z)/S)
      (by unfold flatNorm; fun_prop)
  have g := (guide_smooth h).comp p₀ a
  have r := (guide_smooth h).fderiv_right (m:=∞) (by simp)
  exact ⟨(((contDiffAt_const (c:=(1:ℝ))).sub l).smul (contDiffAt_const (c:=euclid))).add
    (l.smul (leaf_smooth h (guide_band h) m a g d)),
    l.smul (shift_smooth h (guide_band h) a g d (r.comp p₀ a))⟩

theorem symmetric (S : ℝ) (v : Spin) (x : C2) : Symm (metric S v x) := by
  intro i j
  simp only [metric,add_apply,smul_apply,euclid_symm i j,leaf_symm v (guide v) x i j]

theorem positive (h : Band v) (d : 0 < flatNorm x) (S : ℝ) : Positive (metric S v x) := by
  intro j k
  have a : 0 ≤ fraction S x := Radial.cutoff_nonneg _
  have b : 0 ≤ 1 - fraction S x := sub_nonneg.mpr (Radial.cutoff_le_one _)
  have u := leaf_pos h (guide_band h) d j k
  have l := flat_positive j k
  simp only [metric,add_apply,smul_apply,smul_eq_mul]
  rcases eq_or_lt_of_le a with e|e
  · simpa [←e] using l
  exact add_pos_of_nonneg_of_pos (mul_nonneg b l.le) (mul_pos e u)

theorem deck (h : Band v) (S : ℝ) (x : C2) :
    metric S v (-x) = metric S v x ∧ liftMap S v (-x) = -liftMap S v x := by
  simp [metric,liftMap,fraction,mass_neg,leaf_neg (guide_band h),shift_neg (guide_band h)]

end Ricci5.Collar
