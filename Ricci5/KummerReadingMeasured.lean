import Ricci5.KummerReadingMargins

/-! # Norm and value information extracted from one normalized read -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)

def measure (M t r : ℝ) (x : E) (F : Field) : Field :=
  fun y => M⁻¹ * F ((zoom t r x).act y)

structure Measured (α M T r : ℝ) (x : E) (t : ℝ) (F G : Field) (ε : ℝ) : Prop where
  smooth : ∀ y ∈ region (early r t), Smooth 1 (measure M (start T r t) r x F) y
  whole : Whole (region (early r t)) (tower 1 (measure M (start T r t) r x F)) 2 α 1
  source : Bdd (region (early r t)) (r^2 • measure M (start T r t) r x G) ε

namespace Measured
variable (a : Measured α M T r x t F G ε) (h : Admits T r t) (p : 0 < M)
include a h p

theorem value : |F (t,x)| ≤ M := by
  have e : |measure M (start T r t) r x F (center T r t,0)| ≤ 1 :=
    a.whole.sup [] (by decide) _ h.mark
  rw [measure,h.reconstruct,abs_mul,abs_inv,abs_of_pos p] at e
  simpa using (inv_mul_le_iff₀ p).mp e

theorem force : |G (t,x)| ≤ M/r^2 * ε := by
  have e := a.source _ h.mark
  dsimp only [Pi.smul_apply,smul_eq_mul,measure] at e
  rw [h.reconstruct,abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_inv,abs_of_pos p] at e
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact (inv_mul_le_iff₀ p).mp ((le_div_iff₀' (sq_pos_of_pos h.pos)).mpr e)

end Measured

end Ricci5.Reading
