import Ricci5.KummerOutsideDrive
import Ricci5.KummerEndLocalActual

/-! # Comparing the exterior cover radius to the physical radius inside a cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

open Kummer.CapMetric Kummer.CanonicalForm

omit [FlatShape] in
theorem norm (p : C2) (r : ℝ) : ‖Outer.off (flat (p,r))‖^2 = flatNorm p := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs,sq_abs,flatNorm,Complex.normSq_apply]
  change p.1.re^2 + p.1.im^2 + p.2.re^2 + p.2.im^2 = _
  ring

theorem half (b : Tip) (e : foot x = halfPeriod b + foot y) : ρ x = ρ y := by
  have l := translated (x:=x+axisPt (y 0 - x 0)) (y:=y) (b:=b)
    (by simp [axisPt,AxisHeat.e]) (by rw [foot_add,foot_axis,add_zero,e])
  exact (Outer.physical.axial _ _).symm.trans (invariant l)

theorem deck {b : Tip} (e : quotientPoint (foot x) = quotientPoint (halfPeriod b + foot y)) :
    ρ x = ρ y := by
  obtain ⟨z,h,_⟩ := foot_surjective (halfPeriod b + foot y) 0
  rw [←h] at e
  exact (radial e).trans (half b h)

theorem rho_flat {p : C2} (b : Tip) (d : Bool)
    (h : quotientPoint (foot x) = flatParam b d p) :
    ρ x ≤ Real.sqrt (radiusSq p) ∧
      (Real.sqrt (radiusSq p) ≤ Outer.physical.ι → ρ x = Real.sqrt (radiusSq p)) := by
  let w := (p.1,root p.2)
  have j : squareCover w = p := Prod.ext rfl (root_sq _)
  have q : ρ x = ρ (flat (coverFlat d w,0)) := by
    apply deck (b:=b)
    rw [h,foot_flat,Collar.cover_pair,← flatParam_flatPair]
    exact congrArg (flatParam b d) j.symm
  rw [q,←j,radiusSq_cover,←norm _ 0,Real.sqrt_sq (norm_nonneg _),Outer.off_norm]
  refine ⟨?_,Outer.physical.chart _⟩
  simpa only [normal_zero,sub_zero] using!
    Outer.physical.upper (flat (coverFlat d w,0)) Outer.physical.marks.zero_mem

end Ricci5.Outside
