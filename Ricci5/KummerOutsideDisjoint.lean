import Ricci5.KummerOutsideCone

/-! # The pulse vanishes on the full moving moment supports -/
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
open Kummer.PeriodFrame (magnitude)
open CapRead (realPoint)
variable {p₀ : C2} {d : Bool} {S : ℝ} {f : BaseMetric.Path}

theorem disappears (h : 0 < r) (e : ρ x ≤ r) (v : Modes n) (a T t : ℝ) :
    control r a T n v (t,project x) = 0 := by
  by_cases l : 0 < ρ x
  · apply (frame x).injective
    rw [map_zero]
    funext j
    exact (view r a T v l j t).trans (by rw [gate_inside h e,zero_mul]; rfl)
  exact exceptional (P:=project x) (mt (positive x).mpr l) (input r a T n v) _

theorem zero_at (h : 0 < r) (m : p₀ ∈ affineDomain) (e : radiusSq p₀ ≤ r^2)
    (v : Modes n) (a T t s : ℝ) (b : Tip) (d : Bool) :
    control r a T n v (t,realPoint b d p₀ s) = 0 := by
  by_cases l : blowdown (realPoint b d p₀ s).1 ∈ Kummer.regular
  · obtain ⟨x,_,q⟩ := project_onto _ l
    have k : quotientPoint (foot x) = flatParam b d p₀ := by
      change blowdown (project x).1 = _
      rw [q,CapRead.actual _ _ m]
      rfl
    rw [←q]
    exact disappears h ((rho_flat _ _ k).1.trans ((Real.sqrt_le_iff).mpr ⟨h.le,e⟩)) _ _ _ _
  exact exceptional l (input r a T n v) t

theorem orthogonal (l : Collar.Fits S) (h : 0 < r) (m : ∀ t y, Mark.Band (f t y))
    (e : ∀ t y, 16 * Mark.scale (f t y) ≤ r^2)
    (v : Modes n) (a T L : ℝ) : TestZone.Orthogonal S L f (control r a T n v) := by
  intro t _ b y
  obtain ⟨s,rfl⟩ : ∃ s, Circle.exp s = y := ⟨_,Circle.exp_arg _⟩
  rw [TestZone.at_exp l]
  refine (TestZone.pick_eq (m _ _).pos (H:=0) ?_).trans (TestZone.pick_zero _)
  intro x q
  have w : radiusSq (BoltFrame.point false x) ≤ r^2 := by
    rw [EndLocal.radius q.1]
    exact (EndLocal.radial (m t _) q).trans (e _ _)
  have u : CapRead.field S b (control r a T n v) t s false (BoltFrame.point false x) = 0 := by
    by_cases p : BoltFrame.point false x ∈ affineDomain
    · rw [CapRead.field,CapRead.get,zero_at h p w,map_zero,map_zero,smul_zero]
    exact CapRead.outside l p _ _ _ _ _
  ext i j
  refine (Spatial.entry _ i j).symm.trans ?_
  rw [BoltFrame.material_at,u]
  rfl

end Ricci5.Outside
