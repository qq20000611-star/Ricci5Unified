import Ricci5.KummerOutsideMetric

/-! # Each regular point has a cone expansion or a Euclidean neighborhood -/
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

variable {S : ℝ} {f : BaseMetric.Path} {c₀ : Collar.Fits S} {W : Tensor}
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)

open Kummer.CanonicalForm Kummer.CapMetric CapRead
variable {q q' : C2} {d : Bool} {n₀ : ALE.Spin} {c₁ : Arc}

theorem has_stem (b : Tip) (d : Bool) (h : 0 < ρ x) (e : quotientPoint (foot x) = flatParam b d q)
    (m : q ∈ affineDomain) : ∃ w, Stem x b w d ∧ encodeFlat d w = q := by
  let w : C2 := (q.1,root q.2)
  have j : squareCover w = q := Prod.ext rfl (root_sq _)
  have k : w.2 ≠ 0 := by
    intro l
    have t := h.trans_le (rho_flat b d e).1
    rw [←j] at t
    simp [squareCover,l,radiusSq] at t
  have l := Collar.cover_lead d k
  have g : encodeFlat d (coverFlat d w) = q := (Collar.cover_encode d k).trans j
  have a : flatNorm (coverFlat d w) < coreRadius^2 := by
    rw [←radiusSq_cover,j]; exact m
  rw [←g,flatParam_encode _ _ _ l] at e
  rcases (Quotient.exact e : signSetoid.r (foot x) (halfPeriod b + Kummer.periods (coverFlat d w))) with t|t
  · exact ⟨_,⟨h,t,l,a⟩,g⟩
  refine ⟨-coverFlat d w,⟨h,?_,?_,?_⟩,?_⟩
  · rw [t,neg_add,neg_halfPeriod,map_neg]
  · rw [Collar.lead_minus]; exact neg_ne_zero.mpr l
  · rwa [Mark.mass_neg]
  · rwa [Collar.negative]

theorem everywhere (s : Collar.Fits S) (h : 0 < ρ x) :
    (project x).1 ∈ Kummer.exterior S ∨ ∃ b q d, Stem x b q d := by
  obtain ⟨i,p,e,m⟩ := active_charts_cover s.fit (project x).1
  cases i with
  | window => exact .inl m
  | cap b d =>
    have l := congrArg blowdown e
    rw [ChartIndex.blowdown_param] at l
    obtain ⟨w,k,_⟩ := has_stem b d h l.symm p.property
    exact .inr ⟨b,w,d,k⟩

theorem Stem.nonzero (h : Stem x b q d) : 0 < flatNorm q := by
  rw [←(encode_pullbacks d h.lead_ne).1]
  exact radiusSq_pos (Collar.normal h.lead_ne)

end Ricci5.Outside
