import Ricci5.KummerOutsidePeriodic

/-! # Linear descent with zero values on the exceptional set -/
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

def down (R : J → Field) (z : ℝ × FiveManifold) : Fibre := by
  classical
  exact if h : blowdown z.2.1 ∈ Kummer.regular then
    let x := (project_onto _ h).choose
    (frame x).symm (live R (z.1,x))
  else 0

def descend : (J → Field) →ₗ[ℝ] Tensor where
  toFun := down
  map_add' R Q := by
    funext z
    simp only [Pi.add_apply,down]
    split
    · exact map_add _ _ _
    exact (add_zero _).symm
  map_smul' a R := by
    funext z
    simp only [down,Pi.smul_apply,RingHom.id_apply]
    split
    · rename_i h
      let x := (project_onto _ h).choose
      exact map_smul (frame x).symm a (live R (z.1,x))
    exact (smul_zero _).symm

theorem exceptional (h : blowdown P.1 ∉ Kummer.regular) (R : J → Field) (t : ℝ) :
    descend R (t,P) = 0 := by
  change down _ _ = _
  rw [down,dite_eq_right h]

theorem Periodic.up (d : Periodic R) (h : 0 < ρ x) (t : ℝ) :
    frame x (descend R (t,project x)) = live R (t,x) := by
  have m : blowdown (project x).1 ∈ Kummer.regular := (positive _).mp h
  change frame x (down _ _) = _
  rw [down,dite_eq_left m]
  have j := (project_onto _ m).choose_spec
  exact d.consistency h j.1 j.2.symm t

theorem Periodic.symmetric (d : Periodic R) : ProductAtlas.Symmetric (descend R) := by
  intro g
  funext ⟨t,P⟩
  by_cases h : blowdown P.1 ∈ Kummer.regular
  · obtain ⟨x,m,rfl⟩ := project_onto P h
    obtain ⟨y,k,l⟩ := foot_surjective (halfPeriod g.toAdd.1 + foot x) (angle g (x 0))
    obtain ⟨n,e,q⟩ := shift m g k l
    apply (frame x).injective
    rw [q,d.up n,d.up m,d.shifted g k l]
  have j : blowdown (travel g P).1 ∉ Kummer.regular := by
    obtain ⟨b,e⟩ := not_not.mp h
    change Kummer.translate g.toAdd.1 (blowdown P.1) ∉ _
    rw [←e]
    exact fun f => f ⟨g.toAdd.1+b,(translate_tip _ _).symm⟩
  apply ((Site.base P).pick P).injective
  rw [act_at g (Site.member_base P),exceptional j,exceptional h,map_zero,map_zero,map_zero]

end Ricci5.Outside
