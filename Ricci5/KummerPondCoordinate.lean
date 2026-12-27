import Ricci5.KummerPondCover

/-! # Recovering each tensor value by a bounded linear map from one observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

open CapRead (realPoint site)
open CapScale (dilate)
variable {q : C2} {b : Tip} {d : Bool}

def retraction (r : ℝ) (E : Fibre ≃ₗ[ℝ] Fibre) (g : ℝ) :=
  g⁻¹ • (E.symm.toLinearMap.comp (assign (frame r⁻¹)))

omit [FlatShape] in
theorem retract (h : 0 < r) (E : Fibre ≃ₗ[ℝ] Fibre) (g : ℝ) (k : 0 < g) (v : Fibre) :
    retraction r E g (g • assign (frame r) (E v)) = v := by
  have e : (frame r).comp (frame r⁻¹) = ContinuousLinearMap.id ℝ _ := by
    ext x : 1
    simpa only [inv_inv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using CapLens.inverse (inv_pos.mpr h) x
  rw [map_smul,retraction,LinearMap.smul_apply,LinearMap.comp_apply,←assign_comp,e,assign_id,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,smul_inv_smul₀ k.ne']

theorem recover (a : Stage L) (m : t ∈ Icc 0 a.T) (P : FiveManifold) (c : ℝ) :
    ∃ q : RingAt a, ∃ z ∈ Zone, ∃ H : Fibre →ₗ[ℝ] Fibre,
      ∀ U, H (fun j => read c q j U z) = U (t,P) := by
  rcases place a m P with ⟨q,rfl,rfl⟩|⟨q,rfl,rfl⟩
  · let z : Y := (Reading.center a.T q.radius q.t,0)
    let g := q.gain c
    have k : 0 < g := inv_pos.mpr (q.valid.positive c)
    let E := Outside.frame q.x
    refine ⟨.inl q,z,⟨Weighted.sub _ q.valid.admits.mark,by simp [z]⟩,g⁻¹ • E.symm.toLinearMap,?_⟩
    intro U
    have l : (fun j => read c (.inl q) j U z) = g • E (U (q.t,project q.x)) := by
      funext j
      rw [read_outer,show (Lens.zoom q.shift q.radius q.x).act z = (q.t,q.x) from
        q.valid.admits.reconstruct q.x,Outside.component_eq (z:=(q.t,q.x)) q.valid.regular]
      rfl
    rw [l,map_smul,LinearMap.smul_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      smul_inv_smul₀ k.ne']
  let z : Y := (Reading.center a.T q.radius q.t,0)
  let x := realPoint q.b q.d (dilate q.mass q.p) q.u
  let E := (site q.b q.d (arc_at q.u).choose).pick x
  refine ⟨.inr q,z,⟨Weighted.sub _ q.admits.mark,by simp [z]⟩,
    retraction q.mass E (q.gain c),?_⟩
  intro U
  have y : atTime q.shift q.radius z = q.t := congrArg Prod.fst (q.admits.reconstruct q.origin)
  have l : (fun j => read c (.inr q) j U z) = q.gain c • assign (frame q.mass) (E (U (q.t,x))) := by
    funext j
    rw [read_core,y,show angle q.u q.radius z = q.u by simp [Microscope.angle,z],
      show lateral z.2 = 0 by simp [lateral,z],smul_zero,add_zero]
    rfl
  rw [l]
  exact retract q.positive E _ (q.gain_pos c) _

end Ricci5.Pond
