import Ricci5.KummerCliffDilation

/-! # Normed observations at the physical event with no change of angular chart -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open BaseMetric (placed tangent height lateral Good)
open Canvas (Room frame decode sample point plate)
open AxialFamily (patch fits)
open HeatGauge (eu)
open AtlasHeat Parametrix
open Nonlinear (Solution)
open Epoch (stop region perturb law chart)
variable [FlatShape] {L : Kummer.Main.Setup} {l t : ℝ} {A : Site} {z : Y} {x : Space5}
open EguchiHanson LocalMetric AdaptedGeometry
open Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
variable {s₀ : Solution L l} {p q : C2} {r : ℝ} {v : Spin} {i j : Fin 4}
open Outside (duration duration_pos)
open Epoch (input)
variable {θ : ℝ} {u : Space4}
open Kummer.CapScale (dilate)
open Spatial (unit)
open Nonlinear (order)

open Panel (Stage)
open CapLens (Core)
open Convey (Zone)
open Microscope (atTime)

theorem found (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) :
    ∃ (a : Stage L) (q : Core a), a.l = l ∧ q.t = t+stop L ∧ q.u = L.z ∧
      q.b = 0 ∧ q.d = false ∧ q.p = 0 ∧ q.mass = mass s₀ t ∧
      q.clockSize = clock L t := by
  obtain ⟨a,b,h,m⟩ := Epoch.select s₀ (near_central d)
  have e : t+stop L ∈ Icc 0 a.T := ⟨m.old.1.le,m.old.2.le⟩
  have angle : L.z ∈ Icc (-Real.pi) Real.pi := by
    rw [s₀.location]; constructor <;> linarith [Real.pi_pos]
  let q : Core a := ⟨t+stop L,L.z,0,false,0,e,angle,by norm_num⟩
  refine ⟨a,q,b,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  change Mark.scale (AxialFamily.family L a.T a.l a.H (t+stop L) (Circle.exp L.z)) = _
  rw [AxialFamily.at_angle a.cut a.phase,AxialFamily.stamp_on _ e,mass,phase_period,b,h]
  rfl

theorem observe (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) (j : J) :
    ∃ (τ : ℝ) (F : Field), (τ,0) ∈ Zone ∧
      Glass.Estimate Zone 1 L.p.α (Safety.budget l) F ∧
      ∀ u, perturbation s₀ t u j = amplitude s₀ t * F (τ,focus L u) := by
  obtain ⟨a,q,e,b,h,z₀,z₁,z₂,r,c⟩ := found s₀ d
  let τ := Reading.center a.T q.radius q.t
  refine ⟨τ,Pond.read order (.inr q) j s₀.U,
    ⟨Weighted.sub _ q.admits.mark,by simp⟩,Pond.expanded s₀.bound e (.inr q) j,?_⟩
  intro u
  have k : atTime q.shift q.radius (τ,focus L u) = q.t :=
    congrArg Prod.fst (q.admits.reconstruct q.origin)
  have y : Microscope.angle q.u q.radius (τ,focus L u) = L.z := by
    rw [Microscope.angle,focus_value]
    change q.u + q.radius * 0 = _
    simpa using h
  have v : q.p + Reading.shrink L • lateral (focus L u) = encode.symm u := by
    rw [z₂,zero_add,focus_value,lateral,flat.symm_apply_apply]
    exact smul_inv_smul₀ (Reading.shrink_pos L).ne' _
  have g : amplitude s₀ t = (q.gain order)⁻¹ := by
    rw [Core.gain,r,c,inv_div]; rfl
  rw [Pond.read_core,k,b,y,v,z₀,z₁,r,g,inv_mul_cancel_left₀ (q.gain_pos order).ne']
  rfl

end Ricci5.Cliff
