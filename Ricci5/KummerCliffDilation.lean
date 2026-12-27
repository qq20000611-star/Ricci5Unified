import Ricci5.KummerCliffAxes
import Ricci5.KummerCliffScale

/-! # Exact unit model and transformed perturbation in a germ of the bolt -/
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

def spin (v : Spin) := ((Mark.scale v)^2)⁻¹ • v

omit [FlatShape] in
theorem spin_band (h : Mark.Band v) : Mark.Band (spin v) :=
  h.rescale (inv_pos.mpr (sq_pos_of_pos h.scale_pos))

omit [FlatShape] in
theorem spin_mag (h : Mark.Band v) : magnitude (spin v) = 1 := by
  rw [spin,magnitude_scale _ (inv_pos.mpr (sq_pos_of_pos h.scale_pos)),h.sq,
    inv_mul_cancel₀ h.pos.ne']

theorem scale_entry (h : Mark.Band v) (u : Space4) (i j : Fin 4) :
    ((Mark.scale v)^2)⁻¹ *
      (weights (Mark.scale v) i * weights (Mark.scale v) j *
        Mark.affine v (dilate (Mark.scale v) (encode.symm u)) (basis i) (basis j)) =
    model (spin v) u i j := by
  let a := Mark.scale v
  have m := (spin_band h).dilate_affine h.scale_pos (encode.symm u) (basis i) (basis j)
  rw [show a^2 • spin v = v from smul_inv_smul₀ (sq_pos_of_pos h.scale_pos).ne' v,
    dilate_basis,dilate_basis] at m
  simp only [map_smul,smul_apply,smul_eq_mul] at m
  rw [mul_comm (weights _ i) (weights _ j),mul_assoc (weights _ j),m,inv_mul_cancel_left₀ (sq_pos_of_pos h.scale_pos).ne']
  rfl

def perturbation (s₀ : Solution L l) (t : ℝ) (u : Space4) :=
  Reframe.record (mass s₀ t) 0 false s₀.U (t+stop L) L.z (encode.symm u)

theorem plate_entry (s₀ : Solution L l) (t : ℝ) (p : C2) :
    Reframe.plate 0 false s₀.U (t+stop L) L.z p =
    live (perturb s₀ (central L.z)) (t,flat (p,L.z)) := by
  funext j
  change _ = (central L.z).pick ((central L.z).chart.symm (flat (p,L.z)))
    (s₀.U (t+stop L,(central L.z).chart.symm (flat (p,L.z)))) j
  rw [central,CapRead.realPoint_eq]
  rfl

theorem layer_entry (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L))
    (k : radiusSq (encode.symm u) ≤ patch)
    (n : radiusSq (encode.symm u) < 64 * mass s₀ t) (i j : Fin 4) :
    lifted s₀ t (insertSlice L.z u) i.succ j.succ =
      Mark.affine (phase s₀ t) (encode.symm u) (basis i) (basis j) +
      Reframe.plate 0 false s₀.U (t+stop L) L.z (encode.symm u) (key i.succ j.succ) := by
  have e : (t,eu (insertSlice L.z u)) ∈ region L (central L.z) :=
    ⟨d,near_cap L u (CapRead.inside fits (by linarith [fits.pos]))⟩
  have b := (Collar.near_bolt (phase_band s₀ d) fits.pos k n false).1
  rw [lifted,vertical s₀ e,profile,side_coordinates,plate_entry,lateral,flat.symm_apply_apply,←b]
  rfl

theorem small_layer (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) :
    ∀ᶠ u : Space4 in 𝓝 0,
      radiusSq (encode.symm (axisMap 0 (weights (mass s₀ t)) u)) ≤ patch ∧
      radiusSq (encode.symm (axisMap 0 (weights (mass s₀ t)) u)) < 64 * mass s₀ t := by
  have q := (CapMetric.radiusSq_continuous.comp
    (encode.symm.continuous.comp (axisMap_smooth 0 (weights (mass s₀ t))).continuous)).tendsto 0
  simp only [Function.comp_apply,origin,map_zero] at q
  rw [show radiusSq 0 = 0 by simp [radiusSq]] at q
  exact (q.eventually (ge_mem_nhds fits.pos)).and
    (q.eventually (gt_mem_nhds (mul_pos (by norm_num) (mass_pos s₀ d))))

theorem splitting (s₀ : Solution L l) (d : t ∈ Ioo 0 (stop L)) (w : magnitude v = 1)
    (i j : Fin 4) :
    (fun u => rescaled L.z (mass s₀ t) (lifted s₀ t) u i j) =ᶠ[𝓝 0]
    fun u => model v u i j + perturbation s₀ t u (key i.succ j.succ) := by
  filter_upwards [small_layer s₀ d] with u q
  change (mass s₀ t ^ 2)⁻¹ * (weights (mass s₀ t) i * weights (mass s₀ t) j *
    lifted s₀ t (insertSlice L.z (axisMap 0 (weights (mass s₀ t)) u)) i.succ j.succ) = _
  rw [layer_entry s₀ d q.1 q.2,dilate_coordinates,mul_add,mul_add,
    perturbation,Reframe.record,assign_scaled (mass_pos s₀ d),mass,
    scale_entry (phase_band s₀ d),of_magnitude ((spin_mag (phase_band s₀ d)).trans w.symm)]

end Ricci5.Cliff
