import Ricci5.KummerParcelJets

/-! # Commutation of the tensor two-jet with parabolic observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

open Tracking
open Spatial (unit)
variable {T α : ℝ} {D : ℕ → J → Field}

open Kummer.Residual Lens
variable {o d g : ℝ} {V₀ W : J → Field}

omit [FlatShape] in
theorem transform_dilate (h : Jet Space5) (r : ℝ) :
    Canvas.transform (h.dilate r) = (Canvas.transform h).dilate r := by
  apply jet_ext <;> intros <;> rfl

omit [FlatShape] in
theorem observed (a : ∀ j, Smooth 1 (V₀ j) z)
    (m : ∀ j, Smooth T (W j) ((zoom t r x).act z))
    (n : V₀ = inspectAll d t r x W) :
    Canvas.sample V₀ z = d • (Canvas.sample W ((zoom t r x).act z)).dilate r := by
  rw [←Canvas.transform_eq a,←Canvas.transform_eq m,layers a m n,Canvas.transform.map_smul d,transform_dilate]

omit [FlatShape] in
theorem twice (h : Jet Room) (d g r : ℝ) :
    (d • h.dilate r).dilate g = d • h.dilate (r*g) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change g • (d • r • h.d) = d • (r*g) • h.d
    rw [smul_comm g,smul_smul g r,mul_comm g]
  change g^2 • (d • r^2 • h.dd) = d • (r*g)^2 • h.dd
  rw [smul_comm (g^2),smul_smul (g^2) (r^2),mul_comm (g^2),mul_pow]

omit [FlatShape] in
theorem dilates (r : ℝ) : ContDiff ℝ 1 (fun h : Jet Room => h.dilate r) := by
  unfold Jet.dilate Jet.val Jet.d Jet.dd
  fun_prop

theorem unit_view {A : Tensor →ₗ[ℝ] J → Field} (e : A U = inspectAll g t r x W)
    (k : 0 < g) (m : 0 < M) :
    A (M⁻¹ • U) = inspectAll (M / g)⁻¹ t r x W := by
  rw [map_smul,e]
  funext j y
  simp only [Pi.smul_apply,inspectAll,inspect,smul_eq_mul]
  field_simp

end Ricci5.Parcel
