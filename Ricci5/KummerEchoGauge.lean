import Ricci5.KummerEchoGrid

/-! # The radial averaging gauge for every anchored physical measurement -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

def spin (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i : ℕ) (y : Y) :=
  (w.index i).path (atTime (σ i) (δ i) y) (Circle.exp (angle (θ i) (δ i) y))

def period (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (z : Y) (i : ℕ) (y : Y) :=
  (mass w σ δ θ z i ^ 2)⁻¹ • spin w σ δ θ i y

def area (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i : ℕ) (y : Y) :=
  magnitude (spin w σ δ θ i y)

theorem band (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i : ℕ) (y : Y) :
    Mark.Band (spin w σ δ θ i y) := (w.index i).valid.ready.band _ _

theorem narrow (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i : ℕ) (y : Y) :
    Real.sqrt (area w σ δ θ i y) ≤ 1/144 := (w.index i).valid.ready.small _ _

omit [FlatShape] in
theorem center (a u : ℝ) (z y : Y) :
    angle (angle u a z) a (Tracking.reset z y) = angle u a y := by
  change u+a*z.2 0+a*(y.2 0-z.2 0) = _
  rw [Microscope.angle]; ring

include m

theorem track : ∃ v ∈ Mark.directions, Track p T L.p.α (period w σ δ θ z) z v := by
  obtain ⟨v,k,q⟩ := Grid.select p (anchor w σ δ θ z)
  refine ⟨v,k,((grid m).track q).translate.congr ?_ rfl⟩
  filter_upwards [joint_fst.eventually (size m)] with y h
  rw [Microscope.phase,h]
  change _ • (w.index y.1).path _ (Circle.exp
    (angle (angle (θ y.1) (δ y.1) z) (δ y.1) (Tracking.reset z y.2))) = _
  rw [center]
  rfl

theorem gauge :
    Averaging.Gauge p T L.p.α (mass w σ δ θ z) (area w σ δ θ) z := by
  obtain ⟨v,k,q⟩ := track m
  have j := q.comp ((ALE.regular.area (Mark.allowed k).1).of_le (by simp))
  have u : Track p T L.p.α (fun i y => area w σ δ θ i y/mass w σ δ θ z i^2) z 1 := by
    refine j.congr ?_ k.1
    filter_upwards with y
    rw [period,PeriodFrame.magnitude_scale _
      (inv_pos.mpr (sq_pos_of_pos (Rescaling.positive _ _ _ _ _ _))),inv_mul_eq_div]
    rfl
  exact ⟨⟨Averaging.escapes w.small,Rescaling.positive _ _ _ _ _,collapse _ _ _ _ _,
    Eventually.of_forall fun _ => (band _ _ _ _ _ _).pos,u.limit⟩,u.control⟩

end Ricci5.Echo
