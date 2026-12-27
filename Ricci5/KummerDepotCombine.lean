import Ricci5.KummerDepotWeights

/-! # Cancellation of the normalization in the exact equation on the cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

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

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

variable (run : Parcel.Run L c p) (H₀ : ∀ i, Focus (run.index i))

def adjusted (i : ℕ) (j : Fin 3) (x : Point) :=
  Cascade.correction L (run.index i).l (run.index i).H (run.state i) (run.change i)
    0 (x.1-L.b) (Circle.exp x.2) j

theorem equality (i : ℕ) (h : RegularField (run.index i).T L.p.α (run.state i))
    (k : atTime (start (H₀ i)) (radius (H₀ i)) y ∈ Icc 0 (run.index i).T) (j : Fin 3) :
    normal c (H₀ i) *
      TestZone.read patch (run.index i).path (run.change i) 0
        (atTime (start (H₀ i)) (radius (H₀ i)) y)
        (Circle.exp (angle (H₀ i).u (radius (H₀ i)) y)) j -
    factor H₀ i * price c H₀ i * Echo.signal run.archive
      (shifted H₀) (scale H₀) (base H₀) 0 i y j =
    scaled (H₀ i) (normal c (H₀ i)) (adjusted run i j) y := by
  simp only [scaled,adjusted,mapPoint,add_sub_cancel_left,Cascade.correction_eq k,
    Pi.add_apply,Echo.signal,CapWrite.shifts,Pi.neg_apply]
  change _ - multiplier (H₀ i) * weight c (H₀ i) * -CapRead.moment
    (run.index i).path (run.index i).T patch ((run.error i)⁻¹ • run.state i) 0
      (atTime (start (H₀ i)) (radius (H₀ i)) y)
      (Circle.exp (angle (H₀ i).u (radius (H₀ i)) y)) j = _
  rw [CapRead.moment_scale fits (CapRead.good h L.p.holder) k
    (run.index i).valid.ready.toThin,Pi.smul_apply,smul_eq_mul,mul_neg,sub_neg_eq_add,
    ←mul_assoc,Parcel.Run.error,relation,mul_add]

theorem decay (e₀ : L.p.m = 1000) (u : 1300 ≤ c) (d : c+1 ≤ 2996)
    (h : z ∈ slab 1) (s₀ : ‖z.2‖ ≤ 2) (j : Fin 3) :
    Decays p 1 L.p.α (fun i => scaled (H₀ i) (normal c (H₀ i)) (adjusted run i j)) z := by
  apply ((difference run H₀ e₀ u d h s₀ 0 j).sub
    (echo (w:=run.archive) H₀ e₀ h s₀ 0 j)).congr
  filter_upwards [joint_fst.eventually run.active,(valid (w:=run.archive) H₀ h).maps]
    with y b k using equality run H₀ _ b.regular k j

end Ricci5.Depot
