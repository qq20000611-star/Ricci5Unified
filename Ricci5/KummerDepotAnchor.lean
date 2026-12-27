import Ricci5.KummerDepotClock

/-! # Uniform anchors for arbitrary choices of the physical centre -/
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

variable (H₀ : ∀ i, Focus (w.index i))

def shifted (H : ∀ i, Focus (B i)) (i : ℕ) := start (H i)
def scale (H : ∀ i, Focus (B i)) (i : ℕ) := radius (H i)
def base (H : ∀ i, Focus (B i)) (i : ℕ) := (H i).u
def price (c : ℝ) (H : ∀ i, Focus (B i)) (i : ℕ) := weight c (H i)

theorem valid (h : z ∈ slab 1) :
    Timed p 1 (time w) (shifted H₀) (scale H₀) z := by
  refine ⟨Eventually.of_forall fun _ => pos _,h,?_⟩
  filter_upwards [joint_fst.eventually (admits w.small H₀),
    joint_snd.eventually self_mem_nhdsWithin] with v a b using a.maps b

theorem bounds (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    let R := mass w (shifted H₀) (scale H₀) (base H₀) z
    ∀ᶠ i in p, (H₀ i).mass/8 ≤ R i ∧ R i ≤ 8*(H₀ i).mass ∧
      Rescaling.clock L (shifted H₀) (scale H₀) (base H₀) z i ≤ 2*(H₀ i).size ∧
      (H₀ i).extent/2 ≤ (Echo.anchor w (shifted H₀) (scale H₀) (base H₀) z i).extent := by
  intro R
  filter_upwards [admits w.small H₀,Echo.thin w] with i a b
  have q := move (F:=H₀ i) h d a (by linarith [b (H₀ i),(H₀ i).positive])
  refine ⟨q.1,q.2.1,q.2.2.1,?_⟩
  have j : atTime (shifted H₀ i) (scale H₀ i) z ∈ Icc 0 (w.index i).T := a.maps h
  unfold Focus.extent Focus.pin Echo.anchor
  simp only [ite_eq_left j]
  exact q.2.2.2

theorem anchor (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    ∃ r, Anchor w 1 (shifted H₀) (scale H₀) (base H₀) (price c H₀) z r := by
  have b := bounds H₀ h d
  apply extract (θ:=base H₀) one_pos (valid H₀ h)
  · refine ⟨4,by norm_num,?_⟩
    filter_upwards [b] with i l
    rw [show scale H₀ i = 2 * (H₀ i).mass from rfl]
    linarith only [l.2.1]
  · refine ⟨16,?_⟩
    filter_upwards [b] with i l
    rw [show scale H₀ i = 2 * (H₀ i).mass from rfl]
    linarith only [l.1]
  refine ⟨8*(2:ℝ)^(c+1),?_⟩
  filter_upwards [b] with i j
  rw [mul_div_assoc]
  exact Optics.cost (r:=Rescaling.clock L (shifted H₀) (scale H₀) (base H₀) z i)
    (C₀:=8) (C₁:=2) e (H₀ i).positive.le (H₀ i).pos (Real.sqrt_nonneg _)
    (positive w _ _ _ z i) (by linarith only [j.1]) j.2.2.1 (by norm_num)

end Ricci5.Depot
