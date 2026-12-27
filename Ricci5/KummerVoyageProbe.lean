import Ricci5.KummerVoyagePath
import Ricci5.KummerVoyageAngle

/-! # Actual exterior observations give admissible paths -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Voyage

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Kummer.Terminal Terminal.Mirror
open Outside (Above foot)
open BaseMetric (lateral height)
variable {x' : E} {U₀ : Tensor} {i₀ : Tip} {u v l B : ℝ}
variable (Q : ∀ i, Probe (w.index i))

def location (i : ℕ) (z : Y) := (zoom (Q i).shift (Q i).radius (Q i).x).act z

theorem probe (m : z.1 ∈ Ioo (0:ℝ) 1) (h : ‖z.2‖ ≤ 2) :
    Path w (fun i => (location Q i z).1) (fun i => (Q i).gain c)
      (fun i => (location Q i z).2) := by
  refine ⟨fun i => (Q i).valid.clear h,?_,2*(3:ℝ)^(c+1),Eventually.of_forall fun i =>
    Optics.charge (Q i) e (Ioo_subset_Icc_self m) h⟩
  let a := min z.1 (1-z.1)
  have b : 0 < a := lt_min m.1 (sub_pos.mpr m.2)
  have k := shrink_pos L
  refine ⟨a*(shrink L/2)^2,by positivity,fun i => ?_⟩
  let r := rad (fun i => (location Q i z).2) i
  have d : r < 2*ρ (Q i).x := ((Q i).valid.separate h).2
  have l : shrink L/2 * r ≤ (Q i).radius := by
    rw [Probe.radius,span]
    linarith [mul_lt_mul_of_pos_left d k]
  have q : 0 ≤ r := ((Q i).valid.clear h).le
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) b.le
  rw [mul_pow,←mul_assoc] at v
  change _ ≤ (Q i).shift + (Q i).radius^2*z.1 ∧
    (Q i).shift + (Q i).radius^2*z.1 + _ ≤ _
  have s : a ≤ z.1 := min_le_left _ _
  have t : a ≤ 1-z.1 := min_le_right _ _
  constructor <;> linarith [(Q i).bounded.1,(Q i).fits,
    mul_le_mul_of_nonneg_right s (sq_nonneg (Q i).radius),
    mul_le_mul_of_nonneg_right t (sq_nonneg (Q i).radius)]

end Ricci5.Voyage
