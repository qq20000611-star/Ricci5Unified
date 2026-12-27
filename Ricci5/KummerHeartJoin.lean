import Ricci5.KummerHeartPast

/-! # Gluing a zero trace with its vanishing time derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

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
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

omit [FlatShape]

theorem join (q : Smooth 1 F (0,x)) (a : F (0,x) = 0) (d : rate 1 F (0,x) = 0) :
    HasDerivAt (fun t => past F (t,x)) 0 0 := by
  have h : HasDerivWithinAt (fun t => F (t,x)) 0 (Icc 0 1) 0 := by
    have b : HasDerivWithinAt (fun t => F (t,x)) (rate 1 F (0,x)) (Icc 0 1) 0 :=
      q.time.hasDerivWithinAt
    rwa [d] at b
  have u : HasDerivWithinAt (fun t => past F (t,x)) 0 (Icc 0 1) 0 :=
    h.congr (fun y k => ite_eq_left k.1) (ite_eq_left le_rfl)
  have v : HasDerivWithinAt (fun t => past F (t,x)) 0 (Iio 0) 0 := by
    apply (hasDerivWithinAt_const 0 (Iio 0) (0:ℝ)).congr
    · exact fun _ k => ite_eq_right (not_le.mpr k)
    simp [past,a]
  apply (u.union v).hasDerivAt
  filter_upwards [gt_mem_nhds zero_lt_one] with y k
  exact (le_or_gt 0 y).imp (fun h => ⟨h,k.le⟩) id

end Ricci5.Heart
