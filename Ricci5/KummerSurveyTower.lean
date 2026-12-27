import Ricci5.KummerSurveyScale

/-! # Recovering the physical derivatives from normalized observations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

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
open Reading (start center)
variable {G : Field} {ε : ℝ}

structure Charge (T : ℝ) (F : Field) (z : Y) (M r : ℝ) : Prop where
  value : |F z| ≤ M
  first : ∀ i, |r * ds i F z| ≤ M
  second : ∀ i j, |r^2 * ds i (ds j F) z| ≤ M
  time : |r^2 * rate T F z| ≤ M

theorem cancel {a : ℝ} (p : 0 < M) (b : |M⁻¹ * r * a| ≤ 1) : |r*a| ≤ M := by
  rw [mul_assoc,abs_mul,abs_inv,abs_of_pos p] at b
  simpa using (inv_mul_le_iff₀ p).mp b

theorem measure (a : Measured α M T r x t F G ε) (h : Admits T r t) (p : 0 < M)
    (q : Smooth T F (t,x)) : Charge T F (t,x) M r := by
  let z : Y := (Reading.center T r t,0)
  let m := zoom (Reading.start T r t) r x
  have e : m.act z = (t,x) := h.reconstruct x
  have s : Smooth T F (m.act z) := e.symm ▸ q
  have u : m.Inside 1 T z := Lens.zoom_inside Admits.nn (by simpa using h.end_le) _ _
  have v := a.whole
  refine ⟨a.value h p,fun i => cancel p ?_,fun i j => cancel p ?_,cancel p ?_⟩
  · have j := Lens.ds_zoom (x:=x) (t:=Reading.start T r t) (r:=r) (z:=z) (F:=F)
      (s.space.differentiableAt (by simp)) M⁻¹ i
    rw [h.reconstruct] at j
    rw [←j]
    exact v.sup [some i] (show 1 ≤ 2 by decide) _ h.mark
  · have l := Lens.ds2_zoom (x:=x) (t:=Reading.start T r t) (r:=r) (z:=z) s M⁻¹ i j
    rw [h.reconstruct] at l
    rw [←l]
    exact v.sup [some i,some j] (show 2 ≤ 2 by decide) _ h.mark
  · have l := Lens.inspect_rate s u one_pos (Weighted.sub _ h.mark) M⁻¹
    rw [h.reconstruct] at l
    rw [←l]
    exact v.sup [none] (by decide) _ h.mark

end Ricci5.Survey
