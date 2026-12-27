import Ricci5.KummerEpochFrame

/-! # Time, axial and transverse derivatives of the period curve -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Balance (Data Axial)
open Render (Material)
open Upgrade (slide)
open Pencil (along first second ticks data)
variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] {f : Spin × C2 → W₀}

variable (s₀ : Solution L l)

omit [FlatShape] in
theorem clock {F : Field} (d : Smooth T F z) (h : z.1 ∈ Ioo 0 T) :
    HasDerivAt (fun t => F (t,z.2)) (AtlasHeat.rate T F z) z.1 := by
  rw [AtlasHeat.rate,derivWithin_of_mem_nhds (Icc_mem_nhds h.1 h.2)]
  exact (d.time.differentiableAt (Icc_mem_nhds h.1 h.2)).hasDerivAt

theorem time_motion (m : z ∈ region L A) :
    HasDerivAt (fun t => (line s₀ (t,z.2)).value) (line s₀ z).speed z.1 := by
  apply hasDerivAt_pi.mpr
  intro j
  obtain ⟨k,_,_,d⟩ := phase_data s₀ m j
  rw [← d]
  exact clock (k.smooth.self_of_nhdsWithin ((interior L A).slabSet m)) m.1

theorem motion (m : z ∈ region L A) (i : Ix) :
    HasDerivAt (fun t => (line s₀ (slide i t z)).value)
      ((frame.e i).1 • (line s₀ z).slope) 0 ∧
    HasDerivAt (fun t => (line s₀ (slide i t z)).slope)
      ((frame.e i).1 • (line s₀ z).bend) 0 := by
  rw [step_axis]
  by_cases h : i = 0
  · subst i
    rw [ite_eq_left rfl,one_smul,one_smul]
    have n := (interior L A).slabSet m
    constructor
    · apply hasDerivAt_pi.mpr
      intro j
      obtain ⟨k,d,_⟩ := phase_data s₀ m j
      rw [← d]
      exact Render.spatial_rate (k.value.near.self_of_nhdsWithin n) _
    apply hasDerivAt_pi.mpr
    intro j
    obtain ⟨k,_,d,_⟩ := phase_data s₀ m j
    rw [← d]
    apply (Render.spatial_rate ((k.space 0).near.self_of_nhdsWithin n) 0).congr_of_eventuallyEq
    filter_upwards [(Render.tends 0 z).eventually ((interior L A).openSet.eventually_mem m)]
      with t l using (phase_data s₀ l j).2.1.symm
  rw [ite_eq_right h,zero_smul,zero_smul]
  have k (t : ℝ) : line s₀ (slide i t z) = line s₀ z := by
    have e : height (slide i t z).2 = height z.2 := by
      change (z.2 + t • Kummer.AxisHeat.e i) 0 = z.2 0
      simp [Kummer.AxisHeat.e,Ne.symm h]
    unfold line
    rw [e]
    rfl
  simp only [k]
  exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

end Ricci5.Epoch
