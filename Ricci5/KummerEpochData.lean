import Ricci5.KummerEpochPatch

/-! # Parabolic regularity and pointwise positivity on each open patch -/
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

variable (s₀ : Solution L l)

theorem fields (m : z ∈ region L A) (j : J) :
    Second (stop L) L.p.α (perturb s₀ A j) z := by
  obtain ⟨a,d,_,h⟩ := select s₀ m
  exact h.second (Ward.state s₀.bound d A (move (stop L) z) m.2.1
    ⟨h.old.1.le,h.old.2.le⟩ j)

theorem definite (m : z ∈ region L A) :
    Canvas.definite (plate patch A.index) (line s₀ z) (perturb s₀ A) z := by
  obtain ⟨a,d,g,h⟩ := select s₀ m
  have k := s₀.safe a d _ s₀.bound A (move (stop L) z) m.2 ⟨h.old.1.le,h.old.2.le⟩
  rw [d,g] at k
  exact k

theorem ready (m : z ∈ region L A) :
    Canvas.Ready (stop L) (plate patch A.index) (line s₀ z) (perturb s₀ A) z :=
  ⟨Canvas.plate_sound (band s₀ m) fits.pos _ _,
    fun j => (fields s₀ m j).smooth.self_of_nhdsWithin ((interior L A).slabSet m),definite s₀ m⟩

theorem temporal (m : z ∈ region L A) :
    timeRate (stop L) (perturb s₀ A) z =
      timeRate (duration L) (A.take s₀.U) (move (stop L) z) := by
  obtain ⟨a,d,_,h⟩ := select s₀ m
  have k : move (stop L) z ∈ slab a.T := ⟨h.old.1.le,h.old.2.le⟩
  refine Eq.trans ?_ (WaveFront.same h.old (time m).old _ _)
  funext j
  exact h.rate_eq ((Ward.state s₀.bound d A (move (stop L) z) m.2.1 k j).smooth.self_of_nhdsWithin k)

end Ricci5.Epoch
