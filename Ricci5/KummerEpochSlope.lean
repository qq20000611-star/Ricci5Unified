import Ricci5.KummerEpochParameters

/-! # A first-order composition theorem including axial slopes -/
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

abbrev SetOfSlots := ((Fin 3 ⊕ J) ⊕ Ix) ⊕ Fin 3

def assemble (x : SetOfSlots → ℝ) : Param :=
  (extract (Calculus.split fun i => x (.inl i)),fun i => x (.inr i))

omit [FlatShape] in
theorem assembled : ContDiff ℝ ∞ assemble := by
  have k (i : SetOfSlots) : ContDiff ℝ ∞ (fun f : SetOfSlots → ℝ => f i) :=
    (ContinuousLinearMap.proj i : (SetOfSlots → ℝ) →L[ℝ] ℝ).contDiff
  exact (extract_smooth.comp (Calculus.split_smooth.comp
    (contDiff_pi.mpr fun i => k (.inl i)))).prodMk (contDiff_pi.mpr fun i => k (.inr i))

theorem regular_first (m : z ∈ region L A) {φ : Param → ℝ}
    (d : ContDiffAt ℝ ∞ φ (param s₀ A z)) :
    AtlasHeat.First (stop L) L.p.α (φ ∘ param s₀ A) z := by
  let F := Sum.elim (phase s₀) (perturb s₀ A)
  let Q := Sum.elim F (fun i (y : Y) => y.2 i)
  let R := Sum.elim Q (fun i => ds 0 (phase s₀ i))
  have j : ∀ i, Second (stop L) L.p.α (Q i) z :=
    Calculus.combine (Calculus.combine (fun i => (phase_data s₀ m i).1) (fields s₀ m))
      (fun i => Calculus.location L.p.holder (positive L) i)
  have k : ∀ i, AtlasHeat.First (stop L) L.p.α (R i) z := by
    rintro (i|i)
    · exact (j i).value
    exact (phase_data s₀ m i).1.space 0
  have e (y : Y) (l : y ∈ region L A) : assemble (Calculus.vec R y) = param s₀ A y :=
    Prod.ext rfl (funext fun i => (phase_data s₀ l i).2.1)
  have t : ContDiffAt ℝ ∞ (φ ∘ assemble) (Calculus.vec R z) := by
    apply ContDiffAt.comp _ _ assembled.contDiffAt
    rwa [e _ m]
  apply (Calculus.first L.p.holder k (t.of_le (by simp))).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((interior L A).openSet.mem_nhds m)]
    with y l using congrArg φ (e y l)

end Ricci5.Epoch
