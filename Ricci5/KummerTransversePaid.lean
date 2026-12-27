import Ricci5.KummerTransverseContinuous

/-! # Uniform integrability and control through a compact strip of areas -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

open Kummer.PeriodFrame
open scoped Quaternion
variable {ξ v : Spin} {A₀ : Y → Spin} {u₀ v₀ : ι → Field} {P : ι → Y → Spin}
  {H' : ι → Y → Bool → C2 → Form C2}

variable {I : Type} [TopologicalSpace I] {S₀ : Set I} {c : I → ℝ}
  {W : I → Bool → C2 → Form C2}

theorem band_of (p : Real.sqrt b ≤ 1/144) (h : u ∈ ALE.box)
    (e : rad b (u 0) ≤ 4 * opening b) : u ∈ band := by
  have j : u 0 ≤ 1 := le_of_not_gt fun t => e.not_gt (restricted p t)
  let q : EulerShell := (u 0,u 1,u 2,u 3)
  have a : coords q = u := by funext i; fin_cases i <;> rfl
  have g : coords q ∈ ALE.box := a.symm ▸ h
  exact a ▸ band_mem (q:=q) g j

theorem rad_bound (p : Real.sqrt b ≤ 1/144) (e : rad b w ≤ 4 * opening b) :
    rad b w ≤ 1 := by
  have u : opening b ^ 2 = Real.sqrt b := Real.sq_sqrt (Real.sqrt_nonneg _)
  nlinarith

variable [FlatShape]

theorem Observed.paid (l : Observed S₀ c W) (s : IsCompact S₀) :
    ∃ M > (0:ℝ), ∀ t ∈ S₀, VolumeRead.Paid (c t) (material (W t)) M := by
  let F := Bool × Fin 4 × Fin 4
  have r (g : F) := (s.prod (compact_sector g.1)).exists_bound_of_continuousOn
    (l.side g.1 g.2.1 g.2.2)
  choose M h using r
  obtain ⟨N,m⟩ := (Set.finite_range M).bddAbove
  refine ⟨max 1 N,by positivity,fun t k =>
    ⟨(l.2.1 _ k).1,by positivity,(l.input k).2,?_⟩⟩
  intro x u p i j
  have q := (l.2.1 _ k).2.1
  have e := sector_side (band_of q u p)
  rw [adapted (l.input k).1 (l.2.1 _ k).1 u.1 (Transverse.side x),← Real.norm_eq_abs]
  refine (h (Transverse.side x,i,j) (t,x) ⟨k,e⟩).trans ?_
  exact ((m (mem_range_self (Transverse.side x,i,j))).trans (le_max_right _ _)).trans
    (le_div_self (by positivity) (ALE.rad_pos (l.2.1 _ k).1 _) (rad_bound q p))

end Ricci5.Transverse
