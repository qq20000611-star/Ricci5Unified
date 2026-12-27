import Ricci5.KummerMainInputPhase
import Ricci5.KummerMainFamily

/-! # All admissible physical inputs in a common exact chart at each axial point -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open CanonicalForm Forms Forms.IndependentMarking PeriodChart
variable [FlatShape] {E : Triple} {d : ModeConstants 1 1} {ε : ℝ} {K L D : ℕ → ℝ}

def rangeFactor (d : ModeConstants 1 1) := min 1 d.d

omit [FlatShape] in
theorem range_pos (d : ModeConstants 1 1) : 0 < rangeFactor d :=
  lt_min zero_lt_one d.dp

omit [FlatShape] in
theorem range_ball (s : Setup) (d : ModeConstants 1 1) (l : ℝ) :
    s.sector (s.size (rangeFactor d)*l^2) ⊆ s.ball l :=
  sector_sub (min_le_left _ _)

namespace Chart
variable (A : s.Chart l u d ε K L D)

def fiber (E : Triple) : ModeSlice A.P A.R :=
  A.family (s.coordinate l E u)

omit [FlatShape] in
theorem localized (h : u ∈ s.domain) (a : 0 < l)
    (e : E ∈ s.sector (s.size (rangeFactor d)*l^2)) :
    s.coordinate l E u ∈ d.ball := by
  have b := inside h a (sector_div (range_pos d) e) d.dp
  rw [show min 1 d.d = rangeFactor d from rfl,smul_inv_smul₀ (range_pos d).ne'] at b
  exact b

theorem calibrated (h : u ∈ s.domain) (a : 0 < l)
    (e : E ∈ s.sector (s.size (rangeFactor d)*l^2)) :
    B1Slice (A.fiber E) (s.labels l E u) ∧
    (∀ side, (A.fiber E).exactPeriods side = s.labels l E u) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      ((A.fiber E).M.modeFamily (A.fiber E).A (A.fiber E).seq (A.fiber E).Q))) = 48 := by
  have v := localized h a e
  have g := A.estimate.geometry _ v
  rw [A.transition,centralLabel_formula (ref_pos h a),reconstruct h a] at g
  refine ⟨g,fun side => ?_,g.modes.dim⟩
  have q := A.estimate.toGluingFamily.exact_map side v
  rw [A.transition,centralLabel_formula (ref_pos h a),reconstruct h a] at q
  exact q

end Chart

def Prepared (s : Setup) (d : ModeConstants 1 1) (ε : ℝ) (K L D : ℕ → ℝ)
    (δ l : ℝ) : Prop :=
  s.Small l ∧ (∀ u ∈ s.domain, Nonempty (s.Chart l u d ε K L D)) ∧
    s.Admits (s.size (rangeFactor d)) δ

theorem prepare (s : Setup) :
    ∃ d : ModeConstants 1 1, ∃ ε : ℝ, ∃ K L D : ℕ → ℝ, ∃ δ : ℝ,
    0 < d.d ∧ 0 < ε ∧ (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧
    B1Uniform d ε ∧ 0 < δ ∧ ∀ᶠ l in 𝓝[>] 0, s.Prepared d ε K L D δ l := by
  obtain ⟨d,ε,K,L,D,p,i,k,l,w,m,t⟩ := s.families
  obtain ⟨δ,j⟩ := s.admits (mul_pos (range_pos d) s.width_pos)
  exact ⟨d,ε,K,L,D,δ,p,i,k,l,w,m,j.pos,t.mono fun _ y => ⟨y.1,y.2,j⟩⟩

end Setup

end Ricci5.Kummer.Main
