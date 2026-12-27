import Ricci5.KummerMainLabels
import Ricci5.KummerMainApertures
import Ricci5.KummerOrbitB1

/-! # Uniform compact Kummer charts on the three-component input ball -/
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

/-- One chart handles the whole input ball at a fixed base point. In
particular the transition radius and the marking are fixed on the ball. -/
structure Chart (s : Setup) (l : ℝ) (u : Point) (d : ModeConstants 1 1)
    (ε : ℝ) (K L D : ℕ → ℝ) where
  R : ℝ
  P : BackgroundScale
  family : Labels → ModeSlice P R
  pos : 0 < R
  transition : R^8 = s.ref l u
  estimate : B1Family d ε K L D (centralLabel (s.ref l u) (s.labels l 0 u)) family

theorem families (s : Setup) :
    ∃ d : ModeConstants 1 1, ∃ ε : ℝ, ∃ K L D : ℕ → ℝ,
    0 < d.d ∧ 0 < ε ∧ (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧
    B1Uniform d ε ∧ ∀ᶠ l in 𝓝[>] 0, s.Small l ∧ ∀ u ∈ s.domain,
      Nonempty (s.Chart l u d ε K L D) := by
  obtain ⟨d,ε,r,K,L,D,ep,rp,dp,kp,lp,pp,uniform,g⟩ :=
    b1_unimodular_torus zero_lt_one zero_lt_one
  refine ⟨d,ε,K,L,D,dp,ep,kp,lp,pp,uniform,?_⟩
  filter_upwards [s.eventually_small,(s.price_zero zero_lt_one 0).eventually (gt_mem_nhds rp)]
    with l j e
  refine ⟨j,fun u h => ?_⟩
  have x : s.ref l u < r := by
    have v := unweighted h j.pos zero_le_one
    rw [Real.rpow_one] at v
    exact v.trans_lt e
  obtain ⟨R,P,F,rp',eq,A,_⟩ := g _ ⟨ref_pos h j.pos,x⟩ (s.labels l 0 u)
    (by intro i; rw [center,one_mul]; exact ⟨le_rfl,le_rfl⟩)
  exact ⟨⟨R,P,F,rp',eq,A⟩⟩

namespace Chart
variable (A : s.Chart l u d ε K L D)

def slice (E : Triple) := A.family (s.coordinate l (min 1 d.d • E) u)

theorem exact_geometry (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    B1Slice (A.slice E) (s.labels l (min 1 d.d • E) u) := by
  have v := A.estimate.geometry _ (inside h a b d.dp)
  rw [A.transition,centralLabel_formula (ref_pos h a),reconstruct h a] at v
  exact v

theorem periods (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) (side) :
    (A.slice E).exactPeriods side = s.labels l (min 1 d.d • E) u := by
  have v := A.estimate.toGluingFamily.exact_map side (inside h a b d.dp)
  rw [A.transition,centralLabel_formula (ref_pos h a),reconstruct h a] at v
  exact v

theorem dimension (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    let t := A.slice E
    Module.finrank ℝ (Submodule.span ℝ (Set.range (t.M.modeFamily t.A t.seq t.Q))) = 48 :=
  (A.exact_geometry h a b).modes.dim

end Chart

end Setup

end Ricci5.Kummer.Main
