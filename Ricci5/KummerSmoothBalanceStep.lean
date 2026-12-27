import Ricci5.KummerSmoothAugmentedSolve
import Ricci5.KummerCorrectedPlane

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A genuine, single-valued correction step on smooth triples. Its fixed
points solve the balanced Gram equation in Coulomb gauge. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

abbrev SmoothPotentialTriple := {a : Potentials // ∀ i, SmoothCovector (a i)}

def SolvesBalanceStep (M : IndependentMarking) (g : GaugeMetric) (A : Mat)
    (a b : SmoothPotentialTriple) : Prop :=
  ∀ i, M.weightedCodifferential g (b.val i) = 0 ∧
    M.pairedDerivative (b.val i) = M.balancedData A a.val i

theorem smooth_balance_step (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {A : Mat}
    (hn : A * intersection p * Aᵀ = 1) (a : SmoothPotentialTriple) :
    ∃! b, M.SolvesBalanceStep g A a b := by
  have row (i : Fin 3) : ∃! b : RealCovector,
      SmoothCovector b ∧ M.weightedCodifferential g b = 0 ∧
      M.pairedDerivative b = M.balancedData A a.val i := by
    obtain ⟨hs,hz,_⟩ := M.balanced_projection h hn a.property i
    exact (M.smooth_coulomb_iff h hp g gap (contMDiff_pi_space.mp hs)).mpr hz
  choose b hb using fun i => (row i).exists
  refine ⟨⟨b,fun i => (hb i).1⟩,fun i => (hb i).2,?_⟩
  intro c hc
  apply Subtype.ext
  funext i
  exact (row i).unique ⟨c.property i,hc i⟩ (hb i)

theorem smooth_balance_map (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {A : Mat}
    (hn : A * intersection p * Aᵀ = 1) :
    ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
      (∀ a b, T a = b ↔ M.SolvesBalanceStep g A a b) ∧
      (∀ a, T a = a ↔
        (∀ i, M.weightedCodifferential g (a.val i) = 0) ∧
        ∀ y, M.correctedGram A a.val y = 1 ∧ (M.linearRows A a.val y)ᵀ = M.linearRows A a.val y) ∧
      (∀ a, T a = a → ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active M.atlas.S →
        ∀ v : Period, v ≠ 0 →
          0 < formPf (tripleMap (fun i => M.correctedTest A a.val i F.index F.parameter.val) v)) ∧
      ∀ a (n : ℕ), M.SolvesBalanceStep g A (T^[n] a) (T^[n+1] a) := by
  have one := M.smooth_balance_step h hp g gap hn
  choose T eq using fun a => (one a).exists
  have spec (a b) : T a = b ↔ M.SolvesBalanceStep g A a b := by
    constructor
    · rintro rfl
      exact eq a
    · exact fun e => (one a).unique (eq a) e
  refine ⟨T,spec,?_,?_,?_⟩
  · intro a
    rw [spec,←M.balanced_iff hn]
    exact ⟨fun e => ⟨fun i => (e i).1,fun i => (e i).2⟩,fun e i => ⟨e.1 i,e.2 i⟩⟩
  · intro a ea y F hf v hv
    have eg := (M.balanced_iff hn a.val).mp (fun i => ((spec a a).mp ea i).2) y
    exact M.corrected_positive a.property eg.1 F hf v hv
  · intro a n
    rw [Function.iterate_succ_apply']
    exact eq _

end Ricci5.Kummer.Forms.IndependentMarking
