import Ricci5.KummerB4Probes

/-! # A distributional identity from joint continuity of the combined coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] {Ω : Set Y}

def Identity (μ : Measure Y) (Ω : Set Y) (d : ι → Y) (R : Y → ℝ)
    (flux : ι → Y → ℝ) :=
  ∀ T : Test Ω, T.read μ R = ∑ i, T.byParts μ (d i) (flux i)

def Strong (Ω : Set Y) (d : ι → Y) (R : Y → ℝ) (flux : ι → Y → ℝ) :=
  ∃ F : ι → Y → ℝ, (∀ i, Continuous (F i)) ∧
    (∀ i x, x ∈ Ω → HasLineDerivAt ℝ (flux i) (F i x) x (d i)) ∧
    ∀ x ∈ Ω, R x = ∑ i, F i x

theorem strong {d : ι → Y} {R : Y → ℝ} {flux : ι → Y → ℝ}
    (h : Strong Ω d R flux) (c : ∀ i, Continuous (flux i)) :
    Identity μ Ω d R flux := by
  obtain ⟨F,l,v,g⟩ := h
  intro T
  rw [T.eq (f:=R) (h:=fun x => ∑ i, F i x) (fun _ h => g _ h),T.sum l]
  exact Finset.sum_congr rfl fun i _ => T.transfer _ (c i) (l i) (v i)

theorem extension {d : ι → Y} {R : ℝ → Y → ℝ} {flux : ℝ → ι → Y → ℝ}
    (h : ∀ s : ℝ, s ≠ 0 → Strong Ω d (R s) (flux s))
    (e : Continuous (Function.uncurry R))
    (c : ∀ i, Continuous (Function.uncurry (fun s => flux s i))) :
    Identity μ Ω d (R 0) (flux 0) := by
  intro T
  have cont : Continuous (fun s => ∑ i, T.byParts μ (d i) (flux s i)) :=
    continuous_finsetSum _ fun i _ => T.parts_cont (d i) (c i)
  apply congrFun (Continuous.ext_on (dense_compl_singleton 0) (T.read_cont e) cont ?_) 0
  intro s hs
  exact strong (h s hs) (fun i => (c i).comp (continuous_const.prodMk continuous_id)) T
end Weak

end Ricci5.Kummer.Residual
