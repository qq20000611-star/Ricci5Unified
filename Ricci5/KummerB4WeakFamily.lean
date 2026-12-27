import Ricci5.KummerB4MaterialPoint

/-! # The unique tensor obtained by evaluating the distribution in material charts -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
open MeasureTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure (Chart (Space X))} [μ.IsAddHaarMeasure]
  {J : Type*} {a : Frame X ι} {d : J → Site X P} {R : J → Form (Space X)}

def evaluate (a : Frame X ι) (d : J → Site X P) (j : J) := (d j).residual a

def Represents (a : Frame X ι) (μ : Measure (Chart (Space X))) (d : J → Site X P)
    (R : J → Form (Space X)) :=
  ∀ j, ∃ F, Computes a.axial μ (d j).Ω (data (d j).B (d j).r a.axial (d j).k) F ∧
    ∀ x y, R j x y = F (d j).atPoint ((d j).J x) ((d j).J y)

theorem represents : Represents a μ d (evaluate a d) := by
  intro j
  exact ⟨_,(d j).chart.computes,fun x y =>
    ((d j).B (d j).atPoint).read_split _ _ _ x y |>.symm⟩

theorem Represents.eq (h : Represents a μ d R) : R = evaluate a d := by
  funext j
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨F,v,e⟩ := h j
  rw [e]
  exact (d j).chart.formula v (d j).inside x y

theorem unique_evaluation (a : Frame X ι) (μ : Measure (Chart (Space X)))
    [μ.IsAddHaarMeasure] (d : J → Site X P) : ∃! R, Represents a μ d R :=
  ⟨_,represents,fun _ h => h.eq⟩

theorem Represents.normalized {I : Type*} {o : Box I X} {u : Points I} {s : ℝ}
    {j : J} {v : Physical X} (h : Represents a μ d R)
    (t : (d j).Reads v) (b : v.Scaled s o u) (x y : Space X) :
    o.val a x y u = s^2 * R j x y := by
  rw [h.eq]
  exact (d j).normalized a t b x y

end Weak

end Ricci5.Kummer.Residual
