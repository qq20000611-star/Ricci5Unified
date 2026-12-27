import Ricci5.KummerB4ContinuousTensor
import Ricci5.KummerB4SplitTensor
import Ricci5.KummerB4WeakLimit
import Ricci5.KummerB4FiniteRegularity

/-! # Continuous combined residual in the fixed and shifted frames -/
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
variable [FiniteDimensional ℝ P]
  {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
  {B : Chart (Space X) → Coefficient X P}
  {a : Frame (Space X) ι} {k : Path P}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure (Chart (Space X))} [μ.IsAddHaarMeasure]

def data (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (a : Frame (Space X) ι) (k : Path P) (p : Chart (Space X)) :=
  (B p).values (k.ordinary p) (r p) a

def tensor (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (a : Frame (Space X) ι) (k : Path P) (p : Chart (Space X)) :=
  (B p).coordinateForm (k.ordinary p) (r p) a

def result (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (a : Frame (Space X) ι) (k : Path P) (p : Chart (Space X)) :=
  (B p).splitForm (k.ordinary p) (r p) a

theorem Strip.computes (s : Strip Ω B r) :
    Computes a μ Ω (data B r a k) (tensor B r a k) := s.representative a k

theorem Strip.formula (s : Strip Ω B r) {F : Chart (Space X) → Form (Space X)}
    (h : Computes a μ Ω (data B r a k) F) {p} (hp : p ∈ Ω) (x y : Space X) :
    let j := ((B p).shift (k.ordinary p) 0).J
    F p (j x) (j y) = result B r a k p x y := by
  rw [Computes.unique s.openSet h s.computes hp]
  exact (B p).read_split _ _ _ _ _

omit [FiniteDimensional ℝ P] [MeasurableSpace X] [BorelSpace X] in
theorem Strip.classical (s : Strip Ω B r) {p} (hp : p ∈ Ω) (w : High P) :
    ((B p).raw (k.ordinary p) w (r p)).tensor a = tensor B r a k p :=
  (B p).raw_eq _ _ _ (s.smooth _ hp).sym
    (s.fixed _ hp).reference.positive.self_of_nhds
    (s.fixed _ hp).physical.positive.self_of_nhds

end Weak

end Ricci5.Kummer.Residual
