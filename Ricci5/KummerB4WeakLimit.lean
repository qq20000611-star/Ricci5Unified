import Ricci5.KummerB4Approximation

/-! # The continuous distributional representative at exactly two parabolic derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


variable {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}

namespace Strip
variable (s : Strip Ω B r) (a : Frame (Space X) ι) (k : Path P)
include s
open MeasureTheory
variable [FiniteDimensional ℝ P] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure (Chart (Space X))} [μ.IsAddHaarMeasure]

theorem representative :
    Representative a μ Ω (fun x => (B x).values (k.ordinary x) (r x) a)
      (fun x => (B x).coord (k.ordinary x) (r x) a) := by
  have e := limit (μ:=μ)
    (z:=fun h x => (B x).values (k.low h x) (r x) a)
    (S:=fun h x => (B x).coord (k.low h x) (r x) a)
    (Coefficient.values_cont a (s.coefficient.comp continuous_snd)
      k.low_cont (s.geometry.comp continuous_snd))
    (Coefficient.coord_cont a (s.coefficient.comp continuous_snd)
      k.low_cont (s.geometry.comp continuous_snd))
    (s.secant a k)
  rw [Path.zero] at e
  exact e
end Strip
end Weak

end Ricci5.Kummer.Residual
