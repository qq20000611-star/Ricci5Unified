import Ricci5.KummerB4Strip
import Ricci5.KummerB4RawStrong
import Ricci5.KummerB4AssemblyContinuous

/-! # Nonzero secants give classical coordinate representatives -/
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
theorem strong_at (q₀ : Continuous u) (q₁ : Continuous v)
    (e : ∀ x, Speeds u v x) :
    StrongAt a Ω (fun x => (B x).values (u x) (r x) a)
      (fun x => (B x).coord (u x) (r x) a) := by
  have e₀ : (fun x => (B x).values (u x) (r x) a) =
      (fun x => (convertRaw B r u v x).first a) :=
    funext fun x => ((B x).independent (u x) (v x) (r x) a).symm
  rw [e₀]
  apply Raw.strong (r:=convertRaw B r u v) (Coefficient.all_cont s.coefficient q₀ q₁ s.geometry)
  · exact fun x h => s.rates h a (e x)
  intro x h y z
  exact (B x).matches_classical (u x) (v x) (r x) a (s.smooth x h).sym
    (s.fixed x h).reference.positive.self_of_nhds
    (s.fixed x h).physical.positive.self_of_nhds y z

variable [FiniteDimensional ℝ P]
theorem secant (h : ℝ) (e : h ≠ 0) :
    StrongAt a Ω (fun x => (B x).values (k.low h x) (r x) a)
      (fun x => (B x).coord (k.low h x) (r x) a) :=
  s.strong_at a (k.low_cont.comp (continuous_const.prodMk continuous_id))
    (k.high_cont h) (fun x => k.speeds e x)
end Strip
end Weak

end Ricci5.Kummer.Residual
