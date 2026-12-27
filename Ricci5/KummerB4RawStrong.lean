import Ricci5.KummerB4RawSmooth
import Ricci5.KummerB4RawRate

/-! # A continuous coordinate family away from the singular parameter -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


namespace Raw
variable {r : Chart V → Raw V} {Ω : Set (Chart V)} {a : Frame V ι}
    {R : Chart V → V → V → ℝ}

theorem strong (e : Continuous r) (t : ∀ p ∈ Ω, Regular r p)
    (u : ∀ p ∈ Ω, ∀ x y, R p x y = (r p).expression a x y) :
    StrongAt a Ω (fun p => (r p).first a) R :=
  ⟨_,continuous_rate a e,fun p hp => (t p hp).direction a,fun p hp x y =>
    (u p hp x y).trans ((r p).algebra a x y)⟩
end Raw
end Weak

end Ricci5.Kummer.Residual
