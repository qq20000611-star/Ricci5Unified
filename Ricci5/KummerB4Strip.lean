import Ricci5.KummerB4ShiftRates
import Ricci5.KummerB4Physical
import Ricci5.KummerB4RawRate

/-! # Classical split data on the region containing a compact test -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


structure Strip (Ω : Set (Chart (Space X))) (B : Chart (Space X) → Coefficient X P)
    (r : Chart (Space X) → Raw (Space X)) : Prop where
  openSet : IsOpen Ω
  coefficient : Continuous B
  geometry : Continuous r
  smooth : ∀ p ∈ Ω, Spatial B p
  fixed : ∀ p ∈ Ω, Raw.Regular r p

def convertRaw (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (u : Chart (Space X) → Low P) (v : Chart (Space X) → High P) (x : Chart (Space X)) :=
  (B x).raw (u x) (v x) (r x)

variable {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
namespace Strip
variable (s : Strip Ω B r) (h : p ∈ Ω) (a : Frame (Space X) ι)
include s h a

theorem rates (e : Speeds u v p) : Raw.Regular (convertRaw B r u v) p := by
  have t := s.smooth p h
  have m := s.fixed p h
  have l := t.frame_rate e
  have y : ∀ᶠ x in 𝓝 p, (frame B u v x).Sym :=
    (s.openSet.eventually_mem h).mono fun x hx => (B x).shift_sym _ _ (s.smooth x hx).sym
  refine ⟨⟨l.act m.reference.toDifferentiates a,?_⟩,
    ⟨l.act m.physical.toDifferentiates a,?_⟩,?_,?_,m.speed⟩
  · exact (y.and m.reference.positive).mono fun x hx =>
      (frame B u v x).coord_metric hx.1 hx.2
  · exact (y.and m.physical.positive).mono fun x hx =>
      (frame B u v x).coord_metric hx.1 hx.2
  · have r₁ : HasDerivAt (fun l => (r (tick p l)).g.val) (r p).dt 0 :=
      derive a fun x => derive a (m.time x)
    exact t.moving e (g:=fun x => (r x).g) (T:=(r p).dt) r₁
  · intro x
    exact (up.hasFDerivAt.comp_hasDerivAt 0 (t.first_c e x)).add (m.drift x)
end Strip
end Weak

end Ricci5.Kummer.Residual
