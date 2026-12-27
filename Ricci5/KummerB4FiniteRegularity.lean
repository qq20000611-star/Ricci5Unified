import Ricci5.KummerB4WeakLimit
import Ricci5.KummerB4RegularVector
import Ricci5.KummerB4FirstRegularity
import Ricci5.KummerB4SpatialDerivative

/-! # Finite-strip estimates at the regularity of the prescribed path -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P] {I : Type*} {d d₁ : Grid I}
variable {Ω : Set (Chart (Space X))} {r : Chart (Space X) → Raw (Space X)}
variable {B : Chart (Space X) → Coefficient X P} {u : Chart (Space X) → Low P}
    {v : Chart (Space X) → High P} {p : Chart (Space X)}
variable {e : Points I → Chart (Space X)} {k : Path P}
structure Bounds (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (k : Path P) (e : Points I → Chart (Space X)) (d d₁ : Grid I) : Prop where
  coefficient : H d 1 (B ∘ e)
  path : H d 1 (k.ordinary ∘ e)
  geometry : H d 1 (r ∘ e)
  first : H d₁ 1 (fun z => (B (e z)).val)
  velocity : H d₁ 1 (fun z => (k.ordinary (e z)).1)
  reference : H d₁ 1 (fun z => (r (e z)).back.val)
  metric : H d₁ 1 (fun z => (r (e z)).g.val)

def fixedData (B : Chart (Space X) → Coefficient X P) (r : Chart (Space X) → Raw (Space X))
    (k : Path P) := convertRaw B r k.ordinary 0

namespace Strip
variable (s : Strip Ω B r) (a : Frame (Space X) ι)
include s

theorem fixed_cont (k : Path P) : Continuous (fixedData B r k) := by
  have t : Continuous (k.ordinary (X:=X)) := by
    rw [←k.zero]
    exact k.low_cont.comp (continuous_const.prodMk continuous_id)
  exact Coefficient.all_cont s.coefficient t (q:=fun _ => 0) continuous_const s.geometry

theorem regularity (b : Bounds B r k e d d₁) :
    COne Ω e d d₁ (fun p => (fixedData B r k p).back) ∧
      COne Ω e d d₁ (fun p => (fixedData B r k p).g) ∧
      H d 1 (fun z => (fixedData B r k (e z)).W a) := by
  obtain ⟨d₀,d₂,w⟩ := physical_bounds a (raw_bound b.coefficient b.path b.geometry)
  have c := s.fixed_cont k
  refine ⟨⟨gradient s.openSet c.fst ?_,?_,d₀⟩,⟨gradient s.openSet c.snd.snd.fst ?_,?_,d₂⟩,w⟩
  · exact fun p hp => (s.smooth p hp).physical k (s.fixed p hp).reference.toDifferentiates a
  · exact shifted_values (e:=B ∘ e) (l:=k.ordinary ∘ e) (g:=fun z => (r (e z)).back)
      a b.first b.velocity b.reference
  · exact fun p hp => (s.smooth p hp).physical k (s.fixed p hp).physical.toDifferentiates a
  · exact shifted_values (e:=B ∘ e) (l:=k.ordinary ∘ e) (g:=fun z => (r (e z)).g)
      a b.first b.velocity b.metric
end Strip
end Weak

end Ricci5.Kummer.Residual
