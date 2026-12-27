import Ricci5.KummerB4VerticalShift
import Ricci5.KummerB4Unspliced

/-! # Derive the split TT constraints directly along the original C² path -/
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
theorem variation (A : Frame X ι) (hp : p ∈ Ω) (v : Space X) :
    Variation (fun t => frame B k.ordinary 0 (step p v t)) (fun t => (r (step p v t)).back) v := by
  constructor <;> simp only [step_zero]
  · exact (s.fixed p hp).reference.first v
  · exact (s.fixed p hp).reference.second v
  · exact (s.smooth p hp).path_deriv k v
  · exact derive A (fun x => s.column k hp v x)

theorem exact_slice (A : Frame X ι) (hp : p ∈ Ω) {b : Chart (Space X) → Sharp X}
    (l : 0 < (r p).k) (o : (r p).back.Orthogonal (r p).k)
    (m : ∀ᶠ z in 𝓝 p, (r z).back.leaf.Metric (b z))
    (u : ∀ x y, ricci A (r p).back.leaf (b p) x y = 0)
    (tr : ∀ᶠ z in 𝓝 p,
      A.trace (b z) ((frame B k.ordinary 0 z).firstForm (r z).back) = 0)
    (dv : ∀ y, (frame B k.ordinary 0 p).divergence (r p).back (b p) A y = 0) :
    (frame B k.ordinary 0 p).Exact A (r p).k (b p) (r p).back := by
  refine ⟨l,o,(B p).shift_sym _ _ (s.smooth p hp).sym,m.self_of_nhds,u,
    tr.self_of_nhds,?_,?_⟩
  · intro x
    rw [Shift.trace_split _ _ _ m.self_of_nhds]
    let y := (frame B k.ordinary 0 p).J x
    have j : Tendsto (step p y) (𝓝 0) (𝓝 p) := ray_tendsto _ _
    have e := (s.variation k A hp y).trace (r:=fun t => b (step p y t)) A
      ((j.eventually m).mono fun _ h => ⟨h.left,h.right⟩) (j.eventually tr)
    simpa only [step_zero] using! e
  · intro y
    simpa only [Jet.covS,bundle3_apply,Shift.split_DS,Shift.split_leaf,Shift.split_S,
      Shift.divergence] using dv y
end Strip
end Weak

end Ricci5.Kummer.Residual
