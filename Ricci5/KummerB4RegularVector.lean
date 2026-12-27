import Ricci5.KummerB4SmoothRaw
import Ricci5.KummerB4Triples

/-! # Finite-strip bounds for first metric derivatives and the full vector -/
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

variable {e : Points I → Coefficient X P} {l : Points I → Low P}
    {m : Points I → Raw (Space X)}

theorem raw_bound (a : H d 1 e) (b : H d 1 l) (c : H d 1 m) :
    H d 1 (fun z => (e z).raw (l z) 0 (m z)) :=
  H.comp₃ (fun s u r => Coefficient.raw s u 0 r)
    (fun h₁ h₂ h₃ => smooth_Coefficient_raw h₁ h₂ contDiff_const h₃) a b c

omit [FiniteDimensional ℝ P] in
theorem physical_bounds (a : Frame (Space X) ι) (c : H d 1 m) :
    H d 1 (fun z => (m z).back.d) ∧ H d 1 (fun z => (m z).g.d) ∧
      H d 1 (fun z => (m z).W a) :=
  ⟨c.fst.snd.fst,c.snd.snd.fst.snd.fst,c.smooth (Raw.W_smooth a)⟩
end Weak

end Ricci5.Kummer.Residual
