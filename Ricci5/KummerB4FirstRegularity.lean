import Ricci5.KummerB4Components
import Ricci5.KummerB4OrdinaryRates

/-! # Lipschitz space and higher time increments of the two metrics -/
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
    {g : Points I → Jet (Space X)}

theorem shifted_values (a : Frame (Space X) ι)
    (c : H d₁ 1 (fun z => (e z).val)) (b : H d₁ 1 (fun z => (l z).1))
    (h : H d₁ 1 (fun z => (g z).val)) :
    H d₁ 1 (fun z => (((e z).shift (l z) 0).coord (g z)).val) := by
  have t : H d₁ 1 (fun z => (e z).s (l z)) := by simpa only [one_mul] using! c.eval b
  have u (x : Space X) : H d₁ 1 (fun z => shear ((e z).s (l z)) x) :=
    t.smooth (P:=fun b => shear b x) (by simp only [shear_apply]; fun_prop)
  apply H.tensor a
  intro x y
  simpa only [one_mul] using! (h.eval (u x)).eval (u y)
end Weak

end Ricci5.Kummer.Residual
