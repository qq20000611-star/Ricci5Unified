import Ricci5.KummerB4Zones

/-! # Inverse pullback on the marked shell with exact control of support -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {J K : Type*} {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : J → Zone}


def Supported (S : J → Prop) (f : J → F) := ∀ i, ¬ S i → f i = 0

/-- The point map only needs to be injective between the active part
    of the lift and the shell. The core can have a collapsed fibre. -/
structure Transfer (z : J → Zone) (K E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  Φ : J → K
  map : J → Lin E F
  back : J → Lin F E
  separate : ∀ i j, (z j).Shell → Φ i = Φ j → i = j ∨ map i = 0
  invert : ∀ i, (z i).Shell → ∀ y, map i (back i y) = y

namespace Transfer
variable (T : Transfer z K E F)
def lift (v : K → E) (i : J) := T.map i (v (T.Φ i))

def image (y : K) := ∃ j : J, (z j).Shell ∧ T.Φ j = y

def push (f : J → F) (y : K) : E := by
  classical
  exact if e : T.image y then T.back e.choose (f e.choose) else 0

theorem support (f : J → F) : Supported T.image (T.push f) := by
  intro y e
  simp [push,e]

theorem cancellation {f : J → F} (h : Supported (fun i => (z i).Shell) f) :
    T.lift (T.push f) = f := by
  classical
  funext i
  by_cases e : T.image (T.Φ i)
  · have u := e.choose_spec
    unfold lift push
    rw [dite_eq_left e]
    rcases T.separate i _ u.1 u.2.symm with a|a
    · exact (congrArg (fun j => T.map j (T.back e.choose (f e.choose))) a).trans
        ((T.invert _ u.1 _).trans (congrArg f a.symm))
    by_cases v : (z i).Shell
    · rw [a,zero_apply]
      simpa [a] using T.invert i v (f i)
    rw [a,zero_apply,h i v]
  · have u : ¬(z i).Shell := fun b => e ⟨i,b,rfl⟩
    rw [lift,T.support _ _ e,map_zero,h i u]
end Transfer

end Ricci5.Kummer.Residual
