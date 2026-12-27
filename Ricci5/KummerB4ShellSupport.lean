import Ricci5.KummerB4Errors

/-! # Support in the open shell, including the two endpoint cancellations -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {J K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : J → Zone}

def Zone.Active (p : Zone) := p.ι ≠ 1 ∧ ¬ p.Far

theorem Zone.strict {p : Zone} (h : p.Active) :
    p.A^(46/100:ℝ) < p.r ∧ p.r < p.A^(43/100:ℝ) :=
  ⟨lt_of_not_ge (mt p.inside h.1),lt_of_not_ge h.2⟩

theorem Zone.active_shell {p : Zone} (h : p.Active) : p.Shell :=
  ⟨(strict h).1.le,(strict h).2.le⟩

namespace Transfer
variable (T : Transfer z K E F)
def active (y : K) := ∃ j : J, (z j).Active ∧ T.Φ j = y
theorem active_image {y} (h : T.active y) : T.image y := by
  obtain ⟨j,p,rfl⟩ := h
  exact ⟨j,Zone.active_shell p,rfl⟩

theorem shell_active (R : J → F) (S : K → E) (P : J → F)
    (far : ∀ j, (z j).Far → R j = T.lift S j) :
    Supported (fun j => (z j).Active) (T.shellError R S P) := by
  intro j h
  by_cases f : (z j).Far
  · rw [shellError,remainder,far j f,(z j).vanish f,
      zero_smul,sub_self,sub_zero,smul_zero]
  have t : (z j).ι = 1 := not_ne_iff.mp fun e => h ⟨e,f⟩
  rw [shellError,t,sub_self,zero_smul]

theorem exterior_active (R : J → F) (S : K → E) (P : J → F)
    (far : ∀ j, (z j).Far → R j = T.lift S j) :
    Supported T.active (T.exteriorError R S P) := by
  classical
  intro y h
  by_cases b : T.image y
  · have e : ¬(z b.choose).Active := fun p => h ⟨_,p,b.choose_spec.2⟩
    rw [exteriorError,push,dite_eq_left b,T.shell_active R S P far _ e,map_zero]
  exact T.support _ _ b

end Transfer

end Ricci5.Kummer.Residual
