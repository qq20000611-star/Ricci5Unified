import Ricci5.KummerB4TransferMap

/-! # Canonical errors and the multiplier on the entire resolved product -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {J K : Type*} {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : J → Zone}


namespace Transfer
variable (T : Transfer z K E F) (R : J → F) (S : K → E) (P : J → F)
def remainder (i : J) := R i - T.lift S i - (z i).χ • P i
def interiorError (i : J) := (z i).ι • T.remainder R S P i
def shellError (i : J) := (1-(z i).ι) • T.remainder R S P i
def exteriorError := T.push (T.shellError R S P)

theorem inner_support : Supported (fun i => (z i).Inner) (T.interiorError R S P) := by
  intro i e
  rw [interiorError,not_ne_iff.mp (mt (z i).support e),zero_smul]

theorem shell_support (h : ∀ i, (z i).Far → R i = T.lift S i) :
    Supported (fun i => (z i).Shell) (T.shellError R S P) := by
  intro i e
  by_cases s : 1 - (z i).ι = 0
  · rw [shellError,s,zero_smul]
  have g : (z i).Far := le_of_not_ge fun l => e ⟨(z i).complement s,l⟩
  rw [shellError,remainder,h i g,(z i).vanish g,zero_smul,sub_self,sub_zero,smul_zero]

theorem exact_split (h : ∀ i, (z i).Far → R i = T.lift S i) (i : J) :
    R i = T.lift S i + (z i).χ • P i + (z i).χ • T.interiorError R S P i +
      T.lift (T.exteriorError R S P) i := by
  rw [exteriorError,T.cancellation (T.shell_support R S P h),shellError,interiorError,
    smul_smul,add_assoc,←add_smul,(z i).partition,one_smul,remainder]
  abel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem multiplier {M : J → F} (e : Supported (fun i => (z i).Core) M) (i : J) :
    (z i).χ • (P i + M i) = (z i).χ • P i + M i := by
  by_cases h : (z i).Core
  · rw [(z i).full_core h,one_smul,one_smul]
  rw [e i h,add_zero,add_zero]
end Transfer

end Ricci5.Kummer.Residual
