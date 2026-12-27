import Ricci5.KummerDualConnection
import Ricci5.KummerBochnerIdentity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The contracted commutator of the covariant derivatives is zero.
The proof uses metric compatibility, symmetry, and constant volume. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm


local instance : IsRightCancelAdd Scalar where
  add_right_cancel _ _ _ h := ext fun p => by
    have e := congrArg (atPoint p) h
    simp only [atPoint_apply,add_apply] at e
    exact add_right_cancel e

variable {h : Mat}

theorem contracted_dual (m : KahlerVolume h) (i k : Fin 2) :
    ∑ a, ∑ b, h a b*B b (dualCoeff h a i k)=0 := by
  have e (b : Fin 2) : ∑ a, h a b*dualCoeff h a i k=Z i (h k b) := by
    simp_rw [fun a => dual_symmetric m a i k]
    exact dual_metric m i k b
  have d (b) := congrArg (B b) (e b)
  have g := congrArg (Z i) (bar_div m k)
  have t a := bar_div m a
  have swap (b) : Z i (B b (h k b))=B b (Z i (h k b)) := W_comm ..
  simp only [B,Z,Fin.sum_univ_two,W_add,W_mul,W_zero] at d g t swap ⊢
  rw [swap 0,swap 1] at g
  linear_combination d 0+d 1+g-dualCoeff h 0 i k*t 0-dualCoeff h 1 i k*t 1

theorem covariant_swap (m : KahlerVolume h) (v : Vec) (i : Fin 2) :
    ∑ a, ∑ b, h a b * B b (covZ h a v i)=
    ∑ a, ∑ b, h a b * covZ h a (barJet v b) i := by
  have q (k) := contracted_dual m i k
  have swap (b a) : B b (Z a (v i))=Z a (B b (v i)) := W_comm ..
  simp only [covZ,barJet,Fin.sum_univ_two,B,Z,W_add,W_mul] at swap q ⊢
  simp only [swap]
  linear_combination (v 0)*q 0+(v 1)*q 1

/-- Both orders of the mixed covariant derivatives occur, with the
normalization determined by the scalar identity lap_trace. -/
def roughCovector (h : Mat) (v : Vec) : Vec := fun i =>
  C 4*((∑ a, ∑ b, h a b*B b (covZ h a v i))+
    ∑ a, ∑ b, h a b*covZ h a (barJet v b) i)

theorem rough_half (m : KahlerVolume h) (v : Vec) (i : Fin 2) :
    roughCovector h v i=C 8*∑ a, ∑ b, h a b*covZ h a (barJet v b) i := by
  rw [roughCovector,covariant_swap m]
  apply ext
  intro p
  simp only [atPoint_apply,mul_apply,add_apply,C_apply]
  ring

end Ricci5.Kummer.Wirtinger
