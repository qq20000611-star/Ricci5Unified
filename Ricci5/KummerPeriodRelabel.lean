import Ricci5.KummerPeriodRoot
import Ricci5.KummerTips
import Ricci5.KummerPeriodFraming

/-! Exact change of all sixteen period labels. For physical periods a²q,
the signed parameter is -a⁴. Reversing the sign gives the inverse map. -/
noncomputable section
open Matrix Filter Set Topology
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "ω" => (⊤ : WithTop ℕ∞)
abbrev Labels := Tip → PeriodFrame.Period

def scatter (q : Labels) : Mat := (1/2:ℝ) • ∑ b, vecMulVec (q b) (q b)
def act (A : Mat) (q : Labels) : Labels := fun b => A *ᵥ q b

theorem scatter_entry (q : Labels) (i j : Fin 3) :
    scatter q i j = (∑ b, q b i * q b j)/2 := by
  simp only [scatter,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply]
  ring

theorem scatter_symm (q : Labels) : (scatter q)ᵀ = scatter q := by
  ext i j
  simp only [transpose_apply,scatter_entry,mul_comm]

theorem scatter_act (A : Mat) (q : Labels) :
    scatter (act A q) = A * scatter q * Aᵀ := by
  simp only [scatter,act,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem act_act (A B : Mat) (q : Labels) : act A (act B q) = act (A * B) q := by
  funext b
  exact mulVec_mulVec _ _ _

@[simp] theorem act_one (q : Labels) : act 1 q = q := by
  funext b
  exact one_mulVec _

def changeLabels (t : ℝ) (q : Labels) : Labels := act (frame (t • scatter q)) q

theorem signed_inverse {t : ℝ} {q : Labels}
    (h : let X := t • scatter q
         frame (-(frame X * X * (frame X)ᵀ)) * frame X = 1) :
    changeLabels (-t) (changeLabels t q) = q := by
  unfold changeLabels
  rw [act_act,scatter_act,neg_smul,←smul_mul_assoc,←mul_smul_comm,h,act_one]

theorem physical_gram (a : ℝ) (q : Labels) :
    1 + (-(a^4)) • scatter q =
      (fun i j => (1 : Mat) i j - (∑ b, (a^2 • q) b i * (a^2 • q) b j)/2 : Mat) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,scatter_entry,Pi.smul_apply]
  rw [neg_mul,←sub_eq_add_neg,←mul_div_assoc,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun b _ => by ring

private def pack : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem scatter_smooth : ContDiff ℝ ω scatter := by
  let f := fun q : Labels => fun i j : Fin 3 => (∑ b, q b i * q b j)/2
  have h : ContDiff ℝ ω f := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    unfold f
    fun_prop
  have e : scatter = pack ∘ f := by funext q i j; exact scatter_entry q i j
  rw [e]
  exact pack.contDiff.comp h

private def entry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem act_smooth : ContDiff ℝ ω (fun x : Mat × Labels => act x.1 x.2) := by
  apply contDiff_pi.mpr
  intro b
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ω (fun x : Mat × Labels => ∑ j, entry i j x.1 * x.2 b j)
  fun_prop

def argument (x : ℝ × Labels) := x.1 • scatter x.2
def remainder (x : ℝ × Labels) := act (scatter x.2 * factor (argument x)) x.2

theorem argument_smooth : ContDiff ℝ ω argument :=
  contDiff_fst.smul (scatter_smooth.comp contDiff_snd)

theorem remainder_smooth {x : ℝ × Labels} (h : ContDiffAt ℝ ω factor (argument x)) :
    ContDiffAt ℝ ω remainder x :=
  act_smooth.contDiffAt.comp x (((scatter_smooth.contDiffAt.comp x contDiffAt_snd).mul
    (h.comp x argument_smooth.contDiffAt)).prodMk contDiffAt_snd)

theorem change_difference {t : ℝ} {q : Labels}
    (h : frame (t • scatter q) - 1 = (t • scatter q) * factor (t • scatter q)) :
    changeLabels t q - q = t • remainder (t,q) := by
  funext b
  change frame (t • scatter q) *ᵥ q b - q b =
    t • ((scatter q * factor (t • scatter q)) *ᵥ q b)
  rw [← Matrix.smul_mulVec,← smul_mul_assoc,←h,sub_mulVec,one_mulVec]

end Ricci5.Kummer.PeriodChart
