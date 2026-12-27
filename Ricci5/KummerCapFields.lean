import Ricci5.KummerReadPatch
import Ricci5.KummerCapDerivativeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real cap field at every physical exponent is recovered from
one fixed centred test. This includes the doubled second coordinate. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open HodgeAffine
theorem centered_smooth_all (p : C2) : ContDiff ℝ (⊤ : ℕ∞) (centeredCoordinates p) := by
  have r₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have r₂ : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have i₁ : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have i₂ : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [centeredCoordinates,unphysical,CenteredCap.back,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> fun_prop

theorem recover_smooth_all (p : C2) : ContDiff ℝ (⊤ : ℕ∞) (recoverCovector p) := by
  have ev (j : I) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x j) := contDiff_apply ℝ ℝ j
  have H : ContDiff ℝ (⊤ : ℕ∞) unpack :=
    (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 0).prodMk (ev 1).neg)).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp (((ev 2).div_const 2).prodMk ((ev 3).neg.div_const 2)))
  unfold recoverCovector
  exact (((contDiff_fst.comp H).sub (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp H)))).div_const _).prodMk
    (contDiff_const.mul (contDiff_snd.comp H))

theorem recover_frame (z v : C2) : recoverCovector z (frameValues z v)=v := by
  have eqn : unpack (frameValues z v)=(CenteredCap.adapted z).dual v := by
    apply Prod.ext <;> apply Complex.ext <;> simp [frameValues,unpack]
  rw [recoverCovector,eqn,Frame.dual_apply]
  have hn : (CenteredCap.gain z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (CenteredCap.gain_pos z).ne'
  apply Prod.ext <;> simp [CenteredCap.adapted,hn]

theorem cap_fields (ha : 0≤α) (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1)
    (h : Shrinking D) (b : Tip) (i : Bool) (p : R) :
    FieldsAt p α (fun n => realCap (D n).scale (-ν) (u n) b i)
      (fun n => realCap (D n).scale (-(ν+2)) (f n) b i) := by
  let z := coord.symm p
  have sm : ContDiff ℝ (⊤ : ℕ∞) coeff := contDiff_pi.mpr fun j => cone_component_smooth j
  refine read_patch (p:=p) ha prob (capTestRadius_pos z) (capTestRadius_le_one z)
    (admissible_core_tail (P:=fun n => (D n).scale) h.cap h.ratio b i z)
    (fun _ => rfl) ((centered_smooth_all z).comp coord.symm.contDiff)
    (centered_coordinates_zero z) (F:=fun _ => coeff ∘ recoverCovector z)
    (fun _ => sm.comp (recover_smooth_all z))
    (fun n δ w => realCap (D n).scale (-δ) w b i) ?_
  intro n _ x _ δ w
  let a := capNormal (D n).scale.a (-δ) w b i
  change coeff (a (coord.symm x)) = coeff (recoverCovector z
    (capVector z a (centeredCoordinates z (coord.symm x))))
  rw [cap_vector_value,locate_coordinates,recover_frame]

end Physical
end Ricci5.Kummer.Concentration
