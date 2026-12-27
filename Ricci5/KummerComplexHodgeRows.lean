import Ricci5.KummerHodgeLimitChart
import Ricci5.KummerLocalHodgeCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real coordinate rows of the complex Hodge system in the fixed chart
(s,k)=(x₀+i x₁,2(x₂+i x₃)). Both the fibre coordinate and the corresponding
covector coefficient acquire a factor two. -/
noncomputable section
namespace Ricci5.Kummer.Schauder.ComplexChart
open CanonicalForm Wirtinger ChartCompactness

private def complexPair (i j : I) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

def physical : E →L[ℝ] C2 :=
  (complexPair 0 1).prod (complexPair 2 3 + complexPair 2 3)

private def cov (j : I) : C2 →L[ℝ] ℝ :=
  let r := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let s := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let t := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let v := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  ![r,-s,t+t,-(v+v)] j

def realForm (w : C2 → C2) (j : I) (x : E) : ℝ := cov j (w (physical x))

def realOutput (v : C2) : I → ℝ := ![4*v.2.re,-4*v.2.im,4*v.1.re,-4*v.1.im]

private def block : I → Fin 2 := ![0,0,1,1]
private def oddIndex : I → Bool := ![false,true,false,true]
private def weight (i : Fin 2) : ℝ := if i=0 then 1 else 1/2

def difference (H : Fin 2 → Fin 2 → ℂ) (j i : Fin 2) : ℂ :=
  ((weight j * weight i : ℝ) : ℂ)*H j i - (if j=i then 1/2 else 0)

/-- Each entry is one real component of the difference of normalized inverse
metrics. The curl does not depend on the metric. -/
def principal (H : Fin 2 → Fin 2 → ℂ) (k j i : I) : ℝ :=
  let B := difference H (block j) (block i)
  if k=0 then
    if oddIndex i=oddIndex j then 2*B.re else if oddIndex i then -2*B.im else 2*B.im
  else if k=1 then
    if oddIndex i=oddIndex j then -2*B.im else if oddIndex i then -2*B.re else 2*B.re
  else 0

private def direction (i : I) : C2 :=
  ![axis 0,Complex.I • axis 0,axis 1+axis 1,Complex.I • axis 1+Complex.I • axis 1] i

private theorem physical_basis (i : I) : physical (Pi.single i 1)=direction i := by
  fin_cases i <;> ext <;>
    norm_num [physical,complexPair,direction,axis,Pi.single_apply,Fin.ext_iff,smul_eq_mul,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Complex.mul_re,Complex.mul_im]

private def entry (D : C2 →L[ℝ] C2) (i j : I) : ℝ := cov j (D (direction i))

theorem realForm_partial (w : C2 → C2) (x : E) (hw : DifferentiableAt ℝ w (physical x)) (j i : I) :
    LocalMetric.partialDeriv (realForm w j) i x = cov j (fderiv ℝ w (physical x) (direction i)) := by
  have hd := (cov j).hasFDerivAt.comp x (hw.hasFDerivAt.comp x physical.hasFDerivAt)
  change fderiv ℝ ((cov j) ∘ w ∘ physical) x (Pi.single i 1)=_
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,physical_basis]

set_option maxHeartbeats 1600000 in
private theorem symbol (H : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) (k : I) :
    FlatCone.rows (entry D) k + ∑ j, ∑ i, principal H k j i * entry D i j =
      realOutput (hodgeRows H D) k := by
  fin_cases k <;>
    simp (config := {decide := true}) only [FlatCone.rows,entry,cov,direction,principal,difference,weight,block,
      oddIndex,realOutput,hodgeRows,wirtingerJet,component,sign,Fin.sum_univ_four,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,if_true,if_false,map_add,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
      Complex.reCLM_apply,Complex.imCLM_apply] <;>
    norm_num [Fin.ext_iff, Complex.mul_re,Complex.mul_im] <;> ring

theorem coordinate_rows_eq (w : C2 → C2) (x : E) (hw : DifferentiableAt ℝ w (physical x))
    (H : Fin 2 → Fin 2 → ℂ) (k : I) :
    coordinateRows (realForm w) k x +
      ∑ j, ∑ i, principal H k j i * LocalMetric.partialDeriv (realForm w j) i x =
      realOutput (hodgeRows H (fderiv ℝ w (physical x))) k := by
  let D := fderiv ℝ w (physical x)
  have ej : entry D=(fun i j => cov j (D (direction i))) := rfl
  simp only [coordinateRows,realForm_partial w x hw]
  simpa only [ej] using symbol H D k

theorem realForm_smoothOn {Ω : Set C2} {w : C2 → C2}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w Ω) (j : I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (realForm w j) (physical ⁻¹' Ω) :=
  (cov j).contDiff.comp_contDiffOn (hw.comp physical.contDiff.contDiffOn (fun _ hx => hx))

theorem principal_smooth (H : Mat) (k j i : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E => principal (fun m b => (H m b).val (physical x)) k j i) := by
  let F (x : E) := difference (fun m b => (H m b).val (physical x)) (block j) (block i)
  have hf : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.mul ((smooth (H _ _)).comp physical.contDiff)).sub contDiff_const
  have hr := Complex.reCLM.contDiff.comp hf
  have hi := Complex.imCLM.contDiff.comp hf
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : E => if k=0 then
      (if oddIndex i=oddIndex j then 2*(F x).re else if oddIndex i then -2*(F x).im else 2*(F x).im)
      else if k=1 then
      (if oddIndex i=oddIndex j then -2*(F x).im else if oddIndex i then -2*(F x).re else 2*(F x).re)
      else 0)
  fin_cases k <;> cases oddIndex i <;> cases oddIndex j <;>
    simp (config := {decide := true}) only [if_true,if_false] <;>
    first | exact contDiff_const.mul hr | exact contDiff_const.mul hi | exact contDiff_const

theorem principal_zero (H : Fin 2 → Fin 2 → ℂ)
    (h : H = ![![(1:ℂ)/2,0],![0,2]]) (k j i : I) : principal H k j i=0 := by
  have e (l b : Fin 2) : difference H l b=0 := by
    rw [h]; fin_cases l <;> fin_cases b <;> norm_num [difference,weight]
  simp [principal,e]

end Ricci5.Kummer.Schauder.ComplexChart
