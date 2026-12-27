import Ricci5.EguchiHansonLinkCoframe
import Ricci5.EguchiHansonPeriodCylinder

/-! Exact pullback of the period two-form along r=a/(1-s²)². -/
noncomputable section
open Set Matrix
namespace Ricci5.EguchiHanson.Link
open PeriodForm

private theorem weight_products {a : ℝ} {x : Space4} (ha : 0<a) (m : x∈chart a) :
    Real.sqrt (weights a x 0)*Real.sqrt (weights a x 3)=x 0/2 ∧
    Real.sqrt (weights a x 1)*Real.sqrt (weights a x 2)=(x 0)^2*Real.sin (x 1)/4 := by
  have hr := ha.trans m.1
  have hf := profile_pos ha m.1
  have hs := Real.sin_pos_of_mem_Ioo m.2
  have hw (i : Fin 4) : 0≤weights a x i := by fin_cases i <;> simp [weights,angular] <;> positivity
  rw [←Real.sqrt_mul (hw 0),←Real.sqrt_mul (hw 1)]
  have e : weights a x 0*weights a x 3=(x 0/2)^2 := by
    simp [weights,angular]
    field_simp [hf.ne']
    ring
  have d : weights a x 1*weights a x 2=((x 0)^2*Real.sin (x 1)/4)^2 := by
    simp [weights,angular]
    ring
  rw [e,d,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  exact ⟨rfl,rfl⟩

private theorem model_rows (a v Z : ℝ) (x : Space4) :
    let ω := summand a x 0 0 Z
    let R := v*(Real.sqrt (weights a x 0)*Real.sqrt (weights a x 3))*Z
    let T := Real.sqrt (weights a x 1)*Real.sqrt (weights a x 2)*Z
    rpull v ω=![0,R*Real.cos (x 1),R] ∧ apull ω=![0,0,T] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp (config:={decide:=true}) [rpull,apull,summand,wedge,orthCoframe,coframe,
      transvection,Matrix.single] <;> ring

theorem ref_identification {a : ℝ} (ha : 0<a) (x : ℝ × Angle) (m : x∈inside) :
    let ω := exteriorDerivative a (point a x.1 x.2)
    (fun i => refU a x.1 i x.2)=rpull (speed a x.1) ω ∧
      (fun i => refB a x.1 i x.2)=apull ω := by
  have ch := point_chart ha m
  have hs : x.1∈Ioo (0:ℝ) 1 := m.1
  have hp : 0<1-x.1^2 := by nlinarith [hs.1,hs.2]
  let r := radial a x.1
  have rr : speed a x.1*(r/2)*(a/r)^4=V a x.1 := by
    unfold r radial speed V
    field_simp
    <;> ring
  have tt : r^2*Real.sin x.2.1/4*(a/r)^4=P a x.1*Real.sin x.2.1 := by
    unfold r radial P
    field_simp
    <;> ring
  have rows := model_rows a (speed a x.1) ((a/r)^4) (point a x.1 x.2)
  dsimp only at rows ⊢
  rw [(weight_products ha ch).1,(weight_products ha ch).2] at rows
  change rpull _ _=![0,(speed a x.1*(r/2)*(a/r)^4)*Real.cos x.2.1,
    speed a x.1*(r/2)*(a/r)^4] ∧ apull _=![0,0,r^2*Real.sin x.2.1/4*(a/r)^4] at rows
  rw [rr,tt] at rows
  rw [model_summand ha ch]
  constructor
  · exact (show (fun i => refU a x.1 i x.2)=![0,V a x.1*Real.cos x.2.1,V a x.1] from
      by ext i; fin_cases i <;> rfl).trans rows.1.symm
  · exact (show (fun i => refB a x.1 i x.2)=![0,0,P a x.1*Real.sin x.2.1] from
      by ext i; fin_cases i <;> rfl).trans rows.2.symm

theorem ref_frame {a : ℝ} (ha : 0<a) : FrameForm a (refU a) (refB a) := by
  intro x hx
  have h := ref_identification ha x hx
  dsimp only at h
  rw [model_summand ha (point_chart ha hx)] at h
  exact ⟨0,0,_,h⟩

end Ricci5.EguchiHanson.Link
