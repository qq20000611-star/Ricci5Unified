import Ricci5.KummerAnnularPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real normalized cubes on a punctured flat lift. Contraction by one
half in the second input undoes the factor two in the existing real chart.
A physical dilation pulls back the covector as well as its argument. -/
noncomputable section
open Set
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Schauder

def squeeze : Frame := ⟨1,0,1/2⟩
def expandV (v : C2) : C2 := (v.1,2*v.2)
def atPoint (z v : C2) : C2 := z+squeeze.tangent v
def location (z : C2) (x : E) := atPoint z (ComplexChart.physical x)
def inFrame (z : C2) (w : C2 → C2) (p : C2) := squeeze.dual (w (atPoint z p))
def dilation (r : ℝ) (w : C2 → C2) (p : C2) := r • w (r • p)
def localForm (r : ℝ) (z : C2) (w : C2 → C2) := ComplexChart.realForm (inFrame z (dilation r w))

theorem location_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 × E => location p.1 p.2) :=
  contDiff_fst.add ((squeeze.tangent.restrictScalars ℝ).contDiff.comp
    (ComplexChart.physical.contDiff.comp contDiff_snd))

theorem location_zero (z : C2) : location z 0=z := by simp [location,atPoint]

private theorem comp_expand (v : C2) (i : Fin 2) : component (expandV v) i=(stretch i:ℂ)*component v i := by
  fin_cases i <;> simp [component,expandV,stretch]

private theorem gram_expand (μ : Fin 2 → ℝ) (v : Fin 2 → C2) :
    chartMatrix (gram μ v)=gram μ (fun l => expandV (v l)) := by
  funext i j
  simp only [chartMatrix,gram,comp_expand,star_mul',Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

def output (u : C2) (k : I) := ComplexChart.realOutput ((1/2)*u.1,u.2) k

private theorem frame_rows (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (D : C2 →L[ℝ] C2) (k : I) :
    ComplexChart.realOutput (hodgeRows (chartMatrix (gram μ v)) (squeeze.jet D)) k=
      output (hodgeRows (gram μ v) D) k := by
  have hv (l : Fin 2) : squeeze.tangent (expandV (v l))=v l := by
    rw [Frame.tangent_apply]
    apply Prod.ext <;> simp [squeeze,expandV]
  rw [gram_expand,squeeze.rows D μ v _ hv]
  simp [output,squeeze]

private theorem inFrame_hasDeriv (z : C2) {w : C2 → C2} {p : C2} (hw : DifferentiableAt ℝ w (atPoint z p)) :
    HasFDerivAt (inFrame z w) (squeeze.jet (fderiv ℝ w (atPoint z p))) p :=
  (squeeze.dual.restrictScalars ℝ).hasFDerivAt.comp p (hw.hasFDerivAt.comp p
    ((squeeze.tangent.restrictScalars ℝ).hasFDerivAt.const_add z))

private theorem dilation_hasDeriv (r : ℝ) {w : C2 → C2} {p : C2} (hw : DifferentiableAt ℝ w (r • p)) :
    HasFDerivAt (dilation r w) (r^2 • fderiv ℝ w (r • p)) p := by
  let L := r • ContinuousLinearMap.id ℝ C2
  have h := L.hasFDerivAt.comp p (hw.hasFDerivAt.comp p L.hasFDerivAt)
  change HasFDerivAt (⇑L ∘ w ∘ (fun z => r • z)) _ p
  rw [show r^2 • fderiv ℝ w (r • p)=L.comp ((fderiv ℝ w (r • p)).comp L) from ?_]
  · exact h
  apply ContinuousLinearMap.ext
  intro v
  simp [L,pow_two,smul_smul]

private theorem jet_smul (t : ℝ) (D : C2 →L[ℝ] C2) (b : Bool) (i j : Fin 2) :
    wirtingerJet b i j (t • D)=(t:ℂ)*wirtingerJet b i j D := by
  have h (v : C2) : component (t • v) j=(t:ℂ)*component v j := by
    fin_cases j <;> simp [component,Complex.real_smul]
  simp only [wirtingerJet,ContinuousLinearMap.smul_apply,h]
  ring

private theorem output_hom (t : ℝ) (H : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) (k : I) :
    output (hodgeRows H (t • D)) k=t*output (hodgeRows H D) k := by
  have e : hodgeRows H (t • D)=t • hodgeRows H D := by
    apply Prod.ext
    · simp [hodgeRows,jet_smul,Complex.real_smul]; ring
    · simp only [hodgeRows,jet_smul,Fin.sum_univ_two,Prod.smul_snd,Complex.real_smul]; ring
  rw [e]
  fin_cases k <;> simp [output,ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

def physicalRows (a S r : ℝ) (z : C2) (w : C2 → C2) (k : I) (x : E) :=
  let y:=r • location z x
  output (hodgeRows (physicalInverse a S y) (fderiv ℝ w y)) k

def coefficients (a S r : ℝ) (z : C2) : Coefficients := fun k j i x =>
  ComplexChart.principal (chartMatrix (physicalInverse a S (r • location z x))) k j i

theorem chart_rows {a S r : ℝ} {z : C2} {w : C2 → C2} {x : E}
    (hw : DifferentiableAt ℝ w (r • location z x)) (k : I) :
    chartVariableRows (coefficients a S r z) (localForm r z w) k x=r^2*physicalRows a S r z w k x := by
  let y:=r • location z x
  let μ:=weights (Radial.momentum a S (flatNorm y)) (Radial.density a S (flatNorm y)) (flatNorm y)
  have hd := dilation_hasDeriv r (p:=atPoint z (ComplexChart.physical x)) hw
  have hf := inFrame_hasDeriv z (p:=ComplexChart.physical x) hd.differentiableAt
  have eqn := ComplexChart.coordinate_rows_eq _ x hf.differentiableAt (chartMatrix (gram μ (basis y))) k
  rw [hf.fderiv,hd.fderiv,frame_rows,output_hom] at eqn
  exact eqn

theorem localForm_smoothOn {Ω : Set C2} {w : C2 → C2} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w Ω) (r : ℝ) (z : C2) (j : I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localForm r z w j) ((fun x => r • location z x) ⁻¹' Ω) := by
  let L := r • ContinuousLinearMap.id ℝ C2
  have ho : ContDiffOn ℝ (⊤ : ℕ∞) (dilation r w) (L ⁻¹' Ω) :=
    L.contDiff.comp_contDiffOn (hw.comp L.contDiff.contDiffOn (fun _ hx => hx))
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (inFrame z (dilation r w)) (atPoint z ⁻¹' (L ⁻¹' Ω)) :=
    (squeeze.dual.restrictScalars ℝ).contDiff.comp_contDiffOn (ho.comp
      (contDiff_const.add (squeeze.tangent.restrictScalars ℝ).contDiff).contDiffOn (fun _ hx => hx))
  exact ComplexChart.realForm_smoothOn hi j

end Ricci5.Kummer.Annular
