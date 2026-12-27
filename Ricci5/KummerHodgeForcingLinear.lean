import Ricci5.KummerFinitePhysicalForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The bounded chart samples are the values of a real linear operator on
the submodule of smooth geometric sections of the actual Kummer resolution. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness Wirtinger

theorem representative_sub (u v : OneForm) (i : ChartIndex) (z : C2) :
    representative (u-v) i z=representative u i z-representative v i z := by
  classical
  by_cases hz : z∈i.domain <;> simp [representative,hz,chartCoeffs,FibreWeight.coefficients]

theorem SmoothInCharts.sub {u v : OneForm} (hu : SmoothInCharts u) (hv : SmoothInCharts v) : SmoothInCharts (u-v) := by
  intro i
  have e : representative (u-v) i=(fun z => representative u i z-representative v i z) := funext (representative_sub u v i)
  rw [e]; exact (hu i).sub (hv i)

theorem smooth_zero : SmoothInCharts (0:OneForm) := by
  intro i
  have e : representative 0 i=(fun _ => 0) := by
    funext z
    classical
    by_cases hz : z∈i.domain <;> simp [representative,hz,chartCoeffs,FibreWeight.coefficients]
  rw [e]; exact contDiffOn_const

def smoothFields : Submodule ℝ OneForm where
  carrier := {u | SmoothInCharts u}
  zero_mem' := smooth_zero
  add_mem' := fun {u v} hu hv => by
    have h := SmoothInCharts.sub hu (smooth_zero.sub hv)
    change SmoothInCharts (u+v)
    simpa only [zero_sub,sub_neg_eq_add] using h
  smul_mem' := fun c _ h => SmoothInCharts.smul h c

private theorem lift_sub (u v : OneForm) (b : Tip) (s : Bool) (q : C2) :
    inLift (u-v) b s q=inLift u b s q-inLift v b s q := by
  simp only [inLift,FibreWeight.coefficients,representative_sub,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
  apply Prod.ext <;> dsimp <;> ring

private theorem hodge_sub (H : Fin 2 → Fin 2 → ℂ) (D G : C2 →L[ℝ] C2) : hodgeRows H (D-G)=hodgeRows H D-hodgeRows H G := by
  have comp (v w : C2) (j : Fin 2) : component (v-w) j=component v j-component w j := by fin_cases j <;> rfl
  have jet (b : Bool) (i j : Fin 2) : wirtingerJet b i j (D-G)=wirtingerJet b i j D-wirtingerJet b i j G := by
    simp only [wirtingerJet,ContinuousLinearMap.sub_apply,comp]; ring
  have fst (v w : C2) : (v-w).1=v.1-w.1 := rfl
  have snd (v w : C2) : (v-w).2=v.2-w.2 := rfl
  apply Prod.ext <;> simp only [hodgeRows,jet,Fin.sum_univ_two,fst,snd] <;> ring

private theorem output_sub (v w : C2) (k : I) : ComplexChart.realOutput (v-w) k=
    ComplexChart.realOutput v k-ComplexChart.realOutput w k := by
  fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring

private theorem shell_output_sub (v w : C2) (k : I) : output (v-w) k=output v k-output w k := by
  have e : ((1/2)*(v-w).1,(v-w).2)=((1/2)*v.1,v.2)-((1/2)*w.1,w.2) := by ext <;> simp [mul_sub]
  rw [output,e,output_sub]; rfl

private theorem derivative_sub {f g : C2 → C2} {q : C2} (m : ℝ) (df : DifferentiableAt ℝ f q)
    (dg : DifferentiableAt ℝ g q) :
    fderiv ℝ (fun z => m • (f z-g z)) q=fderiv ℝ (fun z => m • f z) q-fderiv ℝ (fun z => m • g z) q := by
  simp only [smul_sub]; exact fderiv_fun_sub (df.const_smul m) (dg.const_smul m)

theorem physical_rows_sub {P : BackgroundScale} (δ : ℝ) {u v : OneForm} (hu : SmoothInCharts u) (hv : SmoothInCharts v)
    {c : LocalPatch} {h : ℝ} (valid : Admissible P h c) (k : I) {x : E} (hx : x∈closedBall (0:E) h) :
    c.rows P δ (u-v) k x=c.rows P δ u k x-c.rows P δ v k x := by
  have U := hu.regular valid
  have V := hv.regular valid
  cases c with
  | core b s p =>
    obtain ⟨O,op,inc,su⟩ := U
    obtain ⟨R,rp,ins,sv⟩ := V
    have du := ((su _ (inc x hx)).contDiffAt (op.mem_nhds (inc x hx))).differentiableAt (by simp)
    have dv := ((sv _ (ins x hx)).contDiffAt (rp.mem_nhds (ins x hx))).differentiableAt (by simp)
    simp only [LocalPatch.rows,CenteredCap.physicalRows,representative_sub,derivative_sub _ du dv,hodge_sub,output_sub,mul_sub]
  | shell b s r z =>
    obtain ⟨O,op,inc,su⟩ := U
    obtain ⟨R,rp,ins,sv⟩ := V
    have du := ((su _ (inc x hx)).contDiffAt (op.mem_nhds (inc x hx))).differentiableAt (by simp)
    have dv := ((sv _ (ins x hx)).contDiffAt (rp.mem_nhds (ins x hx))).differentiableAt (by simp)
    simp only [LocalPatch.rows,Annular.physicalRows,lift_sub,derivative_sub _ du dv,hodge_sub,shell_output_sub,mul_sub]
  | window t =>
    obtain ⟨O,op,inc,su⟩ := U
    obtain ⟨R,rp,ins,sv⟩ := V
    have e (j : I) : windowReal t (u-v) j=windowReal t u j-windowReal t v j := by
      funext z; fin_cases j <;> simp [windowReal,representative_sub,coneComponent,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
    have der (j : I) := fderiv_sub (((su j _ (inc hx)).contDiffAt (op.mem_nhds (inc hx))).differentiableAt (by simp))
      (((sv j _ (ins hx)).contDiffAt (rp.mem_nhds (ins hx))).differentiableAt (by simp))
    simp only [LocalPatch.rows,coordinateRows,←FlatCone.flatRowMap_apply,LocalMetric.partialDeriv,e,der,ContinuousLinearMap.sub_apply]
    exact (FlatCone.flatRowMap k).map_sub _ _

def physicalData (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1) (u : smoothFields) :
    ForcingSpace P := forcingData (smooth_forcing_finite P hδ hα hα' u.property)

theorem physicalData_sub (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1) (u v : smoothFields) :
    physicalData P hδ hα hα' (u-v)=physicalData P hδ hα hα' u-physicalData P hδ hα hα' v := by
  apply lp.ext
  funext t
  change forcingSample (P:=P) δ α (physicalForcing P δ (u.val-v.val)) t=forcingSample (P:=P) δ α (physicalForcing P δ u.val) t-
    forcingSample (P:=P) δ α (physicalForcing P δ v.val) t
  cases t with
  | value c k x => simp only [forcingSample,physicalForcing,physical_rows_sub δ u.property v.property c.valid k x.property,mul_sub]
  | difference c k x y =>
    simp only [forcingSample,physicalForcing,physical_rows_sub δ u.property v.property c.valid k x.property,
      physical_rows_sub δ u.property v.property c.valid k y.property]; ring

theorem physicalData_smul (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1) (a : ℝ) (u : smoothFields) :
    physicalData P hδ hα hα' (a • u)=a • physicalData P hδ hα hα' u := by
  apply lp.ext
  funext t
  change forcingSample (P:=P) δ α (physicalForcing P δ (a • u.val)) t=a*forcingSample (P:=P) δ α (physicalForcing P δ u.val) t
  cases t <;> simp only [forcingSample,physicalForcing,physical_rows_smul] <;> ring

def smoothHodgeOperator (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1) :
    smoothFields →ₗ[ℝ] ForcingSpace P where
  toFun := physicalData P hδ hα hα'
  map_add' u v := by
    have sub := physicalData_sub P hδ hα hα' u ((-1:ℝ) • v)
    have neg : (-1:ℝ) • v = -v := by
      apply Subtype.ext; funext y; ext z; exact neg_one_smul ℝ (v.val y z)
    have source : u-(-v)=u+v := by
      apply Subtype.ext; funext y; ext z; exact sub_neg_eq_add (u.val y z) (v.val y z)
    rw [physicalData_smul,neg,neg_one_smul ℝ,source,sub_neg_eq_add] at sub
    exact sub
  map_smul' := physicalData_smul P hδ hα hα'

end Ricci5.Kummer.Concentration
