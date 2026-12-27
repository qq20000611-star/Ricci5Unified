import Ricci5.KummerScalarGradientRows
import Ricci5.KummerPhysicalRowScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identification of the affine Eguchi--Hanson Hodge symbol with the
physical inverse metric up to the boundary of the exact core. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric MetricRigidity Wirtinger EHMaximum RealGeometry
open HodgeAffine FibreWeight Schauder RadialHodge ChartCompactness

private theorem deriv_cutoff_closed {u : ℝ} (hu : u≤1) : deriv Radial.cutoff u=0 := by
  have closed : IsClosed {x | deriv Radial.cutoff x=0} :=
    isClosed_eq (Radial.cutoff_smooth.continuous_deriv (by simp)) continuous_const
  have incl : Iio (1:ℝ)⊆{x | deriv Radial.cutoff x=0} := fun _ h => Radial.deriv_cutoff_inner h
  exact closure_minimal incl closed (by simpa only [closure_Iio,mem_Iic] using hu)

theorem cap_core_matrix (P : BackgroundScale) (b : Tip) (s : Bool) (p : C2) (hp : radiusSq p≤P.S) :
    P.chartMatrix (.cap b s) p=CapMetric.matrix (EHMaximum.Q P.a p) 1 p := by
  have cut := Radial.cutoff_inner ((div_le_one P.hS).mpr hp)
  have der := deriv_cutoff_closed ((div_le_one P.hS).mpr hp)
  change CapMetric.matrix (Radial.momentum P.a P.S (radiusSq p)) (Radial.density P.a P.S (radiusSq p)) p=_
  simp only [Radial.momentum,Radial.density,cut,der,mul_zero,mul_one,zero_add,EHMaximum.Q,
    radiusSq_square,fibreSquare,add_comm]

theorem core_chartInverse (P : BackgroundScale) (b : Tip) (s : Bool) (p : C2)
    (hp : radiusSq p≤P.S) (i j : Fin 2) :
    (chartInverse P (.cap b s) i j).val p=(EHMaximum.inverse P.a P.ha i j).val p := by
  have H := congrArg (fun M : M2 => M i j) (chartInverse_matrix P (.cap b s) p)
  rw [cap_core_matrix P b s p hp,CapMetric.determinant_matrix (Q_pos P.ha p).ne'] at H
  rw [show (chartInverse P (.cap b s) i j).val p=_ from H]
  clear H
  have hn : (EHMaximum.Q P.a p:ℂ)≠0 := by exact_mod_cast (Q_pos P.ha p).ne'
  have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  have normC (z : ℂ) : ((Complex.normSq z:ℝ):ℂ)=star z*z := Complex.normSq_eq_conj_mul_self
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,MetricRigidity.Form.matrix,CapMetric.matrix,coframeMatrix,coefficient,
      EHMaximum.inverse,qinv,hinv,hfun_val,Complex.normSq_mul,Complex.normSq_conj,
      Matrix.smul_apply,smul_eq_mul] <;>
    push_cast
  all_goals try simp only [normC,Complex.star_def]
  all_goals field_simp [hn,hh] <;> ring

theorem real_output_gradient (v : ℝ) (k : I) :
    ComplexChart.realOutput (0,((v/2:ℝ):ℂ)) k=(if k=0 then 2*v else 0) := by
  fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> ring

theorem core_scaled_gradient_rows (P : BackgroundScale) (δ : ℝ) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (b : Tip) (s : Bool) (p : C2) (v : E)
    (hp : radiusSq (CapHodgeScale.linear P.a (CenteredCap.location p v))≤P.S) (k : I) :
    ∃ y : Resolved, y∈chartSet b s ∧ coordinates b s y=CapHodgeScale.linear P.a (CenteredCap.location p v) ∧
      (LocalPatch.core b s p).rows P δ (scalarGradient P (fun z => (f z:ℂ))) k v=
        P.a^2*multiplier P.a δ*(if k=0 then 2*Forms.mongeLinear P f y else 0) := by
  let z := CapHodgeScale.linear P.a (CenteredCap.location p v)
  have hfit := P.fit
  have mem : z∈affineDomain := by
    change radiusSq z<coreRadius^2
    apply hp.trans_lt
    norm_num [coreRadius] at hfit ⊢
    linarith [P.hS]
  let q : affineDomain := ⟨z,mem⟩
  let y := chartParam b s q
  let F := (ChartIndex.cap b s).atParam q
  let w := scalarGradient P (fun z => (f z:ℂ))
  have he := gradient_rows_eq_monge P hf F (mem_univ _)
  have eqn : (fun i j => (EHMaximum.inverse P.a P.ha i j).val z)=
      (fun i j => (chartInverse P (.cap b s) i j).val z) :=
    funext fun i => funext fun j => (core_chartInverse P b s z hp i j).symm
  refine ⟨y,param_mem b s q,?_,?_⟩
  · exact coordinates_param b s q
  · change P.a^2*ComplexChart.realOutput (hodgeRows _ (fderiv ℝ (fun q' => multiplier P.a δ • representative w (.cap b s) q') z)) k=_
    rw [show (fun q' => multiplier P.a δ • representative w (.cap b s) q')=
      multiplier P.a δ • representative w (.cap b s) from rfl,
      fderiv_const_smul_field,Pi.smul_apply,Concentration.hodge_jet_smul,Concentration.real_output_smul]
    change P.a^2*(multiplier P.a δ*ComplexChart.realOutput (hodgeRows (fun i j => (EHMaximum.inverse P.a P.ha i j).val z) _) k)=_
    rw [eqn]
    change hodgeRows (fun i j => (chartInverse P (.cap b s) i j).val z) (fderiv ℝ (representative w (.cap b s)) z)=
      (0,((Forms.mongeLinear P f y/2:ℝ):ℂ)) at he
    rw [he,real_output_gradient,mul_assoc]

end Ricci5.Kummer.Variational
