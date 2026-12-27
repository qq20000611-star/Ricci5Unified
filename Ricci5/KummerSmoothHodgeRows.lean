import Ricci5.KummerSmoothPhysicalForms
import Ricci5.KummerPhysicalRowScaling
import Ricci5.KummerAnnularWirtinger

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smoothness of the actual affine and annular first-order operators
as their center, dilation and evaluation point vary. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness Wirtinger

private theorem make_rows_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} {A : V → Fin 2 → Fin 2 → ℂ} {D : V → (C2 →L[ℝ] C2)}
    (ha : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => A x i j) v)
    (hd : ContDiffAt ℝ (⊤ : ℕ∞) D v) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => hodgeRows (A x) (D x)) v := by
  have ev (q : C2) (j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => component (D x q) j) v := by
    fin_cases j
    · exact (hd.clm_apply (contDiffAt_const (c:=q))).fst
    · exact (hd.clm_apply (contDiffAt_const (c:=q))).snd
  have jet b i j : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => wirtingerJet b i j (D x)) v :=
    contDiffAt_const.mul ((ev _ _).add (contDiffAt_const.mul (ev _ _)))
  have term b i := (ha i b).mul (jet true b i)
  simpa only [hodgeRows,Fin.sum_univ_two] using ((jet false 0 1).sub (jet false 1 0)).prodMk
    (((term 0 0).add (term 0 1)).add ((term 1 0).add (term 1 1)))

private theorem real_output_smooth (k : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : C2 => ComplexChart.realOutput v k) := by
  fin_cases k
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)

private theorem shell_inverse_smooth (P : BackgroundScale) {q : C2} (hp : 0<flatNorm q) (i j : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => physicalInverse P.a P.S z i j) q := by
  have b := flatNorm_smooth.contDiffAt (x:=q)
  have arg := b.div_const P.S
  have cutoff := Radial.cutoff_smooth.contDiffAt.comp q arg
  have dcut : ContDiff ℝ (⊤ : ℕ∞) (deriv Radial.cutoff) := ContDiff.deriv' (by simpa using Radial.cutoff_smooth)
  have dx := dcut.contDiffAt.comp q arg
  have pos : 0<(flatNorm q)^2+P.a^4*Radial.cutoff (flatNorm q/P.S) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (mul_nonneg (by positivity) (Radial.cutoff_nonneg _))
  have mom : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Radial.momentum P.a P.S (flatNorm z)) q :=
    ((b.pow 2).add (contDiffAt_const.mul cutoff)).sqrt pos.ne'
  have den : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Radial.density P.a P.S (flatNorm z)) q :=
    contDiffAt_const.add ((contDiffAt_const.div (contDiffAt_const.mul b) (mul_ne_zero (mul_ne_zero (by norm_num) P.hS.ne') hp.ne')).mul dx)
  have dpos := Radial.density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small hp
  have mpos := Radial.momentum_pos P.a P.S hp
  have weight (l : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (weights (Radial.momentum P.a P.S (flatNorm z))
      (Radial.density P.a P.S (flatNorm z)) (flatNorm z) l:ℂ)) q := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp q
    fin_cases l
    · exact contDiffAt_const.div (contDiffAt_const.mul mom) (mul_ne_zero (by norm_num) mpos.ne')
    · exact mom.div ((contDiffAt_const.mul den).mul (b.pow 2)) (by dsimp; positivity)
  have cj : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => star w) := Complex.conjCLE.contDiff
  have vec (l m : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => component (basis z l) m) := by
    fin_cases l <;> fin_cases m
    · exact (cj.comp contDiff_snd).neg
    · exact cj.comp contDiff_fst
    · exact contDiff_fst
    · exact contDiff_snd
  have term l := ((weight l).mul (vec l i).contDiffAt).mul (cj.contDiffAt.comp q (vec l j).contDiffAt)
  simpa only [physicalInverse,halfInverse,gram,Fin.sum_univ_two,Function.comp_apply] using (term 0).add (term 1)

/-- The coefficients of the flux density are smooth away from the vertex. -/
theorem physical_density_matrix_smooth (P : BackgroundScale) {q : C2} (hp : 0<flatNorm q) (i j : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (Radial.density P.a P.S (flatNorm z):ℂ)*physicalInverse P.a P.S z i j) q := by
  have b := flatNorm_smooth.contDiffAt (x:=q)
  have dcut : ContDiff ℝ (⊤ : ℕ∞) (deriv Radial.cutoff) := ContDiff.deriv' (by simpa using Radial.cutoff_smooth)
  have den : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Radial.density P.a P.S (flatNorm z)) q :=
    contDiffAt_const.add ((contDiffAt_const.div (contDiffAt_const.mul b)
      (mul_ne_zero (mul_ne_zero (by norm_num) P.hS.ne') hp.ne')).mul
        (dcut.contDiffAt.comp q (b.div_const P.S)))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q den).mul (shell_inverse_smooth P hp i j)

theorem core_rows_smooth (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u)
    (b : Tip) (s : Bool) (k : I) {z : C2 × E}
    (dom : CapHodgeScale.linear P.a (CenteredCap.location z.1 z.2)∈affineDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : C2 × E => (LocalPatch.core b s v.1).rows P δ u k v.2) z := by
  let loc (v : C2 × E) := CapHodgeScale.linear P.a (CenteredCap.location v.1 v.2)
  have hl : ContDiff ℝ (⊤ : ℕ∞) loc := (CapHodgeScale.linear P.a).contDiff.comp CenteredCap.location_smooth
  have rep := ((hu (.cap b s)) (loc z) dom).contDiffAt (affineDomain_open.mem_nhds dom)
  have dh := ((contDiffAt_const (c:=multiplier P.a δ)).smul rep).fderiv_right (m:= (⊤ : ℕ∞)) (by simp)
  exact contDiffAt_const.mul ((real_output_smooth k).contDiffAt.comp z
    (make_rows_smooth (fun i j => (Wirtinger.smooth (EHMaximum.inverse P.a P.ha i j)).contDiffAt.comp z hl.contDiffAt)
      (dh.comp z hl.contDiffAt)))

abbrev ShellParameters := ℝ × C2

def shellPoint (v : ShellParameters × E) : C2 := v.1.1 • location v.1.2 v.2

theorem shell_point_smooth : ContDiff ℝ (⊤ : ℕ∞) shellPoint :=
  (contDiff_fst.comp contDiff_fst).smul (location_smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

theorem shell_rows_smooth (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u)
    (b : Tip) (s : Bool) (k : I) {z : ShellParameters × E}
    (hr : 0<z.1.1) (hl : lead s (shellPoint z)≠0) (rad : flatNorm (shellPoint z)<coreRadius^2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => (LocalPatch.shell b s v.1.1 v.1.2).rows P δ u k v.2) z := by
  have pos := flatNorm_positive (v:=shellPoint z) (fun e => hl (by rw [e]; cases s <;> rfl))
  have loc := shell_point_smooth.contDiffAt (x:=z)
  have r : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => v.1.1) z := contDiffAt_fst.comp z contDiffAt_fst
  have mult : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => multiplier v.1.1 δ) z :=
    (r.mul ((r.pow 4).rpow_const_of_ne (by dsimp; positivity))).inv (by dsimp; positivity)
  have jet := (((hu.lift b s hl rad).fderiv_right (m:= (⊤ : ℕ∞)) (by simp)).comp z loc)
  have out : ContDiff ℝ (⊤ : ℕ∞) (fun v : C2 => output v k) :=
    (real_output_smooth k).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have eqn (v : ShellParameters × E) : fderiv ℝ (fun q => multiplier v.1.1 δ • inLift u b s q) (shellPoint v)=
      multiplier v.1.1 δ • fderiv ℝ (inLift u b s) (shellPoint v) :=
    congrFun (fderiv_const_smul_field (f:=inLift u b s) (multiplier v.1.1 δ)) _
  change ContDiffAt ℝ _ (fun v : ShellParameters × E => v.1.1^2*output
    (hodgeRows (physicalInverse P.a P.S (shellPoint v)) (fderiv ℝ (fun q => multiplier v.1.1 δ • inLift u b s q) (shellPoint v))) k) z
  simp only [eqn]
  exact (r.pow 2).mul (out.contDiffAt.comp z (make_rows_smooth (fun i j => (shell_inverse_smooth P pos i j).comp z loc)
    (mult.smul jet)))

end Ricci5.Kummer.Concentration
