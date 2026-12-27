import Ricci5.KummerCapFieldCompactness
import Ricci5.KummerInteriorJetLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! C¹ regularity of the whole cap limit, and passage to the classical Hodge
equation, from physical Hölder bounds and vanishing physical residuals. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness

def capVector (p : C2) (w : C2 → C2) := vectorize (ComplexChart.realForm (CenteredCap.pullForm p w))

def frameValues (p z : C2) : E :=
  let w:=(CenteredCap.adapted p).dual z
  ![w.1.re,-w.1.im,w.2.re+w.2.re,-(w.2.im+w.2.im)]

theorem cap_vector_value (p : C2) (w : C2 → C2) (x : E) :
    capVector p w x=frameValues p (w (CenteredCap.location p x)) := by funext j; fin_cases j <;> rfl

theorem frame_values_continuous (p : C2) : Continuous (frameValues p) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [frameValues,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> fun_prop

theorem centered_coordinates_smooth (p : C2) : ContDiff ℝ 1 (centeredCoordinates p) := by
  have r₁ : ContDiff ℝ 1 (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have r₂ : ContDiff ℝ 1 (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have i₁ : ContDiff ℝ 1 (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have i₂ : ContDiff ℝ 1 (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [centeredCoordinates,unphysical,CenteredCap.back,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons] <;> fun_prop

theorem recover_smooth (p : C2) : ContDiff ℝ 1 (recoverCovector p) := by
  have ev (j : I) : ContDiff ℝ 1 (fun x : E => x j) := contDiff_apply ℝ ℝ j
  have H : ContDiff ℝ 1 unpack :=
    (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 0).prodMk (ev 1).neg)).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp (((ev 2).div_const 2).prodMk ((ev 3).neg.div_const 2)))
  unfold recoverCovector
  exact (((contDiff_fst.comp H).sub (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp H)))).div_const _).prodMk
    (contDiff_const.mul (contDiff_snd.comp H))

theorem recover_value (p z : C2) (w : C2 → C2) :
    recoverCovector p (capVector p w (centeredCoordinates p z)-capVector p w 0)+w p=w z := by
  have h:=recover_difference p w (centeredCoordinates p z)
  rw [locate_coordinates] at h
  exact (congrArg (· +w p) h).trans (sub_add_cancel _ _)

def transportJet (p : C2) (L : E →L[ℝ] E) : C2 →L[ℝ] C2 :=
  (fderiv ℝ (recoverCovector p) 0).comp (L.comp (fderiv ℝ (centeredCoordinates p) p))

theorem transport_continuous (p : C2) : Continuous (transportJet p) := by unfold transportJet; fun_prop

theorem transport_derivative {p : C2} {w : C2 → C2} {L : E →L[ℝ] E} (h : HasFDerivAt (capVector p w) L 0) :
    HasFDerivAt w (transportJet p L) p := by
  let V:=capVector p w
  have hd : HasFDerivAt V L (centeredCoordinates p p) := by simpa only [centered_coordinates_zero] using h
  have coord:=((centered_coordinates_smooth p).differentiable (by norm_num) p).hasFDerivAt
  have inner:=((hd.comp p coord).sub_const (V 0))
  have outer : HasFDerivAt (recoverCovector p) (fderiv ℝ (recoverCovector p) 0) (V (centeredCoordinates p p)-V 0) := by
    simpa only [centered_coordinates_zero,sub_self] using ((recover_smooth p).differentiable (by norm_num) 0).hasFDerivAt
  have result : HasFDerivAt (fun z => recoverCovector p (V (centeredCoordinates p z)-V 0)+w p) (transportJet p L) p :=
    (HasFDerivAt.comp (f:=fun z => V (centeredCoordinates p z)-V 0) (g:=recoverCovector p)
      (f':=L.comp (fderiv ℝ (centeredCoordinates p) p)) (g':=fderiv ℝ (recoverCovector p) 0) p outer inner).add_const (w p)
  exact result.congr_of_eventuallyEq (Eventually.of_forall fun z => (recover_value p z w).symm)

theorem transport_C1 {p : C2} {w : C2 → C2} (h : ContDiffAt ℝ 1 (capVector p w) 0) : ContDiffAt ℝ 1 w p := by
  have hv : ContDiffAt ℝ 1 (capVector p w) (centeredCoordinates p p) := by simpa only [centered_coordinates_zero] using h
  have inner:=(hv.comp p (centered_coordinates_smooth p).contDiffAt).sub contDiffAt_const (g:=fun _ => capVector p w 0)
  have H:=((recover_smooth p).contDiffAt.comp p inner).add (g:=fun _ => w p) contDiffAt_const
  exact H.congr_of_eventuallyEq (Eventually.of_forall fun z => (recover_value p z w).symm)

theorem cap_limit_derivatives {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ} (b : Tip) (s : Bool)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (data : PhysicalCapRows P δ α u b s)
    {w : C2 → C2} (hv : ∀ p, Tendsto (fun n => capNormal (P n).a δ (u n) b s p) atTop (𝓝 (w p))) :
    ContDiff ℝ 1 w ∧ ∀ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => fderiv ℝ (capNormal (P (φ n)).a δ (u (φ n)) b s) p) atTop (𝓝 (fderiv ℝ w p)) := by
  let f n:=capNormal (P n).a δ (u n) b s
  have each (p : C2) : ContDiffAt ℝ 1 w p ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => fderiv ℝ (f (φ n)) p) atTop (𝓝 (fderiv ℝ w p)) := by
    obtain ⟨r,A,hr,hA,est⟩:=cap_local_derivatives ha sep hb hα hα' b s p data.normalized
    have values (x : E) : Tendsto (fun n => capVector p (f n) x) atTop (𝓝 (capVector p w x)) := by
      simp only [cap_vector_value]
      exact ((frame_values_continuous p).tendsto _).comp (hv _)
    obtain ⟨hc,φ,hm,d,dlim⟩:=interior_jet_limit (f:=fun n => coreReal (P n) δ b s p (u n)) hr hα hA values est
    refine ⟨transport_C1 hc,φ,hm,?_⟩
    have eqn (n : ℕ) := (transport_derivative (p:=p) (w:=f (φ n)) (d n).hasFDerivAt).fderiv
    have limit := ((transport_continuous p).tendsto _).comp dlim
    rw [(transport_derivative (hc.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    exact limit.congr (fun n => (eqn n).symm)
  exact ⟨contDiff_iff_contDiffAt.mpr (fun p => (each p).1),fun p => (each p).2⟩

def VanishingCapRows (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm) (b : Tip) (s : Bool) : Prop :=
  ∀ p k, Tendsto (fun n => (LocalPatch.core b s p).rows (P n) δ (u n) k 0) atTop (𝓝 0)

theorem physical_center_row {P : BackgroundScale} {u : OneForm} {b s p} (δ : ℝ) {h : ℝ} (hh : 0<h)
    (data : (LocalPatch.core b s p).regularOn P u h) (k : I) :
    ComplexChart.realOutput (HodgeOverlap.residual 1 one_pos (capNormal P.a δ u b s) p) k=
      (LocalPatch.core b s p).rows P δ u k 0 := by
  obtain ⟨O,ho,inc,sm⟩:=data
  let v:=fun q => multiplier P.a δ • representative u (.cap b s) q
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) v O := (contDiffOn_const (c:=multiplier P.a δ)).smul sm
  have inside:=inc 0 (mem_closedBall_self hh.le)
  have diff:=((smooth _ inside).contDiffAt (ho.mem_nhds inside)).differentiableAt (by simp)
  have eqn : CapHodgeScale.pull P.a v=capNormal P.a δ u b s := by funext q; exact (CapHodgeScale.linear P.a).map_smul _ _
  have H:=CenteredCap.physical_rows_scale (p:=p) (x:=0) P.ha k diff
  rw [eqn] at H
  simpa only [LocalPatch.rows,v,CenteredCap.unitRows,CenteredCap.location,map_zero,CenteredCap.point_at_zero,HodgeOverlap.residual,Bolt.unitInverse] using H

theorem cap_limit_hodge {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ} (b : Tip) (s : Bool)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (data : PhysicalCapRows P δ α u b s)
    (zero : VanishingCapRows P δ u b s) {w : C2 → C2}
    (hv : ∀ p, Tendsto (fun n => capNormal (P n).a δ (u n) b s p) atTop (𝓝 (w p))) :
    ContDiff ℝ 1 w ∧ ∀ p, HodgeOverlap.residual 1 one_pos w p=0 := by
  obtain ⟨hc,jet⟩:=cap_limit_derivatives b s ha sep hb hα hα' data hv
  refine ⟨hc,fun p => ?_⟩
  obtain ⟨φ,hm,hj⟩:=jet p
  obtain ⟨d,J,hd,_,reg⟩:=data p
  let V:=HodgeOverlap.residual 1 one_pos w p
  have output (k : I) : ComplexChart.realOutput V k=0 := by
    have cont : Continuous (fun z : C2 => ComplexChart.realOutput z k) := by
      fin_cases k <;> simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> fun_prop
    let mat:=fun i j => (EHMaximum.inverse 1 one_pos i j).val p
    have hrow := (ChartCompactness.hodgeRows_continuous.tendsto (mat,fderiv ℝ w p)).comp ((tendsto_const_nhds (x:=mat)).prodMk_nhds hj)
    have realLim : Tendsto (fun n => ComplexChart.realOutput (HodgeOverlap.residual 1 one_pos
        (capNormal (P (φ n)).a δ (u (φ n)) b s) p) k) atTop (𝓝 (ComplexChart.realOutput V k)) := (cont.tendsto V).comp hrow
    apply tendsto_nhds_unique realLim
    apply ((zero p k).comp hm.tendsto_atTop).congr'
    filter_upwards [hm.tendsto_atTop.eventually reg] with n hn
    exact (physical_center_row δ hd hn.1 k).symm
  have e₀:=output 0
  have e₁:=output 1
  have e₂:=output 2
  have e₃:=output 3
  change V=0
  apply Prod.ext <;> apply Complex.ext <;>
    simp [ComplexChart.realOutput,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at e₀ e₁ e₂ e₃ ⊢ <;> linarith

end Ricci5.Kummer.Concentration
