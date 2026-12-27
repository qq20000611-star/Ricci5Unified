import Ricci5.KummerRegularWindowLimits

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passage from real derivatives inside flat K3 windows to the classical
translation equations on the punctured covering torus. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness

def torusJet (w : Torus → C2) (t : Torus) : E →L[ℝ] E := fderiv ℝ (torusVector t w) 0

theorem torusJet_translate (w : Torus → C2) (t : Torus) (x : E) :
    torusJet w (torusPoint t x)=fderiv ℝ (torusVector t w) x := by
  have eq : torusVector (torusPoint t x) w = fun z => torusVector t w (x+z) := by
    funext z; simp only [torusVector,torusPoint_add]
  rw [torusJet,eq,fderiv_comp_add_left,add_zero]

theorem torusJet_continuousAt {w : Torus → C2} {t : Torus} (hc : ContDiffAt ℝ 1 (torusVector t w) 0) :
    ContinuousAt (torusJet w) t := by
  rw [ContinuousAt,←torusPoint_nhds t,tendsto_map'_iff]
  have hd : ContinuousAt (fderiv ℝ (torusVector t w)) 0 :=
    (hc.fderiv_right (m:=0) (by norm_num)).continuousAt
  change Tendsto (fun x => torusJet w (torusPoint t x)) (𝓝 0) (𝓝 (torusJet w t))
  simp_rw [torusJet_translate]
  exact hd.tendsto

theorem torusComponent_continuousAt {w : Torus → C2} {t : Torus}
    (hc : ContDiffAt ℝ 1 (torusVector t w) 0) (j : I) :
    ContinuousAt (fun z => (coneComponent (w z) j : ℂ)) t := by
  rw [ContinuousAt,←torusPoint_nhds t,tendsto_map'_iff]
  have H := Complex.continuous_ofReal.continuousAt.comp
    ((continuous_apply j).continuousAt.comp hc.continuousAt)
  simpa only [comp_def,torusVector,torusPoint_zero] using H.tendsto

private theorem axis_shift (t : Torus) (i : I) (s : ℝ) :
    torusPoint t (s • (Pi.single i 1 : E))=FlatHodge.shift i s t := by
  apply congrArg (t+·)
  funext j
  by_cases hj : j=i
  · subst j
    simp [wrap]
  · simp [wrap,Pi.single_eq_of_ne hj]

def torusPartial (w : Torus → C2) (i j : I) (t : Torus) : ℂ :=
  (torusJet w t (Pi.single i 1) j : ℝ)

theorem torusPartial_continuousAt {w : Torus → C2} {t : Torus}
    (hc : ContDiffAt ℝ 1 (torusVector t w) 0) (i j : I) : ContinuousAt (torusPartial w i j) t := by
  exact Complex.continuous_ofReal.continuousAt.comp ((continuous_apply j).continuousAt.comp
    ((torusJet_continuousAt hc).clm_apply continuousAt_const))

theorem torusPartial_hasDerivAt {w : Torus → C2} {t : Torus}
    (hc : ContDiffAt ℝ 1 (torusVector t w) 0) (i j : I) :
    HasDerivAt (fun s : ℝ => (coneComponent (w (FlatHodge.shift i s t)) j : ℂ)) (torusPartial w i j t) 0 := by
  let e : E := Pi.single i 1
  have line : HasDerivAt (fun s : ℝ => s • e) e 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const e
  have hd : HasDerivAt (fun s : ℝ => torusVector t w (s • e)) (torusJet w t e) 0 :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (zero_smul ℝ e).symm
  let eval := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j)
  have out := eval.hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [eval,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply,comp_def,torusVector,e,axis_shift,torusPartial] using out

/-- The real K3 window rows as a continuous function of the real jet. -/
def flatJetRow (k : I) (D : E →L[ℝ] E) : ℝ :=
  FlatCone.rows (fun i j => D (Pi.single i 1) j) k

theorem flatJetRow_continuous (k : I) : Continuous (flatJetRow k) := by
  have ent (i j : I) : Continuous (fun D : E →L[ℝ] E => D (Pi.single i 1) j) :=
    (continuous_apply j).comp ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)).continuous)
  fin_cases k
  · exact (((ent 0 0).add (ent 1 1)).add (ent 2 2)).add (ent 3 3)
  · exact (((ent 0 1).sub (ent 1 0)).add (ent 2 3)).sub (ent 3 2)
  · exact (((ent 0 2).sub (ent 2 0)).add (ent 3 1)).sub (ent 1 3)
  · exact (((ent 0 3).sub (ent 3 0)).add (ent 1 2)).sub (ent 2 1)

theorem flatJetRow_vectorize {f : I → E → ℝ} {x : E} (hd : DifferentiableAt ℝ (vectorize f) x) (k : I) :
    flatJetRow k (fderiv ℝ (vectorize f) x)=coordinateRows f k x := by
  have diff (j : I) : DifferentiableAt ℝ (f j) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j).differentiableAt.comp x hd
  simp only [flatJetRow,coordinateRows,vector_entry diff,chartGrad]

theorem regular_limit_classical {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : PhysicalWindowRows P δ α u)
    (zero : VanishingWindowRows P δ u) {w : Torus → C2}
    (hv : ∀ t, t∉range halfPeriod → Tendsto (fun n => torusCoeffs (u n) t) atTop (𝓝 (w t))) :
    ∀ t, t∉range halfPeriod → ContDiffAt ℝ 1 (torusVector t w) 0 ∧
      FlatHodge.equations (fun i j => torusPartial w i j t)=0 := by
  intro t ht
  obtain ⟨hc,φ,hm,d,dlim⟩ := regular_window_jet ha hS hb hα hα' rows hv ht
  refine ⟨hc,?_⟩
  funext k
  have L := ((flatJetRow_continuous k).tendsto _).comp dlim
  have zeros := (zero t ht k).comp hm.tendsto_atTop
  have value : flatJetRow k (torusJet w t)=0 := by
    apply tendsto_nhds_unique L
    exact zeros.congr (fun n => (flatJetRow_vectorize (d n) k).symm)
  change FlatHodge.equations (fun i j => ((torusJet w t (Pi.single i 1) j : ℝ) : ℂ)) k=0
  rw [←FlatCone.rows_complex]
  exact_mod_cast value

/-- No classical regularity or equation for the limiting field appears in
the hypotheses. Both follow from the regular-window residuals of the sequence. -/
theorem regular_limit_zero_of_rows {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ≤0) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) {w : Torus → C2}
    (hv : ∀ t, t∉range halfPeriod → Tendsto (fun n => torusCoeffs (u n) t) atTop (𝓝 (w t))) :
    ∀ t, t∉range halfPeriod → w t=0 := by
  have H := regular_limit_classical ha hS hb hα hα' rows zero hv
  exact torus_limit_zero ha hS hδ hδ' hb hv
    (fun j t ht => (torusComponent_continuousAt (H t ht).1 j).continuousWithinAt)
    (fun i j t ht => (torusPartial_continuousAt (H t ht).1 i j).continuousWithinAt)
    (fun i j t ht => torusPartial_hasDerivAt (H t ht).1 i j)
    (fun t ht => (H t ht).2)

end Ricci5.Kummer.Concentration
