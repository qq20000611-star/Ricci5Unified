import Ricci5.KummerCoreArithmetic
import Ricci5.KummerConeWeightLimit
import Ricci5.KummerClassicalFlatKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The torus limit inherits the physical growth at the sixteen tips.
The deck involution already acts by a minus sign on the actual coefficients. -/
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine

def torusCoeffs (u : OneForm) (t : Torus) := representative u (.window t) 0

private theorem mk_neg (t : Torus) : quotientPoint (-t)=quotientPoint t :=
  Quotient.sound (show signSetoid.r (-t) t from Or.inr rfl)

theorem regular_of_not_half {t : Torus} (h : t∉range halfPeriod) : quotientPoint t∈regular := by
  rintro ⟨b,e⟩
  rcases (Quotient.exact e : signSetoid.r (halfPeriod b) t) with e|e
  · exact h ⟨b,e⟩
  · exact h ⟨b,by simpa [neg_halfPeriod] using congrArg Neg.neg e⟩

private theorem neg_window (t : Torus) (v : C2) : baseWindow (-t) (-v)=baseWindow t v := by
  change quotientPoint (-t+periods (-v))=quotientPoint (t+periods v)
  rw [map_neg,←neg_add,mk_neg]

private theorem mirrored (t : Torus) (f : windowDomain t) (g : windowDomain (-t))
    (h : g.val= -f.val) : windowParam t f=windowParam (-t) g := by
  apply eq_of_regular_blowdown (x:=windowParam t f) (y:=windowParam (-t) g) (window_regular t f)
  change baseWindow t f.val=baseWindow (-t) g.val
  rw [h,neg_window]

theorem torus_coeffs_odd (u : OneForm) {t : Torus} (ht : quotientPoint t∈regular) :
    torusCoeffs u (-t)= -torusCoeffs u t := by
  let i:=ChartIndex.window t
  let j:=ChartIndex.window (-t)
  have ht' : quotientPoint (-t)∈regular := (mk_neg t).symm ▸ ht
  let f : windowDomain t:=⟨0,window_origin ht⟩
  let g : windowDomain (-t):=⟨0,window_origin ht'⟩
  letI : Nonempty i.domain:=⟨f⟩
  letI : Nonempty j.domain:=⟨g⟩
  let y:=windowParam t f
  have atY : windowParam (-t) g=y := (mirrored t f g (by change 0= -(0:C2); simp)).symm
  let F : SurfaceFrame y:=i.atParam f
  let G : SurfaceFrame y:=⟨j,g,atY⟩
  have near : ∀ᶠ v : C2 in 𝓝 0, -v∈j.domain :=
    ((j.domain_open.preimage continuous_neg).mem_nhds (by change -(0:C2)∈j.domain; rw [neg_zero]; exact g.property))
  have germ : (j.chart ∘ i.chart.symm) =ᶠ[𝓝 (0:C2)] (fun v => -v) := by
    filter_upwards [i.domain_open.mem_nhds f.property,near] with v hi hj
    let v₁ : i.domain:=⟨v,hi⟩
    let v₂ : j.domain:=⟨-v,hj⟩
    have same : i.param v₁=j.param v₂ := mirrored _ _ _ rfl
    change j.chart (i.chart.symm v₁.val)=v₂.val
    rw [i.chart_symm_param,same,j.chart_param]
  have de (v : C2) : fderiv ℂ (G.chart ∘ F.chart.symm) f.val v= -v := by
    rw [show fderiv ℂ (G.chart ∘ F.chart.symm) f.val=_ from germ.fderiv_eq (𝕜:=ℂ)]
    exact signed_derivative true 0 v
  have eqn (v : C2) : covPair (torusCoeffs u (-t)) (-v)=covPair (torusCoeffs u t) v := by
    have H:=chart_change F G (u y) v
    rw [show F.parameter.val=f.val from rfl,de,←representative_frame u G,←representative_frame u F] at H
    exact H
  apply Prod.ext
  · simpa [covPair] using neg_eq_iff_eq_neg.mp (show -(torusCoeffs u (-t)).1=(torusCoeffs u t).1 by simpa [covPair] using eqn (1,0))
  · simpa [covPair] using neg_eq_iff_eq_neg.mp (show -(torusCoeffs u (-t)).2=(torusCoeffs u t).2 by simpa [covPair] using eqn (0,1))

theorem eventually_exterior {S : ℕ → ℝ} (hS : Tendsto S atTop (𝓝 0)) {y : Resolved}
    (hy : blowdown y∈regular) : ∀ᶠ n in atTop, y∈exterior (S n) := by
  have all (b : Tip) : ∀ᶠ n in atTop, 2*S n<denominator b (blowdown y) := by
    have pos : 0<denominator b (blowdown y) := by
      have nn : 0≤denominator b (blowdown y) := by
        generalize blowdown y=q
        induction q using Quotient.inductionOn with | _ t => exact denomAt_nonneg _
      exact lt_of_le_of_ne nn (Ne.symm ((regular_iff _).mp hy b))
    have tend : Tendsto (fun n => 2*S n) atTop (𝓝 0) := by simpa using hS.const_mul 2
    exact tend.eventually_lt_const pos
  filter_upwards [eventually_all.mpr all] with n hn
  exact fun b hb => (not_le_of_gt (hn b)) hb.2

theorem torus_limit_weight {P : ℕ → BackgroundScale} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0)) {δ M : ℝ} {u : ℕ → OneForm}
    (hb : ∀ n, Bounded (P n) δ M (u n)) {t : Torus} (ht : quotientPoint t∈regular) {w : C2}
    (hv : Tendsto (fun n => torusCoeffs (u n) t) atTop (𝓝 w)) :
    flatNorm w≤M*(base (quotientPoint t))^δ := by
  let f : windowDomain t:=⟨0,window_origin ht⟩
  let y:=windowParam t f
  have atT : blowdown y=quotientPoint t := by
    change quotientPoint (t+periods 0)=quotientPoint t
    rw [map_zero,add_zero]
  have pos:=base_pos_regular ht
  have sizes : Tendsto (fun n => fourth (P n).a y) atTop (𝓝 ((base (quotientPoint t))^2)) := by
    simpa [fourth,atT] using (ha.pow 4).add_const ((base (quotientPoint t))^2)
  have bound : ∀ᶠ n in atTop, flatNorm (torusCoeffs (u n) t)≤M*(fourth (P n).a y)^(δ/2) := by
    filter_upwards [eventually_exterior hS (atT.symm ▸ ht)] with n hn
    have H:= (bounded_iff _ _ _ _).mp (hb n) y
    have d : dualSquare (P n) y (u n y)=flatNorm (torusCoeffs (u n) t) := by
      have eqn:=dual_in_frame (P n) ((ChartIndex.window t).atParam f) hn (u n y)
      exact eqn.trans (congrArg flatNorm (representative_at (u n) (.window t) f).symm)
    rwa [d] at H
  have cont : Continuous flatNorm := (normSq_smooth.continuous.comp continuous_fst).add (normSq_smooth.continuous.comp continuous_snd)
  have H:=le_of_tendsto_of_tendsto (cont.continuousAt.tendsto.comp hv)
    ((sizes.rpow_const (Or.inl (sq_pos_of_pos pos).ne') (p:=δ/2)).const_mul M) bound
  simpa only [←Real.rpow_natCast_mul pos.le,Nat.cast_ofNat,show (2:ℝ)*(δ/2)=δ by ring] using H

theorem base_near_half (b : Tip) {t : Torus} (ht : t∈ball (halfPeriod b) (1/4))
    (hr : FlatHodge.euclideanRadius (halfPeriod b) t<coreRadius) :
    base (quotientPoint t)=(FlatHodge.euclideanRadius (halfPeriod b) t)^2 := by
  have hdist:= (FlatHodge.euclideanRadius_compare (mem_ball.mp ht).le).1.trans hr.le
  have rad : radius b (quotientPoint t)≤gateRadius := by
    rw [radius_mk]
    exact (div_le_div_iff_of_pos_right shape_pos).mp hdist
  rw [base_near b rad,FlatHodge.euclideanRadius,Real.sq_sqrt (Hopf.mass_nonneg _)]
  change denomAt (halfPeriod b+t)=_
  have hnorm : ‖halfPeriod b+t‖≤1/8 := rad.trans gate_le_eighth
  rw [denomAt,max_eq_left (sub_nonpos.mpr hnorm),add_zero,sub_eq_add_neg,neg_halfPeriod,add_comm]

private def torusComponent (w : Torus → C2) (j : Fin 4) (t : Torus) : ℂ :=
  (coneComponent (w t) j : ℝ)

theorem torus_limit_zero {P : ℕ → BackgroundScale} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0)) {δ M : ℝ} (hδ : -2<δ) (hδ' : δ≤0)
    {u : ℕ → OneForm} (hb : ∀ n, Bounded (P n) δ M (u n)) {w : Torus → C2}
    (hv : ∀ t, t∉range halfPeriod → Tendsto (fun n => torusCoeffs (u n) t) atTop (𝓝 (w t)))
    {g : Fin 4 → Fin 4 → Torus → ℂ}
    (hc : ∀ j, ContinuousOn (fun t => (coneComponent (w t) j:ℂ)) (range halfPeriod)ᶜ)
    (hg : ∀ i j, ContinuousOn (g i j) (range halfPeriod)ᶜ)
    (hd : ∀ i j t, t∉range halfPeriod → HasDerivAt
      (fun h : ℝ => (coneComponent (w (FlatHodge.shift i h t)) j:ℂ)) (g i j t) 0)
    (he : ∀ t, t∉range halfPeriod → FlatHodge.equations (fun i j => g i j t)=0) :
    ∀ t, t∉range halfPeriod → w t=0 := by
  have odd (t : Torus) (ht : t∉range halfPeriod) : w (-t)= -w t := by
    have reg : -t∉range halfPeriod := by
      rintro ⟨b,e⟩; apply ht; exact ⟨b,by simpa [neg_halfPeriod] using congrArg Neg.neg e⟩
    apply tendsto_nhds_unique (hv _ reg)
    exact (hv t ht).neg.congr (fun n => (torus_coeffs_odd (u n) (regular_of_not_half ht)).symm)
  have hm : 0≤M := by
    let y:=chartParam (0:Tip) true ⟨(0,0),by change radiusSq (0,0)<coreRadius^2; unfold radiusSq; core_bound⟩
    exact (mass_nonneg (P 0) δ (u 0) y).trans (hb 0 y)
  have growth j (b : Tip) : ∃ r : ℝ, 0<r ∧ ∃ C : ℝ, 0≤C ∧ ∀ t∈ball (halfPeriod b) (1/4), t≠halfPeriod b →
      FlatHodge.euclideanRadius (halfPeriod b) t<r →
        ‖torusComponent w j t‖≤C*FlatHodge.euclideanRadius (halfPeriod b) t^δ := by
    refine ⟨coreRadius,by core_bound,Real.sqrt M,Real.sqrt_nonneg _,?_⟩
    intro t ht hn hr
    have outside : t∉range halfPeriod := by
      rintro ⟨c,rfl⟩
      by_cases eq : b=c
      · exact hn (eq ▸ rfl)
      · exact disjoint_left.mp (tip_balls_disjoint eq) ht (mem_ball_self (by norm_num))
    let d:=FlatHodge.euclideanRadius (halfPeriod b) t
    have dp : 0<d := (div_pos (dist_pos.mpr hn) shape_pos).trans_le (FlatHodge.euclideanRadius_compare (mem_ball.mp ht).le).1
    have wt:=torus_limit_weight ha hS hb (regular_of_not_half outside) (hv t outside)
    rw [base_near_half b ht hr] at wt
    have cj : (coneComponent (w t) j)^2≤flatNorm (w t) := (Finset.single_le_sum
      (f:=fun k => (coneComponent (w t) k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (components_square _)
    have pow : (d^2)^δ=(d^δ)^2 := by rw [←Real.rpow_natCast_mul dp.le,←Real.rpow_mul_natCast dp.le,mul_comm]
    have sq : |coneComponent (w t) j|^2≤(Real.sqrt M*d^δ)^2 := by
      rw [sq_abs,mul_pow,Real.sq_sqrt hm,←pow]; exact cj.trans wt
    simpa [torusComponent,Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dp.le _))).mp sq
  have ae : ∀ᵐ t ∂FlatHodge.flatVolume, t∉range halfPeriod := by
    letI := torus_volume_noAtoms
    rw [FlatHodge.flatVolume_eq_volume,ae_iff]
    convert (finite_range (halfPeriod : Tip → Torus)).measure_zero (μ:=volume) using 2
    ext t; simp only [mem_setOf_eq,not_not,mem_range]
  have hodd (j : Fin 4) : (fun t : Torus => torusComponent w j (-t)) =ᵐ[FlatHodge.flatVolume] fun t => -torusComponent w j t := by
    filter_upwards [ae] with t ht
    have e : coneComponent (-(w t)) j= -coneComponent (w t) j := by fin_cases j <;> simp [coneComponent]
    simp [torusComponent,odd t ht,e]
  have vanish:=FlatHodge.classical_flat_limit_zero (f:=torusComponent w) hδ hδ' hc hg hd he growth hodd
  intro t ht
  have zeros (j : Fin 4) : coneComponent (w t) j=0 :=
    Complex.ofReal_eq_zero.mp (show (coneComponent (w t) j:ℂ)=0 from vanish j ht)
  have val : flatNorm (w t)=0 := by rw [←components_square]; simp [zeros]
  by_contra h
  exact (flatNorm_positive h).ne' val

end Ricci5.Kummer.FibreWeight
