import Ricci5.KummerNonlinearWedge
import Ricci5.PeriodMatrixInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The nonlinear matrix inverse is defined on one neighborhood covering
every point of every sufficiently small member of the actual Kummer family.
The exceptional-period direction can vary arbitrarily in this estimate. -/
noncomputable section
open Set Metric Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.Gram.Nonlinear
open PeriodFrame CapVolume

private theorem coord_le {p : Period} (hp : 0<magnitude p) (i : Fin 3) : |unitCoord p i|≤1 := by
  have hn : (unitCoord p i)^2≤1 := by
    have h : (∑ j : Fin 3, (unitCoord p j)^2)=1 := by rw [Fin.sum_univ_three]; exact unit_sq hp
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (unitCoord p j)) (Finset.mem_univ i)).trans_eq h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def deviation (d : ℝ) (p : Period) : Mat := normalized (raw d p)-1

theorem deviation_symm (d : ℝ) (p : Period) : (deviation d p).IsSymm := by
  simp [Matrix.IsSymm,deviation,normalized,Matrix.transpose_smul,Matrix.transpose_sub,raw_transpose]

private def modulus (d : ℝ) := 3*(|d^(-(1/3):ℝ)-1|+|d^(-(1/3):ℝ)| * |d-1|)

private theorem deviation_le (d : ℝ) {p : Period} (hp : 0<magnitude p) : ‖deviation d p‖≤modulus d := by
  apply Ricci5.PeriodMoments.norm_le_three_of_entries (by positivity)
  intro i j
  let a := d^(-(1/3):ℝ)
  let e := if i=j then (1:ℝ) else 0
  have ed : |e|≤1 := by by_cases h : i=j <;> simp [e,h]
  have eq : deviation d p i j=(a-1)*e+a*(d-1)*unitCoord p i*unitCoord p j := by
    simp only [deviation,Matrix.sub_apply,Matrix.one_apply,normalized,raw_det _ hp,
      Matrix.smul_apply,smul_eq_mul,raw,a,e]
    ring
  rw [eq]
  calc
    _ ≤ |(a-1)*e|+|a*(d-1)*unitCoord p i*unitCoord p j| := abs_add_le .. 
    _ ≤ |a-1| * 1+(|a| * |d-1|)*1*1 := by
      simp only [abs_mul]
      gcongr <;> first | exact ed | apply coord_le hp
    _ = _ := by simp [a]

private theorem modulus_at_one : Tendsto modulus (𝓝 1) (𝓝 0) := by
  have hd := Real.continuousAt_rpow_const (1:ℝ) (-(1/3):ℝ) (Or.inl one_ne_zero)
  have h : ContinuousAt modulus 1 :=
    continuousAt_const.mul ((hd.sub continuousAt_const).abs.add (hd.abs.mul (continuousAt_id.sub continuousAt_const).abs))
  simpa [modulus] using h.tendsto

private theorem uniform_density {P : BackgroundScale} {R : ℝ} (hR : 0<R)
    (ha : P.a=R^8) (hS : P.S=R^2) (y : Resolved) :
    |P.relativeDensity y-1|≤(cutoffDerivativeBound/2)*R^28 := by
  have h := P.uniform_relativeDensity y
  rw [ha,hS] at h
  convert h using 1
  field_simp [hR.ne']

theorem uniform_deviation {b : ℝ} (hb : 0<b) : ∃ r>0, ∀ R∈Ioo (0:ℝ) r,
    ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 → ∀ (p : Period), 0<magnitude p →
    ∀ y : Resolved, ‖deviation (P.relativeDensity y) p‖<b := by
  obtain ⟨d,hd,hsmall⟩ := Metric.tendsto_nhds_nhds.mp modulus_at_one b hb
  have hc : Continuous (fun R : ℝ => (cutoffDerivativeBound/2)*R^28) :=
    continuous_const.mul (continuous_id.pow _)
  obtain ⟨r,hr,hgood⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd) :
      ∀ᶠ R : ℝ in 𝓝 0, (cutoffDerivativeBound/2)*R^28<d)
  refine ⟨r,hr,fun R hR P ha hS p hp y => ?_⟩
  have small := hgood (a:=R) (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs,abs_of_pos hR.1] using hR.2))
  have near : dist (P.relativeDensity y) 1<d := (uniform_density hR.1 ha hS y).trans_lt small
  have close := hsmall near
  rw [Real.dist_eq,sub_zero] at close
  exact (deviation_le _ hp).trans_lt ((le_abs_self _).trans_lt close)

/-- The constant cohomological normalization and all sixteen pointwise
densities approach one jointly and uniformly in the period direction. -/
theorem uniform_ratio_deviation {b : ℝ} (hb : 0<b) : ∃ r>0, ∀ R∈Ioo (0:ℝ) r,
    ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 → ∀ (p : Period), 0<magnitude p →
    ∀ y : Resolved, ‖deviation (P.relativeDensity y/mean P) p‖<b := by
  let f (v : ℝ×ℝ) := v.2/(1-8*Real.pi^2*v.1^32)
  have hf : ContinuousAt f (0,1) := continuous_snd.continuousAt.div
    (continuous_const.sub (continuous_const.mul (continuous_fst.pow 32))).continuousAt (by norm_num)
  have h1 : f (0,1)=1 := by norm_num [f]
  have lim : Tendsto (fun v => modulus (f v)) (𝓝 ((0,1):ℝ×ℝ)) (𝓝 0) :=
    modulus_at_one.comp (by simpa only [h1] using hf.tendsto)
  obtain ⟨d,hd,hclose⟩ := Metric.tendsto_nhds_nhds.mp lim b hb
  have c : Continuous (fun R : ℝ => (cutoffDerivativeBound/2)*R^28) :=
    continuous_const.mul (continuous_id.pow _)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.eventually_lt continuousAt_const (by simpa using hd) :
      ∀ᶠ R : ℝ in 𝓝 0, (cutoffDerivativeBound/2)*R^28<d)
  refine ⟨min r d,lt_min hr hd,fun R hR P ha hS p hp y => ?_⟩
  have pos : |R|=R := abs_of_pos hR.1
  have hD := (uniform_density hR.1 ha hS y).trans_lt
    (small (a:=R) (by rw [mem_ball_zero_iff,Real.norm_eq_abs,pos]; exact lt_of_lt_of_le hR.2 (min_le_left ..)))
  have close := hclose (x:=(R,P.relativeDensity y)) (by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa [Real.dist_eq,pos] using lt_of_lt_of_le hR.2 (min_le_right r d),hD⟩)
  have eqmean : mean P=1-8*Real.pi^2*R^32 := by rw [mean,ha]; ring
  rw [Real.dist_eq,sub_zero] at close
  rw [eqmean]
  exact (deviation_le _ hp).trans_lt ((le_abs_self _).trans_lt close)

theorem solve_on_resolution :
    ∃ r b : ℝ, 0<r ∧ 0<b ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
    ∀ p : Period, 0<magnitude p → ∀ (y : Resolved) (B : Mat), ‖B‖<b →
      let Q := normalized (raw (P.relativeDensity y) p)
      let A := selfDualCorrection (Q-1) B
      A.IsSymm ∧ A.trace=0 ∧ tracefree ((1+A)*Q*(1+A).transpose-B*B.transpose)=0 := by
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp full_wedge
  obtain ⟨r,hr,hd⟩ := uniform_deviation hb
  refine ⟨r,b,hr,hb,fun R hR P ha hS p hp y B hB => ?_⟩
  let D := deviation (P.relativeDensity y) p
  have hD : ‖D‖<b := hd R hR P ha hS p hp y
  have inside : (D,B)∈ball (0:Pair) b := mem_ball_zero_iff.mpr ((max_lt_iff).mpr ⟨hD,hB⟩)
  have e : 1+D=normalized (raw (P.relativeDensity y) p) := by dsimp [D,deviation]; abel
  have verified := h inside (deviation_symm ..)
  dsimp only at verified
  rw [e] at verified
  exact verified

end Ricci5.Kummer.Forms.Gram.Nonlinear
