import Ricci5.CapShellComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Compare only on the fixed annulus 2 < r/a ≤ 3. The true volume Jacobian is
absorbed in the material field. The chart may discard null angular seams. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator NNReal ENNReal
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments Ricci5.PeriodMoments.QuaternionFrame

theorem materialMode_rescale {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (i : Fin 3) :
    Real.sqrt a • materialMode a i (a*s) = materialMode 1 i s := by
  unfold materialMode
  rw [smul_smul,← mul_assoc,← Real.sqrt_mul ha.le]
  have e : a*(Real.pi^2*(a*s)^3/a^4) = Real.pi^2*s^3/1^4 := by field_simp [ha.ne']
  have er : a/(a*s) = 1/s := by field_simp [ha.ne',hs.ne']
  rw [e,er]

def unitRadialMeasure : Measure ℝ := volume.restrict (Ioc 2 3)

instance : IsProbabilityMeasure unitRadialMeasure :=
  isProbabilityMeasure_iff.mpr (by norm_num [unitRadialMeasure,Real.volume_Ioc])

private theorem unitField_memLp (i : Fin 3) : MemLp (materialMode 1 i) 2 unitRadialMeasure := by
  have hm := materialMode_memLp (by norm_num : (0:ℝ) < 1) (.one 1) i
  have hsub : Ioc (2:ℝ) 3 ⊆ Ioi 1 := fun x hx => by change 1 < x; linarith [hx.1]
  have hle : unitRadialMeasure ≤ volume.restrict (Ioi (1:ℝ)) := Measure.restrict_mono hsub le_rfl
  simpa only [RadialCutoff.one,one_smul] using hm.mono_measure hle

def unitRadialField (i : Fin 3) : Lp Columns 2 unitRadialMeasure := (unitField_memLp i).toLp _

theorem unitRadialField_inner (i j : Fin 3) :
    ⟪unitRadialField i,unitRadialField j⟫_ℝ = if i=j then shellMass else 0 := by
  rw [L2.inner_def]
  have eq : (fun r => ⟪unitRadialField i r,unitRadialField j r⟫_ℝ) =ᵐ[unitRadialMeasure]
      fun r => if i=j then radialEnergy 1 r else 0 := by
    filter_upwards [(unitField_memLp i).coeFn_toLp,(unitField_memLp j).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (2:ℝ)) (b := 3))]
      with r hi hj hr
    change unitRadialField i r = materialMode 1 i r at hi
    change unitRadialField j r = materialMode 1 j r at hj
    rw [hi,hj,materialMode_inner (by norm_num : (0:ℝ)<1) (by linarith [hr.1])]
  rw [integral_congr_ae eq]
  by_cases h : i=j
  · simp only [if_pos h]
    change ∫ r in Ioc (2:ℝ) 3, radialEnergy 1 r = shellMass
    rw [← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3)]
    simpa using shell_integral (by norm_num : (0:ℝ)<1)
  · simp [h]

abbrev unitShellMeasure {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) := unitRadialMeasure.prod ν

def unitShellField {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (i : Fin 3) : Lp Columns 2 (unitShellMeasure ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (μ := unitRadialMeasure) (ν := ν))
    (unitRadialField i)

theorem unitShellField_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (i : Fin 3) : ∀ᵐ y ∂unitShellMeasure ν, unitShellField ν i y = materialMode 1 i y.1 := by
  have hf := measurePreserving_fst (μ := unitRadialMeasure) (ν := ν)
  have hr : ∀ᵐ r ∂unitRadialMeasure, unitRadialField i r = materialMode 1 i r :=
    (unitField_memLp i).coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving (unitRadialField i) hf).trans (hf.quasiMeasurePreserving.ae hr)

theorem unitShellField_matrix {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    pairingMatrix (unitShellField ν) (unitShellField ν) = shellMass • (1 : PeriodMatrix) := by
  ext i j
  change ⟪unitShellField ν i,unitShellField ν j⟫_ℝ = _
  unfold unitShellField
  rw [LinearIsometry.inner_map_map,unitRadialField_inner]
  by_cases h : i=j <;> simp [h]
end Ricci5.EguchiHanson.PeriodForm

namespace Ricci5.PeriodMoments
variable {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]

structure MeasuredShell (ν : Measure D) (μ : Measure X) (S : Set X) where
  coord : D → X
  measurable : Measurable coord
  density : D → ℝ≥0
  measurable_density : Measurable density
  volume : μ.restrict S = Measure.map coord (ν.withDensity (fun x => (density x : ℝ≥0∞)))

namespace MeasuredShell
variable {ν : Measure D} {μ : Measure X} {S : Set X} (A : MeasuredShell ν μ S)
  {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def PullsBack (T : D → H →ₗᵢ[ℝ] E) (q : Lp E 2 μ) (u : Lp H 2 ν) : Prop :=
  ∀ᵐ y ∂ν, Real.sqrt (A.density y) • q (A.coord y) = T y (u y)

theorem inner_pullback (hS : MeasurableSet S) (T : D → H →ₗᵢ[ℝ] E) (q w : Lp E 2 μ)
    (u v : Lp H 2 ν) (hq : A.PullsBack T q u) (hw : A.PullsBack T w v) :
    ⟪localize hS q,localize hS w⟫_ℝ = ⟪u,v⟫_ℝ := by
  have hg := (L2.integrable_inner (𝕜 := ℝ) q w).aestronglyMeasurable.restrict (s := S)
  rw [A.volume] at hg
  rw [localize_inner,L2.inner_def,A.volume,integral_map A.measurable.aemeasurable hg,
    integral_withDensity_eq_integral_smul A.measurable_density]
  apply integral_congr_ae
  filter_upwards [hq,hw] with y hy hz
  change (A.density y : ℝ)*⟪q (A.coord y),w (A.coord y)⟫_ℝ = ⟪u y,v y⟫_ℝ
  rw [← (T y).inner_map_map,← hy,← hz,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq,Real.sq_sqrt (A.density y).coe_nonneg]

theorem synthesis_norm_sq (hS : MeasurableSet S) (T : D → H →ₗᵢ[ℝ] E)
    (q : Fin 3 → Lp E 2 μ) (p : Fin 3 → Lp H 2 ν) (hp : ∀ i, A.PullsBack T (q i) (p i))
    (v : Coeff) : ‖synthesize (fun i => localize hS (q i)) v‖^2 = ‖synthesize p v‖^2 := by
  have hm : pairingMatrix (fun i => localize hS (q i)) (fun i => localize hS (q i)) = pairingMatrix p p := by
    ext i j
    exact A.inner_pullback hS T _ _ _ _ (hp i) (hp j)
  rw [← real_inner_self_eq_norm_sq,← synthesize_pairing,hm,synthesize_pairing,real_inner_self_eq_norm_sq]
end MeasuredShell

theorem l2_error_on_probability {ν : Measure D} [IsProbabilityMeasure ν]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q u : Lp H 2 ν) {δ : ℝ} (hd : 0 ≤ δ) (herr : ∀ᵐ y ∂ν, ‖q y-u y‖ ≤ δ) :
    ‖q-u‖ ≤ δ := by
  have hsq : ‖q-u‖^2 ≤ δ^2 := calc
    _ = ∫ y, ⟪(q-u) y,(q-u) y⟫_ℝ ∂ν := by rw [← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ _, δ^2 ∂ν := by
      apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (q-u) (q-u)) (integrable_const _)
      filter_upwards [herr,Lp.coeFn_sub q u] with y hy he
      rw [real_inner_self_eq_norm_sq,he,Pi.sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    _ = _ := by simp
  nlinarith [norm_nonneg (q-u)]
end Ricci5.PeriodMoments

namespace Ricci5.Kummer.DiagonalFields
open PeriodMoments PeriodMoments.QuaternionFrame EguchiHanson.PeriodForm
variable {X H E : Type*} [MeasurableSpace X] {μ : Measure X} {C : CapOrbit μ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : DiagonalFields C H E)

/-- Uniform convergence of the three rescaled material test fields on a fixed annulus
suffices. Only a chart of that annulus and its Jacobian are used. -/
theorem global_inverse_from_chart {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {S : Set X} (hS : MeasurableSet S)
    (A : MeasuredShell (unitShellMeasure ν) (μ.restrict C.prototype) S)
    (T : ℝ × Y → Columns →ₗᵢ[ℝ] H) (p : Fin 3 → Lp Columns 2 (unitShellMeasure ν))
    (hp : ∀ i, A.PullsBack T (P.localTest i) (p i))
    (err : ∀ i, ∀ᵐ y ∂unitShellMeasure ν, ‖p i y-unitShellField ν i y‖ ≤ Real.sqrt shellMass/6)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ.restrict C.prototype] χ) (hone : ∀ x ∈ S, χ x=1)
    (hm : ∀ i, ⇑(P.localInsert i) =ᵐ[μ.restrict C.prototype] fun x => χ x • P.localTest i x) :
    (pairingMatrix P.test P.insert).det ≠ 0 ∧ ‖(pairingMatrix P.test P.insert)⁻¹‖ ≤ 12/(16*shellMass) := by
  have hnorm (i : Fin 3) := l2_error_on_probability (p i) (unitShellField ν i)
    (by positivity : 0 ≤ Real.sqrt shellMass/6) (err i)
  have hc (v : Coeff) := close_core_lower p _ shellMass_pos (unitShellField_matrix ν) hnorm v
  have hlow (v : Coeff) : shellMass/4*‖v‖^2 ≤ v ⬝ᵥ (pairingMatrix P.localTest P.localInsert).mulVec v := by
    have h := hc v
    rw [← A.synthesis_norm_sq hS T _ _ hp v] at h
    exact h.trans (core_energy_le hS _ _ hn hone hm v)
  obtain ⟨hd,hb⟩ := inverse_of_coercive _ (div_pos shellMass_pos (by norm_num : (0:ℝ)<4)) hlow
  obtain ⟨hg,hk⟩ := P.global_inverse hd hb
  exact ⟨hg, hk.trans (le_of_eq (by ring))⟩
end Ricci5.Kummer.DiagonalFields
