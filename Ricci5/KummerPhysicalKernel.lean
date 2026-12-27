import Ricci5.KummerPhysicalUniformEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For a zero right-hand side the uniform estimate gives a trivial
kernel at each sufficiently small scale. This does not give existence. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
variable {D : Geometry} {u f : OneForm} {t ν M : ℝ}

theorem Represents.eq_zero {H : Energy} {p : Resolved} {T : C2 → SurfaceTangent p} {A : Mat}
    (h : Represents H T A) (onto : Surjective T) {w : R}
    (eval : ∀ v, w ⬝ᵥ coord v = (u p (T v)).re)
    (h0 : length H u p ≤ 0) : u p = 0 := by
  rw [h.length_eq onto eval] at h0
  have hw : w = 0 := by
    by_contra ne
    exact h0.not_gt (OneFormJetLimit.nonzero_norm
      (g:=fun _ : R => A) (p:=0) h.positive ne)
  have re (v : SurfaceTangent p) : (u p v).re = 0 := by
    obtain ⟨x,rfl⟩ := onto v
    rw [← eval,hw,zero_dotProduct]
  apply ContinuousLinearMap.ext
  intro v
  apply Complex.ext
  · exact re v
  · have hv := re (Complex.I • v)
    simpa using! hv

theorem Equations.eq_zero (h : Equations D u f) {w : OneForm} (b : atWeight D ν w 0) :
    w = 0 := by
  have zero (p : Resolved) : length D.energy w p ≤ 0 := by
    have pos := Real.rpow_pos_of_pos (fourth_pos D.scale.ha p) (ν/4)
    by_contra! hp
    exact (b p).not_gt (mul_pos pos hp)
  funext y
  obtain ⟨i,q,eq,hq⟩ := active_charts_cover D.scale.fit y
  cases i with
  | window z =>
    change y ∈ Ricci5.Kummer.exterior D.scale.S at hq
    obtain ⟨p,hp⟩ := Quotient.exists_rep (blowdown y)
    let x := Exterior.rep p
    have e : quotientPoint (wrap x) = blowdown y := by
      rw [show wrap x=p from Exterior.wrap_rep p]
      exact hp
    have reg : quotientPoint (wrap x) ∈ regular := e.symm ▸ exterior_regular D.scale.hS hq
    have ec := center_eq (wrap x) reg
    have ey := eq_of_regular_blowdown (ec.symm ▸ reg) (ec.trans e)
    clear eq
    subst y
    exact (h.exterior.metric x reg hq).eq_zero (window_surj _ _) (window_eval w _ reg) (zero _)
  | cap b i =>
    change chartParam b i q = y at eq
    subst y
    exact (h.cap.metric b i q).eq_zero (cap_surj b i q) (cap_eval w b i q) (zero _)

private theorem scale_zero (v : OneForm) : (0 : ℝ) • v = 0 := by
  funext p
  apply ContinuousLinearMap.ext
  intro z
  change (0 : ℝ) • (v p z) = (0:ℂ)
  exact zero_smul ℝ _

theorem source_zero (P : BackgroundScale) (ν α : ℝ) : SourceCharts P ν α 0 0 := by
  intro c r _ _ _ k
  have h : sourceValues P ν 0 c k = 0 := by
    have hz := physical_values_smul P (-(ν+2)) 0 0 c k
    rw [scale_zero,zero_smul] at hz
    exact hz
  rw [h]
  constructor
  · intro x _
    simp
  · intro x _ y _
    simp

theorem kernel_zero {family : Set Geometry} {α : ℝ} (lo : 0<ν) (hi : ν<2)
    (models : MetricLimits family) (est : LocalEstimates family ν α) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 := by
  obtain ⟨ε,C,he,_,estimate⟩ := uniform_weighted_sup lo hi models est
  refine ⟨ε,he,?_⟩
  intro D mem small u eqn smooth bounded
  have source : atWeight D (ν+2) 0 0 := by
    intro p
    have zero := eqn.size_smul (ν:=ν+2) (le_refl 0) u p
    rw [scale_zero,zero_mul] at zero
    exact zero.le
  have h := estimate D mem small u 0 0 ⟨eqn,smooth,bounded,le_rfl,source,source_zero D.scale ν α⟩
  rw [mul_zero] at h
  exact eqn.eq_zero h

end Physical
end Ricci5.Kummer.Concentration
