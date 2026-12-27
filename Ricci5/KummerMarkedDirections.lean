import Ricci5.KummerMarkedSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness of covectors of unit mass for moving quadratic forms.
Normalize their ordinary direction first. Positivity of the limiting form
then recovers the magnitude without a preassigned coordinate bound. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric

theorem extract_unit_covectors {q : ℕ → C2 → ℝ} {Q : C2 → ℝ}
    (hom : ∀ n (c : ℝ) w, q n (c • w)=c^2*q n w)
    (pos : ∀ v : C2, v≠0 → 0<Q v)
    (limit : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℕ → C2) (e : C2), Tendsto v atTop (𝓝 e) →
      Tendsto (fun n => q (φ n) (v n)) atTop (𝓝 (Q e)))
    {w : ℕ → C2} (unit : ∀ n,q n (w n)=1) :
    ∃ (φ : ℕ → ℕ) (v : C2), StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 v) ∧ Q v=1 ∧ v≠0 := by
  have nz (n : ℕ) : w n≠0 := by
    have zero : q n 0=0 := by simpa using hom n 0 (0:C2)
    intro h
    exact zero_ne_one (zero.symm.trans (h ▸ unit n))
  let dir (n : ℕ):=‖w n‖⁻¹ • w n
  have sphere_mem (n : ℕ) : dir n∈sphere (0:C2) 1 := by simp [dir,norm_smul,norm_ne_zero_iff.mpr (nz n)]
  obtain ⟨e,he,φ,hm,conv⟩:=(isCompact_sphere (0:C2) 1).tendsto_subseq sphere_mem
  have en : e≠0 := by rintro rfl; simp at he
  have density:=limit φ hm _ _ conv
  have mag : Tendsto (fun n => (Real.sqrt (q (φ n) (dir (φ n))))⁻¹) atTop (𝓝 (Real.sqrt (Q e))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp density).inv₀ (Real.sqrt_pos.mpr (pos e en)).ne'
  have back (n : ℕ) : (Real.sqrt (q n (dir n)))⁻¹ • dir n=w n := by
    dsimp only [dir]
    rw [hom,unit,mul_one,Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _)),inv_inv,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz n)),one_smul]
  let v:=(Real.sqrt (Q e))⁻¹ • e
  have val : Tendsto (w ∘ φ) atTop (𝓝 v) := (mag.smul conv).congr (fun n => back _)
  have hQ:=tendsto_nhds_unique (limit φ hm _ _ val) (tendsto_const_nhds.congr (fun n => (unit (φ n)).symm))
  exact ⟨φ,v,hm,val,hQ,smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (pos e en)).ne') en⟩

/-- A bound on the physical quadratic form gives a tail bound on the
coordinate values. Its proof allows the coordinate quadratic form to vary. -/
theorem bounded_covectors {q : ℕ → C2 → ℝ} {Q : C2 → ℝ}
    (hom : ∀ n (c : ℝ) w, q n (c • w)=c^2*q n w) (pos : ∀ v : C2, v≠0 → 0<Q v)
    (limit : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (v : ℕ → C2) (e : C2), Tendsto v atTop (𝓝 e) →
      Tendsto (fun n => q (φ n) (v n)) atTop (𝓝 (Q e)))
    {w : ℕ → C2} {M : ℝ} (bound : ∀ᶠ n in atTop,q n (w n)≤M) : ∃ R : ℝ, ∀ᶠ n in atTop, ‖w n‖≤R := by
  by_contra hb
  have pick (k : ℕ) : ∃ n≥k, (k:ℝ)<‖w n‖ := by
    by_contra! h
    exact hb ⟨k,eventually_atTop.mpr ⟨k,h⟩⟩
  choose N late large using pick
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono late tendsto_id
  have sizes : Tendsto (fun k => ‖w (N k)‖) atTop atTop :=
    tendsto_atTop_mono (fun k => (large k).le) tendsto_natCast_atTop_atTop
  let d k:=‖w (N k)‖⁻¹ • w (N k)
  have unit (k : ℕ) : d k∈sphere (0:C2) 1 := by
    have hn : 0<‖w (N k)‖ := lt_of_le_of_lt (Nat.cast_nonneg k) (large k)
    simp [d,norm_smul,hn.ne']
  obtain ⟨e,he,ψ,hm,conv⟩:=(isCompact_sphere (0:C2) 1).tendsto_subseq unit
  have nz : e≠0 := by rintro rfl; simp at he
  have t:=hN.comp hm.tendsto_atTop
  have hq:=limit (N ∘ ψ) t (d ∘ ψ) e conv
  have inv:=tendsto_inv_atTop_zero.comp (sizes.comp hm.tendsto_atTop)
  have top : Tendsto (fun k => ‖w (N (ψ k))‖⁻¹^2*M) atTop (𝓝 0) := by simpa using (inv.pow 2).mul_const M
  apply (pos e nz).not_ge
  apply le_of_tendsto_of_tendsto hq top
  filter_upwards [t.eventually bound] with k hk
  dsimp only [comp_apply,d]
  rw [hom]
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

end Ricci5.Kummer.Concentration
