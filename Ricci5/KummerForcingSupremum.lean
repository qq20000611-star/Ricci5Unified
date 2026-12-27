import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the ordinary supremum of a scalar source on every point of
the compact K3 from its full physical forcing norm. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem scalar_forcing_supremum {α : ℝ} (hα : 0<α) (hu : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ {g : Resolved → ℝ} {B : ℝ}, ScalarForcingBound P (-(1/4):ℝ) α g B →
        ∀ p, |g p|≤C*B/R^10 := by
  let δ : ℝ := -(1/4)
  obtain ⟨ε,d,C₀,C₁,he,hd,_,_,charts⟩ := uniform_scalar_schauder (δ:=δ) (by norm_num [δ]) (by norm_num [δ]) hα hu
  obtain ⟨r,hr,data⟩ := eighth_radius_data he
  let m := min 1 (d^(1-δ))
  have mp : 0<m := lt_min one_pos (Real.rpow_pos_of_pos hd _)
  refine ⟨r,1/(2*m),hr,by positivity,?_⟩
  intro R hR P ha hs g B bd p
  obtain ⟨_,small,a1,_,_,_⟩ := data R hR P ha hs
  obtain ⟨c,h,dh,h1,ok,⟨z,hz,pz⟩,_⟩ := charts P small p
  have hp := hd.trans_le dh
  have rwgt : m≤rowWeight δ h c := by
    cases c with
    | core b side p => exact min_le_left _ _
    | shell b side t p => exact min_le_left _ _
    | window t => exact (min_le_right _ _).trans (Real.rpow_le_rpow hd.le dh (by norm_num [δ] : 0≤1-δ))
  have f0 := (scalar_factors_bounded (δ:=δ) (by norm_num [δ]) a1 hp h1 ok).1
  have fac := scalarRowFactor_lower (δ:=δ) (by norm_num [δ]) a1 ok
  have eqn : P.a^(1-δ)=R^10 := by rw [ha,←Real.rpow_natCast R 8,←Real.rpow_mul hR.1.le]; norm_num [δ]
  rw [eqn] at fac
  have hit := (bd c h hp h1 ok).1 z (closedBall_subset_closedBall (by linarith : h/4≤h) hz) p pz
  have prod := (le_div_iff₀ (rowWeight_pos δ hp c)).mp hit
  rw [abs_mul,abs_mul,abs_of_nonneg f0,abs_of_pos (by norm_num : (0:ℝ)<2)] at prod
  have u := mul_le_mul fac rwgt mp.le f0
  have v := mul_le_mul_of_nonneg_right u (by positivity : 0≤2*|g p|)
  have bound : |g p| *(2*m*R^10)≤B := by linarith only [v,prod]
  have hr10 := pow_pos hR.1 10
  calc
    _ ≤ B/(2*m*R^10) := (le_div_iff₀ (mul_pos (mul_pos (by norm_num) mp) hr10)).mpr bound
    _ = _ := by ring

end Ricci5.Kummer.Variational
