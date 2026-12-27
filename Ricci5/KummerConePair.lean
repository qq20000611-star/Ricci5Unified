import Ricci5.KummerConeBounds
import Ricci5.KummerConeDefinition
import Ricci5.KummerCoreLiftRead

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform two-point transport for a core test read in an actual cone
patch. The sign at the first point is fixed by the prescribed lift q.
The common weight is at most one since the cone radius is at least a. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem cone_transitions {ν s : ℝ} (lo : 0 < ν) (hs : 0 < s) :
    ∃ θ H : ℝ, 0 < θ ∧ 0 < H ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      ConeTransitions P p ν s θ H := by
  obtain ⟨t,M,ht,hm,control⟩ := cone_bounds
  obtain ⟨C,hc,rows⟩ := liftRow_bound
  refine ⟨min t (s/M),max (C*M) (M/s),lt_min ht (div_pos hs hm),
    (mul_pos hc hm).trans_le (le_max_left _ _),?_⟩
  intro P p b i a h hh one ad j x hx z hz _ close f eq k r q patch lower _ unit _ leadq base
  have hr := P.ha.trans_le lower
  have scale : 1 ≤ r/P.a := (one_le_div P.ha).mpr lower
  have pos := div_pos hr P.ha
  obtain ⟨w,D,G,nx,nz,atZ,dD,dG,bd,diff,move⟩ :=
    control hh one ad.2.1 hx scale unit leadq base
      (close.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  let y := chartParam b i f
  let W := (r/P.a)^(-(ν+2))
  have weight : ‖W‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos pos _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos scale (by linarith)
  have scaled (L : E →L[ℝ] ℝ) : ‖W • L‖ ≤ ‖L‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) weight
  have center : (p y).center = coord q := by unfold y; rw [patch]; rfl
  have near := close.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
  have mem : ‖coord q - coord ((r/P.a)⁻¹ • w)‖ ≤ s := by
    apply le_of_mul_le_mul_left _ hh
    apply move.trans
    apply (mul_le_mul_of_nonneg_left near.le hm.le).trans_eq
    rw [← mul_assoc,mul_div_cancel₀ _ hm.ne',mul_comm]
  have domx : CapHodgeScale.linear P.a (CenteredCap.location a x) ∈ affineDomain :=
    eq.symm ▸ f.property
  have domz : CapHodgeScale.linear P.a (CenteredCap.location a z) ∈ affineDomain := by
    obtain ⟨_,g,_,atg,_⟩ := core_center ad hz
    exact atg.symm ▸ g.property
  obtain ⟨bound,change⟩ := rows D G j
  refine ⟨y,coord q,coord ((r/P.a)⁻¹ • w),W • liftRow D j,W • liftRow G j,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [center]; exact mem_closedBall_self hs.le
  · rw [center,mem_closedBall,dist_comm,dist_eq_norm]; exact mem
  · exact (scaled _).trans (bound.trans ((mul_le_mul_of_nonneg_left bd hc.le).trans (le_max_left _ _)))
  · have sub : W • liftRow D j - W • liftRow G j = W • (liftRow D j - liftRow G j) := by
      apply ContinuousLinearMap.ext
      intro v
      exact (mul_sub W (liftRow D j v) (liftRow G j v)).symm
    rw [sub]
    apply (mul_le_mul_of_nonneg_left ((scaled _).trans change) hh.le).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left diff hc.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact move.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hs).mp (le_max_right _ _)) (norm_nonneg _))
  · intro u
    unfold y
    rw [rowWeight,one_mul,one_mul,patch]
    have read := core_lift_read (b:=b) hr nx base domx dD k q (ν+2) u j
    rw [inv_smul_smul₀ pos.ne'] at read
    exact ⟨read,core_lift_read hr nz atZ domz dG k q (ν+2) u j⟩

end Ricci5.Kummer.RealGeometry
