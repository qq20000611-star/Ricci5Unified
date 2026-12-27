import Ricci5.KummerCoreArithmetic
import Ricci5.KummerCapCoercive
import Ricci5.KummerBackgroundEstimate
import Ricci5.KummerRadialSources

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the real component bounds on closed core cubes from the
physical weighted supremum. At the interface the radial cutoff is still
one and its derivative vanishes, so the exact core formula extends there. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Concentration Concentration.Physical
open Concentration.Physical.CutMetric Schauder

private theorem core_dual_bound {P : BackgroundScale} {u : OneForm} {ν B : ℝ}
    (lo : 0 < ν) (hu : Bounded P (-(ν+2)) (B^2) u) (b : Tip) (i : Bool) {z : C2}
    (hc : P.a^2 * radiusSq z ≤ P.S) :
    HodgeOverlap.affineDualSquare 1 z (capNormal P.a (-(ν+2)) u b i z) ≤ B^2 := by
  have rad : radiusSq (CapHodgeScale.linear P.a z) ≤ P.S := by
    rw [CapHodgeScale.linear_apply,CapScale.dilate_radius]
    exact hc
  have mem : CapHodgeScale.linear P.a z ∈ affineDomain := by
    have fit := P.fit
    exact rad.trans_lt (by linarith [core_sq_pos,core_sq_le])
  let f : affineDomain := ⟨CapHodgeScale.linear P.a z,mem⟩
  have hq : capQ P.a P.S f.val = P.a^2 * EHMaximum.Q 1 z := by
    rw [← CapHodgeScale.q_dilate P.ha]
    change capQ P.a P.S f.val = EHMaximum.Q P.a f.val
    have cut : Radial.cutoff (radiusSq f.val/P.S) = 1 :=
      Radial.cutoff_inner ((div_le_one P.hS).mpr rad)
    simp only [capQ,Radial.momentum,cut,mul_one,EHMaximum.Q,radiusSq_square,fibreSquare,add_comm]
  have hd : capD P.a P.S f.val = 1 := RadialHodge.density_one_inner P.hS rad
  let w := representative u (.cap b i) f.val
  have dual : dualSquare P (chartParam b i f) (u _) =
      capDual (capQ P.a P.S f.val) (capD P.a P.S f.val) f.val w :=
    (dual_in_frame P ((ChartIndex.cap b i).atParam f) (mem_univ _) (u _)).trans
      (congrArg (capDual _ _ f.val) (representative_at u (.cap b i) f).symm)
  let δ := -(ν+2)
  have mass_bound := hu (chartParam b i f)
  rw [mass,dual,hq,hd,fourth_core b i f z rfl] at mass_bound
  have pos := add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg z)
  have power : (1+fibreSquare z)^(δ/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (fibreSquare_nonneg z))
      (by unfold δ; linarith)
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg B) power)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos pos (δ/2))).mp
  rw [← unit_dual,capNormal,capDual_smul,CapHodgeScale.pull,capDual_dilate P.ha
    (EHMaximum.Q_pos one_pos z),cancel_weight P.ha pos]
  exact mass_bound

theorem uniform_core_components {ν : ℝ} (lo : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {u : OneForm} {B h : ℝ}
      {b : Tip} {i : Bool} {p : C2}, 0 ≤ B → atWeight (geometry P) (ν+2) u B →
      0 < h → h ≤ 1 → Admissible P h (.core b i p) →
      ∀ (j : I) (x : E), x ∈ closedBall (0:E) h → |coreReal P (-(ν+2)) b i p u j x| ≤ C*B := by
  obtain ⟨K,hK,coerce⟩ := uniform_cap_coercive
  refine ⟨Real.sqrt K,Real.sqrt_pos.mpr hK,?_⟩
  intro P u B h b i p hB hu _ _ ad j x hx
  have bound := core_dual_bound lo ((weight_iff P (ν+2) u hB).mp hu) b i (ad.2.2 x hx)
  have sq : sumSquares (coreReal P (-(ν+2)) b i p u) x ≤ K * B^2 := by
    rw [coreReal_square]
    exact (coerce ad.2.1 x hx _).trans (mul_le_mul_of_nonneg_left bound hK.le)
  simpa only [Real.sqrt_mul hK.le,Real.sqrt_sq hB] using coordinate_bound sq j

end Ricci5.Kummer.RealGeometry
