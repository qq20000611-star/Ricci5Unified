import Ricci5.KummerProfileLimits
import Ricci5.KummerShellMatrixProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The intermediate rescalings converge locally in C³ on the entire
punctured cover. The parameter r²/S may diverge. Compactness of each
test set away from the vertex supplies its own upper cutoff. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
local notation "D" => partialDeriv
local notation "ω" => (⊤ : ℕ∞)


theorem radius_ceiling (K : Set E) (hk : IsCompact K) (sub : K ⊆ punctured) :
    ∃ M : ℝ, 0<M ∧ ∀ x∈K, 0<flatNorm (coord.symm x) ∧ 2<M*flatNorm (coord.symm x) := by
  have pos (x : E) (hx : x∈K) : 0<flatNorm (coord.symm x) :=
    flatNorm_positive ((map_ne_zero_iff coord.symm coord.symm.injective).mpr (sub hx))
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun x hx => (h ▸ hx : x ∈ (∅ : Set E)).elim⟩
  obtain ⟨v,hv,mn⟩ := hk.exists_isMinOn h
    (flatNorm_continuous.comp coord.symm.continuous).continuousOn
  have pv := pos v hv
  let M := 3/flatNorm (coord.symm v)
  have pM : 0<M := by unfold M; positivity
  refine ⟨M,pM,fun x hx => ⟨pos x hx,?_⟩⟩
  have base : M*flatNorm (coord.symm v)=3 := div_mul_cancel₀ _ pv.ne'
  exact (show (2:ℝ)<M*flatNorm (coord.symm v) by rw [base]; norm_num).trans_le
    (mul_le_mul_of_nonneg_left (mn hx) pM.le)

theorem cone_limit (P : ℕ → BackgroundScale) (b : Tip) {r : ℕ → ℝ} (hr : ∀ n, 0<r n)
    (ratio : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0)) :
    CompactC3 punctured (zoom r (fun n => (geometry (P n)).cone b)) (FlatCone.flatMetric 1) := by
  intro K hk sub
  obtain ⟨M,hM,H⟩ := radius_ceiling K hk sub
  let J : Set Variables := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) M) ×ˢ K
  have hj : IsCompact J := (isCompact_Icc.prod isCompact_Icc).prod hk
  let t (n : ℕ) := ((P n).a/r n)^4
  have small : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 4≠0)] using! ratio.pow 4
  refine compact_profile (F:=excessMatrix) small hj
    (fun z hz => excessMatrix_smooth hz.1.1.1 (H _ hz.2).1) ?_
  filter_upwards [small.eventually_lt_const one_pos] with n hn
  intro x hx
  let s := min ((r n)^2/(P n).S) M
  have ns : 0≤s := le_min (div_nonneg (sq_nonneg _) (P n).hS.le) hM.le
  refine ⟨(t n,s),⟨⟨⟨by unfold t; positivity,hn.le⟩,ns,min_le_right _ _⟩,hx⟩,?_⟩
  have cont := (flatNorm_continuous.comp coord.symm.continuous).tendsto x
  filter_upwards [cont.eventually_const_lt (H x hx).1,
    (cont.const_mul M).eventually_const_lt (H x hx).2] with y hy more
  simp only [zoom,Dilation.metric,Dilation.coord,zero_add,FlatCone.flatMetric,one_smul]
  exact annulus_factor (P n) (hr n) hy more

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
