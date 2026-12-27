import Ricci5.KummerPhysicalLocalInputs

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, the uniform weighted supremum estimate for the rough
one-form equation, conditional on metric limits and interior bounds.
Both constants are chosen before the metric and the source. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
variable {family : Set Geometry} {ν α : ℝ} {D : ℕ → Geometry}
  {u f : ℕ → OneForm} {e : ℕ → ℝ} {y : ℕ → Resolved}

theorem no_bad_sequence (lo : 0<ν) (hi : ν<2) (models : MetricLimits family)
    (est : LocalEstimates family ν α) (mem : ∀ n, D n ∈ family)
    (shr : Shrinking D) (lim : Tendsto e atTop (𝓝 0)) (le : ∀ n, e n ≤ 1)
    (data : ∀ n, Problem (D n) ν α (u n) (f n) (e n))
    (bound : ∀ n, atWeight (D n) ν (u n) 1)
    (peak : ∀ n, 1/2 ≤ size (D n).scale ν (D n).energy (u n) (y n)) : False := by
  obtain ⟨φ,hm,c,d,C,L⟩ := models D mem shr
  have B := est (D ∘ φ) (fun n => mem (φ n)) (shr.subseq hm) c d C L (u ∘ φ) (f ∘ φ)
    (fun n => (data (φ n)).enlarge (le (φ n))) (fun n => bound (φ n))
  have N : Normalized (fun n => (D n).scale) ν (fun n => (D n).energy) u f 1 e :=
    ⟨lo,hi,shr.cap,shr.cut,shr.ratio,Eventually.of_forall bound,
      Eventually.of_forall (fun n => (data n).source),lim⟩
  refine no_persistent_peak (y:=y ∘ φ) (g:=fun n => (D (φ n)).cap)
    (m:=fun n => (D (φ n)).cone) (G:=fun n => (D (φ n)).flat)
    (ε:=1/2) (c:=c) (d:=d) (C:=C) (N.subseq hm) ?_ ?_ ?_ (by norm_num)
    (Eventually.of_forall fun n => peak (φ n))
  · exact ⟨L.cap_pos,fun n => (data (φ n)).equation.cap,L.cap,B.cap⟩
  · exact ⟨L.cone_pos,fun n => (data (φ n)).equation.cone,fun b ψ h r hr hr' ha =>
      ⟨L.cone b ψ h r hr hr' ha,B.cone b ψ h r hr hr' ha⟩⟩
  · exact ⟨L.flat_pos,fun n => (data (φ n)).equation.exterior,L.flat,B.flat⟩

theorem forcing_gap (lo : 0<ν) (hi : ν<2) (models : MetricLimits family)
    (est : LocalEstimates family ν α) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u f : OneForm,
      Problem D ν α u f ε → atWeight D ν u 1 →
      ∀ y, size D.scale ν D.energy u y < 1/2 := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have le (n : ℕ) : e n ≤ 1 := by
    exact div_le_self zero_le_one (by simp)
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D mem small u f data bound y peak using fun n => bad (e n) (pos n)
  have shr : Shrinking D := by
    refine ⟨squeeze_zero (fun n => (D n).scale.ha.le) (fun n => (small n).1.le) lim,
      squeeze_zero (fun n => (D n).scale.hS.le) (fun n => (small n).2.1.le) lim,?_⟩
    exact squeeze_zero (fun n => div_nonneg (sq_nonneg _) (D n).scale.hS.le)
      (fun n => (small n).2.2.le) lim
  exact no_bad_sequence (y:=y) lo hi models est mem shr lim le data bound peak

theorem uniform_weighted_sup (lo : 0<ν) (hi : ν<2) (models : MetricLimits family)
    (est : LocalEstimates family ν α) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) := by
  obtain ⟨ε,he,gap⟩ := forcing_gap lo hi models est
  refine ⟨ε,ε⁻¹,he,inv_pos.mpr he,?_⟩
  intro D mem small u f F data p
  by_contra! hp
  obtain ⟨v,w,H,b,y,hy⟩ := data.normalize he hp
  exact (gap D mem small v w H b y).not_ge hy

end Physical
end Ricci5.Kummer.Concentration
