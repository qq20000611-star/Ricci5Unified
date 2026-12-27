import Ricci5.CoupledDirichletRows
import Mathlib.Data.Real.Sqrt

/-! A common positive time for every component of a finite Dirichlet
system, assuming only small high-order row sums at time zero. -/
noncomputable section
open Filter Set Topology Metric
open scoped NNReal BigOperators
namespace Ricci5.Parabolic

theorem exists_short_row_bounds {ι : Type*} [Fintype ι] {T₀ : ℝ} (hT₀ : 0<T₀)
    (c d : ι → ι → ℝ≥0) (K : ℝ≥0) (hk : K<1) (hi : ∀ i, ∑ j, (c i j : ℝ)≤K) :
    ∃ T : ℝ, 0<T ∧ T≤T₀ ∧ T≤1 ∧ ∃ q : ℝ≥0, q<1 ∧
      ∀ i, (∑ j : ι, ((c i j : ℝ)*(1+T)+(d i j : ℝ)*(2*Real.sqrt T)))≤q := by
  let q : ℝ≥0 := (K+1)/2
  have hK : (K:ℝ)<1 := hk
  have hq : (q:ℝ)=((K:ℝ)+1)/2 := by simp [q]
  have dq : (K:ℝ)<q := by rw [hq]; linarith
  have qone : (q:ℝ)<1 := by rw [hq]; linarith
  let rows (i : ι) (t : ℝ) := ∑ j : ι, ((c i j : ℝ)*(1+t)+(d i j : ℝ)*(2*Real.sqrt t))
  have each (i : ι) : ∀ᶠ t : ℝ in 𝓝 0, rows i t<q := by
    have hc : ContinuousAt (rows i) 0 := by unfold rows; fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa [rows] using (hi i).trans_lt dq)
  have allrows := Filter.eventually_all.mpr each
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp allrows
  let T := min T₀ (min 1 (ε/2))
  have pT : 0<T := lt_min hT₀ (lt_min zero_lt_one (half_pos hε))
  have tε : T<ε := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  refine ⟨T,pT,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),q,qone,fun i => ?_⟩
  exact (he (by simpa [Real.dist_eq,abs_of_pos pT] using tε) i).le

end Ricci5.Parabolic
