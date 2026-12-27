import Ricci5.KummerB2Peaks

/-! # A uniform positive gap for the normalized right hand side -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical ChartCompactness
open FlatHodge hiding OneForm
open FlatCone.Blowup MetricBounds
variable [shape : FlatShape] {A : Atlas Ω ι V}

namespace PhysicalAtlas
variable {H : PhysicalAtlas A} {τ : ℕ → Ω} {v : ℕ → V} {y : ℕ → Resolved} {e : ℕ → ℝ}

theorem values {σ : Λ → Ω} {b : Λ → V} (m : 0 ≤ M)
    (h : ∀ l, H.weighted (σ l) δ (b l) M) :
    Values A.R (A.fields δ σ b) := by
  intro j r hr
  obtain ⟨C,c,B⟩ := H.compare δ r hr
  refine ⟨C*M,mul_nonneg c m,?_⟩
  intro t x hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (((B _ _ _ x hx).1).trans
    (mul_le_mul_of_nonneg_left (h t.1 _) c))

theorem source (H : PhysicalAtlas A) (δ : ℝ) :
    ∃ C ≥ 0, ∀ w v M, A.Test δ w v M → H.weighted w δ v (C*M) := by
  obtain ⟨C,c,B⟩ := H.compare δ (A.R/2) ⟨half_pos A.pos,half_lt_self A.pos⟩
  refine ⟨C,c,?_⟩
  intro w v M h y
  obtain ⟨i,rfl⟩ := H.cover w y
  have p := mem_closedBall_self (x := (0:X)) (half_pos A.pos).le
  exact (B w i v _ p).2.trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg h.nn).mpr fun j => by
      rw [Real.norm_eq_abs]; exact (h.bound j).value i 0 p) c)

theorem Models.gap (h : H.Models) (lo : 0<ν) (hi : ν<2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, H.a w < ε → ∀ v, A.Test (ν+2) w (A.op w v) ε →
      H.weighted w ν v 1 → ∀ y, H.weight w ν v y < 1/2 := by
  by_contra! bad
  let b (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have le (n : ℕ) : b n ≤ 1 := div_le_self zero_le_one (by simp)
  have lim : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose τ small u data bound z peak using fun n => bad (b n) (pos n)
  have shr := h.cutoff τ (squeeze_zero (fun n => (H.geom (τ n)).scale.ha.le)
    (fun n => (small n).le) lim)
  obtain ⟨C,_,B⟩ := H.source (ν+2)
  have normalized : H.Normal τ ν u (fun n => C*b n) :=
    ⟨lo,hi,shr.cap,shr.cut,shr.ratio,Eventually.of_forall bound,
      Eventually.of_forall fun n => B _ _ _ (data n),by simpa using lim.const_mul C⟩
  exact h.no_peak normalized (Atlas.compactness (fun n => (data n).mono (le n))
    (values zero_le_one bound)) peak

def Estimate (H : PhysicalAtlas A) (ν ε C : ℝ) :=
  ∀ w, H.a w < ε → ∀ v M, A.Test (ν+2) w (A.op w v) M → H.weighted w ν v (C*M)

theorem Models.estimate (h : H.Models) (lo : 0<ν) (hi : ν<2) :
    ∃ ε C, 0 < ε ∧ 0 < C ∧ H.Estimate ν ε C := by
  obtain ⟨ε,he,gap⟩ := h.gap lo hi
  refine ⟨ε,ε⁻¹,he,inv_pos.mpr he,?_⟩
  intro w hw v M test p
  by_contra! hp
  have pos : 0 < H.weight w ν v p := (mul_nonneg (inv_pos.mpr he).le test.nn).trans_lt hp
  let S := supSize (H.geom w) ν (H.form w v)
  have upper : H.weighted w ν v S := sup_bound (H.finite w v ν)
  have hS : 0 < S := pos.trans_le (upper p)
  have ht := inv_pos.mpr hS
  have hF : S⁻¹ * M ≤ ε := by
    rw [← div_eq_inv_mul,div_le_iff₀ hS,mul_comm]
    rw [← div_eq_inv_mul,div_lt_iff₀ he] at hp
    exact hp.le.trans (mul_le_mul_of_nonneg_right (upper p) he.le)
  have d : A.Test (ν+2) w (A.op w (S⁻¹ • v)) ε := by
    rw [map_smul]; exact (test.scale _ ht.le).mono hF
  have eq := H.realizes w v
  have s : H.weighted w ν (S⁻¹ • v) 1 := by
    unfold weighted
    rw [map_smul]
    simpa only [inv_mul_cancel₀ hS.ne'] using! eq.scale_bound ht.le upper
  obtain ⟨y,hy⟩ := near_sup pos
  have z := gap w hw _ d s y
  rw [weight,map_smul,eq.size_smul ht.le,← div_eq_inv_mul,div_lt_iff₀ hS] at z
  change S/2 < _ at hy
  linarith

end PhysicalAtlas
end Ricci5.Kummer.AxialGauge
