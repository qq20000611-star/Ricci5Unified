import Ricci5.KummerCapRoughUniform
import Ricci5.KummerMarkedMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The marked points live on the fixed Kummer resolution, possibly
right on the exceptional curve. Their weighted masses must tend to zero. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {δ M r : ℝ}
  {A : ℕ → Bool → R → Mat}

open Metric

theorem CapRoughData.mass_zero (h : CapRoughData P δ u b r A)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hδ : δ<0) (hb : ∀ n, Bounded (P n) δ M (u n)) (hr : 0<r)
    {y : ℕ → Resolved} {z : ℕ → C2} {p : C2} {i : ℕ → Bool}
    (hz : Tendsto z atTop (𝓝 p)) (sites : ∀ n, CapSite (P n) (y n) (b n) (i n) (z n)) :
    Tendsto (fun n => mass (P n) δ (u n) (y n)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => realCap (P n) δ (u n) (b n) (i n) (coord (z n))) atTop (𝓝 0) := by
    have hx := (coord.continuous.tendsto _).comp hz
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h.uniform_zero ha hS hδ hb hr (isCompact_closedBall (coord p) 1) he,
      hx.eventually (closedBall_mem_nhds (coord p) one_pos)] with n small near
    rw [dist_zero_right]
    exact (CapRoughData.value_le (A n (i n)) _ _).trans_lt (small (i n) _ near)
  have vals : Tendsto (fun n => capNormal (P n).a δ (u n) (b n) (i n) (z n)) atTop (𝓝 0) := by
    have z₀ : readReal 0=0 := by apply Prod.ext <;> apply Complex.ext <;> simp [readReal]
    simpa only [Function.comp_def,realCap,asReal,ContinuousLinearEquiv.symm_apply_apply,
      read_coeff,z₀] using read_real_cont.continuousAt.tendsto.comp hw
  have vanish : capDensity δ p 0=0 := by
    simpa using! cap_density_smul δ p 0 0
  exact (vanish ▸ cap_density_limit δ hz vals).congr (fun n => (sites n).mass_eq δ (u n))


end Ricci5.Kummer.Concentration
