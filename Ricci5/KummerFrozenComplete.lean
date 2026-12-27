import Ricci5.KummerFrozenOrthogonal

/-! # Projected heat equation on every truncated Kummer spacetime with all sixteen constraints -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

open SliceHeat
variable {s : Fits S} {p : ℝ × FiveManifold} {R : Tensor → Tensor} {g : G}

open AxialFamily Kummer.Main

theorem admissible_strip (g : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut g.slab T → ∀ H ∈ g.ball l,
      Strip AxialFamily.patch T g.p.α (family g T l H) := by
  filter_upwards [CapWrite.ready g] with l h T d H u
  exact ⟨fits,g.p.holder,d.pos,h T d H u⟩

theorem solve (g : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut g.slab T → ∀ H ∈ g.ball l,
      ∀ F, Forcing T g.p.α F → ProductAtlas.Symmetric F →
      ∃ U : Tensor, ProductAtlas.Symmetric U ∧ (∀ x, U (0,x) = 0) ∧ RegularField T g.p.α U ∧
        TestZone.Orthogonal AxialFamily.patch T (family g T l H) U ∧
        Strip.Evolves fits T (family g T l H)
          (TestZone.erase fits (family g T l H) F +
            CapWrite.reaction fits (family g T l H) T U) U := by
  filter_upwards [admissible_strip g,opening_fits g] with l h k T d H u F f m
  exact (h T d H u).projected (k T d H u) f m

end Ricci5.Frozen
