import Ricci5.KummerPondEndpoint
import Ricci5.KummerPondCoordinate

/-! # Coordinatewise boundedness and compactness of the open time state space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

theorem bounded (a : Stage L) (m : t ∈ Icc 0 a.T) (P : FiveManifold) (c M : ℝ) :
    ∃ B : ℝ, ∀ U, Expanded c a U M → ‖U (t,P)‖ ≤ B := by
  obtain ⟨q,z,h,H,k⟩ := recover a m P c
  let D := H.toContinuousLinearMap
  refine ⟨‖D‖*M,fun U e => ?_⟩
  let x := fun j => read c q j U z
  have b : ‖x‖ ≤ M := (pi_norm_le_iff_of_nonneg (e q (ProductAtlas.key 0 0)).nn).mpr
    fun j => (Real.norm_eq_abs _).trans_le ((e q j).bound.sup [] (by decide) z h)
  rw [←k U]
  exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

theorem Prepared.tight (q : Prepared L l) (c M : ℝ) :
    Reservoir.Tight (𝓝[<] (duration L)) (supply L c l M) := by
  rintro ⟨t,P⟩
  by_cases h : t ∈ Ico 0 (duration L)
  · obtain ⟨a,g,v⟩ := q.stage h.2
    obtain ⟨B,f⟩ := bounded a ⟨h.1,v.le⟩ P c M
    refine ⟨B,?_⟩
    filter_upwards [Ioo_mem_nhdsLT a.bound] with T e U b
    exact f U (b.2.2 a g e.1.le)
  exact ⟨0,Eventually.of_forall fun _ U b => by rw [b.1 (t,P) h,norm_zero]⟩

theorem compact (q : Prepared L l) (c M : ℝ) : IsCompact (states L c l M) :=
  (q.tight c M).compact

theorem convex (L : Setup) (c l M : ℝ) : Convex ℝ (states L c l M) :=
  Reservoir.convex

end Ricci5.Pond
