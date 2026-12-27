import Ricci5.KummerLimitInterior
import Ricci5.KummerLimitCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Application of the classical interior estimate in the cap, flat,
and conical regions. The final radius is common to every source. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

variable {P : ℕ → BackgroundScale} {u f : ℕ → OneForm} {ν α : ℝ}

theorem UnitLimit.metric_tests (ha : 0 < α) (hb : α < 1)
    (shr : Shrinking (geometry ∘ P)) (h : ∀ n, UnitLimit (P n) ν α (u n) (f n)) :
    ScaledMetrics (geometry ∘ P) α := by
  choose D w z _ we _ _ _ _ using fun n => (h n).approx
  have eq : ∀ n, Equations ((geometry ∘ P) n) (w n 0) (z n 0) := fun n => we n 0
  have L := three_limits P shr
  exact (L.third.hessians hb.le).metrics ha.le hb.le shr (L.models shr) eq

set_option maxHeartbeats 800000 in
theorem unit_limit_cover (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ Q : BackgroundScale, SmallScale Q δ →
      ∀ y : Resolved, ∃ A : SchauderPatch, A.valid Q y δ ∧
        ∀ u f, UnitLimit Q ν α u f → A.estimate Q ν α δ δ⁻¹ u := by
  apply uniform_limit_cover ν α (fun Q => UnitLimit Q ν α)
  · intro P u f shr h b i p
    have L := (three_limits P shr).models shr
    have M := UnitLimit.metric_tests ha hb shr h
    apply UnitLimit.interior ha hb h (fun _ => .cap b i 0)
      (scaledCap_pos (L.cap_pos b) p)
      ((L.cap b).metric shr.ratio i _ p tendsto_const_nhds)
      (M.cap b i p (mem_univ p)) (cap_metric_smooth_at shr b i p)
      (cap_source_at (D:=geometry ∘ P) (f:=f) ha.le (fun n => (h n).charts) shr b i p)
    · exact fun w z e bnd => cap_values (u:=w) (f:=z) L shr lo e bnd b i p
    · exact fun w z e => cap_source (u:=w) (f:=z) e shr b i p
    · exact fun w z e => cap_interior (u:=w) (f:=z) ha hb lo shr e b i p
  · intro P u f shr h p hp
    have L := (three_limits P shr).models shr
    have M := UnitLimit.metric_tests ha hb shr h
    apply UnitLimit.interior ha hb h (fun _ => .flat p)
      (FlatCone.flat_pos L.flat_pos p)
      (L.flat.jets Exterior.domain_open hp tendsto_const_nhds)
      (M.flat p hp) (outer_metric_smooth_at shr hp)
      (outer_source_at (D:=geometry ∘ P) (f:=f) ha.le (fun n => (h n).charts) shr hp)
    · exact fun w z e bnd => outer_values (u:=w) (f:=z) L shr e bnd hp
    · exact fun w z e => outer_source (u:=w) (f:=z) e shr hp
    · exact fun w z e => flat_interior (u:=w) (f:=z) ha hb lo shr e p hp
  · intro P u f shr h b r hr rp ht p hp
    have L := (three_limits P shr).models shr
    have M := UnitLimit.metric_tests ha hb shr h
    have flat := L.cone b id strictMono_id r hr rp ht
    apply UnitLimit.interior ha hb h (fun n => .cone b true (r n) 0)
      (FlatCone.flat_pos (L.cone_pos b) p)
      (flat.jets punctured_open hp tendsto_const_nhds)
      (M.cone b id strictMono_id r hr rp ht p hp) (cone_metric_smooth_at shr b hr rp ht hp)
      (cone_source_at (D:=geometry ∘ P) (f:=f) ha.le (fun n => (h n).charts) shr b hr rp ht hp)
    · exact fun w z e bnd => cone_values (D:=geometry ∘ P) (u:=w) (f:=z) b hr rp ht flat e bnd hp
    · exact fun w z e => cone_source (D:=geometry ∘ P) (u:=w) (f:=z) e b hr rp hp
    · exact fun w z e => cone_interior (u:=w) (f:=z) ha hb lo shr e b r hr rp ht p hp

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
