import Ricci5.KummerReadPatch
import Ricci5.KummerTranslatedWindows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed flat window reads the exterior lift on a neighbourhood
of the chosen regular point. Its test radius stays positive. -/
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
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open HodgeAffine

theorem outer_fields (ha : 0≤α) (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1)
    (h : Shrinking D) (hp : p∈Exterior.domain) :
    FieldsAt p α (fun n => onCover (u n)) (fun n => onCover (f n)) := by
  obtain ⟨r,hr,h1,ok⟩ := admissible_window_tail (P:=fun n => (D n).scale)
    (t:=wrap p) h.cut hp
  let T := fun x : E => x-p
  have dt : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_id.sub contDiff_const
  refine read_patch (p:=p) ha prob hr h1 ok (fun _ => rfl) dt (sub_self p)
    (F:=fun _ => id) (fun _ => contDiff_id) (fun _ _ => onCover) ?_
  intro n fit x hx δ w
  obtain ⟨z,hz,_⟩ := fit _ hx
  have dom : complexCoordinates (x-p)∈windowDomain (wrap p) := hz ▸ z.property
  have atx : torusPoint (wrap p) (x-p)=wrap x := by
    rw [torusPoint,wrap_sub]; abel
  funext j
  change onCover w x j=windowReal (wrap p) w j (x-p)
  rw [windowReal_at_torusPoint _ _ _ _ dom,atx]
  rfl

end Physical
end Ricci5.Kummer.Concentration
