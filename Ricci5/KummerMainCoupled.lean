import Ricci5.KummerMainPhaseMap
import Ricci5.KummerCompactFixedPoint

/-! # Schauder on a simultaneous product including the three physical period components -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Drift
variable {A δ : ℝ} {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] [LocallyConvexSpace ℝ X]

abbrev states (K : Set X) (s : Setup) (l A : ℝ) := K ×ˢ s.sector (A*l^2)

theorem coupled {K : Set X} (h : s.Admits A δ) (a : 0 ≤ A)
    (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (T : s.states K l A → K) (t : Continuous T)
    {B : s.states K l A → Fn} {F : s.states K l A → Fin 3 → Fn}
    (x : ∀ j, s.SourceData l δ (B j) (F j))
    (cb : OnOpen s.slab B) (cf : ∀ i, OnOpen s.slab (fun j => F j i)) :
    ∃ j : s.states K l A, (T j).val = j.val.1 ∧
      s.PhaseEquation l j.val.2 j.val.2 (B j) (F j) := by
  let E : s.states K l A → s.sector (A*l^2) := fun j => ⟨j.val.2,j.property.2⟩
  have c : Continuous E := continuous_subtype_val.snd.subtype_mk _
  obtain ⟨W,w,e⟩ := phase_map h x cb cf E c
  let G : s.states K l A → s.states K l A :=
    fun j => ⟨((T j).val,(W j).val),(T j).property,(W j).property⟩
  have g : Continuous G := (t.subtype_val.prodMk w.subtype_val).subtype_mk _
  have n : (s.states K l A).Nonempty :=
    ne.prod ⟨0,s.sector_zero (mul_nonneg a (sq_nonneg l))⟩
  obtain ⟨y,b⟩ := Coupling.compact_convex_fixed (kc.prod (s.sector_compact _))
    (cv.prod (s.sector_convex _)) n G g
  have z : ((T y).val,(W y).val) = y.val := congrArg Subtype.val b
  have v : (W y).val = y.val.2 := congrArg Prod.snd z
  have q := e y
  rw [v] at q
  exact ⟨y,congrArg Prod.fst z,q⟩

theorem phase_fixed (h : s.Admits A δ) (a : 0 ≤ A)
    {B : s.sector (A*l^2) → Fn} {F : s.sector (A*l^2) → Fin 3 → Fn}
    (x : ∀ j, s.SourceData l δ (B j) (F j))
    (cb : OnOpen s.slab B) (cf : ∀ i, OnOpen s.slab (fun j => F j i)) :
    ∃ E : s.sector (A*l^2), s.PhaseEquation l E E (B E) (F E) := by
  obtain ⟨W,w,e⟩ := phase_map h x cb cf id continuous_id
  obtain ⟨E,t⟩ := Coupling.compact_convex_fixed (s.sector_compact _)
    (s.sector_convex _) ⟨0,s.sector_zero (mul_nonneg a (sq_nonneg l))⟩ W w
  exact ⟨E,by simpa only [t,id_eq] using e E⟩

end Setup

end Ricci5.Kummer.Main
