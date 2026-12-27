import Ricci5.KummerOutsideTranslate

/-! # Equality of the exterior heat operator and the window operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

variable {S : ℝ} {f : BaseMetric.Path} {c₀ : Collar.Fits S} {W : Tensor}
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)

theorem Reads.heat_eq (m : Reads A u x) (h : Admissible T α W) (q : RegularField T α U)
    (e : t ∈ Icc 0 T) :
    heat T (component U) (layer (component W)) (raise (component W)) (t,x) =
      ProductAtlas.action W U A T t u := by
  obtain ⟨d,k,_⟩ := h.point A (t,u) m.openSet e
  have g : ∀ j, Smooth T (A.take U j) (t,u) :=
    fun c => (q A (t,u) m.openSet e c).smooth.self_of_nhdsWithin e
  have f := m.smooth d
  have l : (ProductAtlas.sq (live (component W) (t,x))).PosDef := by rw [m.read]; exact k
  have i := (m.transports U).heat_eq (G:=layer (component W)) (H:=layer (A.take W))
    (B:=raise (component W)) (D:=raise (A.take W)) h.time (t:=t) e
    (m.smooth g) (by rw [slide_eq]; exact g)
    ((m.transports W).jet f (by rw [slide_eq]; exact d))
    (layer_metric f l) (by rw [slide_eq]; exact layer_metric d k)
  rw [slide_eq,show (slide u x).act = assign (ContinuousLinearMap.id ℝ E) from rfl,
    assign_id] at i
  exact i

theorem reader (e : 0 < ρ x) : ∃ A u, Reads A u x :=
  ⟨_,_,center e (arc_at _).choose_spec⟩

theorem smooth (h : RegularField T α U) (e : 0 < ρ x) (m : t ∈ Icc 0 T) (j : J) :
    Smooth T (component U j) (t,x) := by
  obtain ⟨A,u,k⟩ := reader e
  exact k.smooth (fun c => (h A (t,u) k.openSet m c).smooth.self_of_nhdsWithin m) j

end Ricci5.Outside
