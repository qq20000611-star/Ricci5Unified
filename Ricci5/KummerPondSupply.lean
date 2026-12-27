import Ricci5.KummerPondRead

/-! # The family of compact time truncations and its open time state space -/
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

def supported (L : Setup) (U : Tensor) := ∀ x, x.1 ∉ Ico 0 (duration L) → U x = 0

def trim (L : Setup) (U : Tensor) : Tensor :=
  fun x => if x.1 ∈ Ico 0 (duration L) then U x else 0

theorem inside (h : t ∈ Icc 0 a.T) : t ∈ Ico 0 (duration L) := ⟨h.1,h.2.trans_lt a.bound⟩

theorem trim_eq (U : Tensor) (a : Stage L) (m : t ∈ Icc 0 a.T) (x : FiveManifold) :
    trim L U (t,x) = U (t,x) := ite_eq_left (inside m)

theorem symmetric (L : Setup) (h : ProductAtlas.Symmetric U) :
    ProductAtlas.Symmetric (trim L U) := by
  intro g
  funext ⟨t,x⟩
  change response g x (Site.base x) (trim L U (t,travel g x)) = _
  by_cases m : t ∈ Ico 0 (duration L)
  · simp only [trim,ite_eq_left m]
    exact congrFun (h g) (t,x)
  simp only [trim,ite_eq_right m,map_zero]

theorem read_trim (U : Tensor) (q : RingAt a) (j : J) (c : ℝ) :
    EqOn (read c q j U) (read c q j (trim L U)) (slab 1) := by
  intro z h
  rcases q with q|q
  · rw [read_outer,read_outer]
    let y := (Lens.zoom q.shift q.radius q.x).act z
    have k : y.1 ∈ Icc 0 a.T := q.valid.maps h
    have e : trim L U (y.1,project y.2) = U (y.1,project y.2) := trim_eq U a k _
    change _ * (if 0 < ρ y.2 then Outside.frame y.2 (U (y.1,project y.2)) j else 0) =
      _ * (if 0 < ρ y.2 then Outside.frame y.2 (trim L U (y.1,project y.2)) j else 0)
    rw [e]
  have k : atTime q.shift q.radius z ∈ Icc 0 a.T := q.maps h
  simp only [read_core,Reframe.record,Reframe.plate,trim_eq U a k]

def supply (L : Setup) (c l M T : ℝ) : Set Tensor :=
  {U | supported L U ∧ ProductAtlas.Symmetric U ∧
    ∀ a : Stage L, a.l = l → a.T ≤ T → Expanded c a U M}

def states (L : Setup) (c l M : ℝ) := Reservoir.pool (𝓝[<] (duration L)) (supply L c l M)

theorem add_trim (h : ProductAtlas.Symmetric U)
    (e : ∀ a : Stage L, a.l = l → a.T ≤ T → Expanded c a U M) :
    trim L U ∈ supply L c l M T :=
  ⟨fun _ k => ite_eq_right k,symmetric L h,fun a k t q j =>
    (e a k t q j).congr Convey.window.sub (read_trim U q j c)⟩

end Ricci5.Pond
