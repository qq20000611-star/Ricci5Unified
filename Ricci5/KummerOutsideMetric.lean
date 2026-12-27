import Ricci5.KummerOutsideJacobian

/-! # Exact frozen background in physical Cartesian coordinates -/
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

open Kummer.CanonicalForm Kummer.CapMetric CapRead
variable {q q' : C2} {d : Bool} {n₀ : ALE.Spin} {c₁ : Arc}

open BaseMetric

theorem Stem.plane (h : Stem x b q d) (k : x 0 ∈ c₁.map.target) :
    (site b d c₁).plane (project x).1 = encodeFlat d q := by
  rw [←lateral_at,h.chart k,lateral,flat.symm_apply_apply]

theorem Stem.metric (h : Stem x b q d) (s : Collar.Fits S) (l : Mark.Band n₀) (t : ℝ) :
    live (component (Frozen.model s n₀)) (t,x) = stack (Collar.metric S n₀ q) := by
  obtain ⟨A,u,m⟩ := reader h.pos
  obtain ⟨c,k⟩ := arc_at (x 0)
  have i : Good S (site b d c) (project x) := ⟨h.mem k,mem_univ _⟩
  rw [h.read m k,Frozen.model,reference,read_frozen s l i,localBase,h.plane k]
  have r := Collar.match_of S l h.lead_ne rfl
  funext j
  rw [←key_of j,assign_key,←value_e (stack (Collar.metric S n₀ q)) j.val.1 j.val.2,
    value_stack (Collar.vertical_sym _ _ _ _),value_stack (Collar.symmetric _ _ _),
    h.jac m k,h.jac m k]
  simp only [height,lateral,flat.symm_apply_apply]
  exact congrArg (_+·) (r.tensor _ _)

theorem free (h : 0 < ρ x) (s : Collar.Fits S) (l : Mark.Band n₀)
    (g : (project x).1 ∈ Kummer.exterior S) (t : ℝ) :
    live (component (Frozen.model s n₀)) (t,x) = stack Mark.euclid := by
  obtain ⟨A,u,m⟩ := reader h
  obtain ⟨p,e,_⟩ := m.window
  have i : Good S A (project x) := ⟨m.mem,by rw [e]; exact g⟩
  rw [m.read,←m.live_eq,m.frame_eq,Frozen.model,reference,read_frozen s l i,localBase,e]
  rfl

end Ricci5.Outside
