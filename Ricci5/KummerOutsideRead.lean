import Ricci5.KummerOutsideParity

/-! # Reading any compact section in a canonical oriented flat frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p q : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

def frame (x : E) : Fibre ≃ₗ[ℝ] Fibre := by
  classical
  exact if h : 0 < ρ x then
    (window ((positive _).mp h) (arc_at (x 0)).choose).pick (project x)
    else .refl ℝ _

theorem Reads.frame_eq (h : Reads A u x) : frame x = A.pick (project x) := by
  classical
  rw [frame,dite_eq_left h.pos]
  exact match_pick (center h.pos (arc_at _).choose_spec) h rfl rfl

theorem Reads.live_eq (h : Reads A u x) (U : Tensor) (t : ℝ) :
    frame x (U (t,project x)) = live (A.take U) (t,u) := by
  rw [h.frame_eq,←h.back]
  rfl

def observe : Tensor →ₗ[ℝ] J → Field where
  toFun U j z := frame z.2 (U (z.1,project z.2)) j
  map_add' v u := by funext j z; simp
  map_smul' r v := by funext j z; simp

theorem Reads.view (h : Reads A u x) (U : Tensor) (j : J) (t : ℝ) :
    observe U j (t,x) = A.take U j (t,u) := congrFun (h.live_eq U t) j

theorem local_view (h : Reads A u x) (U : Tensor) (j : J) (t : ℝ) :
    observe U j =ᶠ[𝓝 (t,x)] fun z => A.take U j (z.1,u+(z.2-x)) := by
  have k : Tendsto (fun z : Y => z.2-x) (𝓝 (t,x)) (𝓝 0) := by
    simpa using! (((continuous_snd.sub continuous_const) : Continuous fun z : Y => z.2-x).continuousAt
      (x:=(t,x))).tendsto
  filter_upwards [k.eventually h.around] with z m
  have q := m.view U j z.1
  rw [add_sub_cancel] at q
  exact q

end Ricci5.Outside
