import Ricci5.KummerOutsideStem

/-! # The local overlap is the affine branched blowdown inverse -/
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

theorem foot_lat (x : E) : foot x = Kummer.periods (lateral x) :=
  (congrArg foot (BaseMetric.split x).symm).trans (foot_flat _ _)

omit [FlatShape] in
theorem height_add (x y : E) : (x+y) 0 = height x + height y := rfl

theorem Stem.near (h : Stem x b q d) :
    ∀ᶠ y in 𝓝 (0:E), Stem (x+y) b (q+lateral y) d := by
  have l : Continuous (fun y => q+lateral y) := by unfold lateral; fun_prop
  have a : Continuous (lead d) := by
    cases d
    · exact continuous_fst
    · exact continuous_snd
  have w : Continuous flatNorm := by unfold flatNorm; fun_prop
  have g : Tendsto (fun y => q+lateral y) (𝓝 0) (𝓝 q) := by
    simpa only [lateral,map_zero,Prod.fst_zero,add_zero] using (l.continuousAt (x:=0)).tendsto
  have f := ((Outer.physical.radius.cont.comp (continuous_const.add continuous_id')).continuousAt
    (x:=(0:E))).eventually (lt_mem_nhds (show 0 < ρ (x+0) by simpa using h.pos))
  filter_upwards [f,g.eventually (a.continuousAt.eventually_ne h.lead_ne),
    g.eventually (w.continuousAt.eventually (gt_mem_nhds h.small))] with y m n r
  exact ⟨m,by rw [foot_add,h.shift,foot_lat y,map_add,add_assoc],n,r⟩

def coords (d : Bool) (q : C2) (r : ℝ) (u y : E) :=
  flat (encodeFlat d (q+lateral (y-u)),r + height (y-u))

theorem Stem.change (h : Stem x b q d) (m : Reads A u x) (k : x 0 ∈ c₁.map.target) :
    A.convert (site b d c₁) =ᶠ[𝓝 u] coords d q (x 0) u := by
  have r : Tendsto (fun y => y-u) (𝓝 u) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun y => y-u).continuousAt
      (x:=u)).tendsto
  have c : Continuous (fun y : E => (x+y) 0) := by fun_prop
  filter_upwards [r.eventually h.near,r.eventually m.around,
    r.eventually (c.continuousAt.eventually (c₁.map.open_target.eventually_mem
      (by simpa using k : (x+(0:E)) 0 ∈ c₁.map.target)))] with y e l g
  rw [add_sub_cancel] at l
  rw [Site.convert,Function.comp_apply,l.back,e.chart g]
  rfl

end Ricci5.Outside
