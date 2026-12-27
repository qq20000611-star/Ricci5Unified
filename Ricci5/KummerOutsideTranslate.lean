import Ricci5.KummerOutsideSilence
import Ricci5.KummerOutsideSample

/-! # Local Euclidean tensor covariance for the canonical exterior frame -/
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

def slide (u x : E) : Transition x where
  φ y := u+(y-x)
  smooth := by fun_prop
  L := .refl ℝ E
  jac := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const x |>.const_add u).fderiv.symm

omit [FlatShape] in
theorem slide_eq (u x : E) (t : ℝ) : (slide u x).map t = (t,u) := by
  simp [slide,Transition.map]

theorem Reads.transports (m : Reads A u x) (U : Tensor) :
    (slide u x).Transports (component U) (A.take U) := by
  have k : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun y => y-x).continuousAt
      (x:=x)).tendsto
  filter_upwards [k.eventually m.around] with y h t
  rw [add_sub_cancel] at h
  have j : fderiv ℝ (slide u x).φ y = ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x |>.const_add u).fderiv
  rw [j,assign_id]
  funext c
  exact (component_eq (z:=(t,y)) h.pos U c).trans (h.view _ _ _)

theorem Reads.read (m : Reads A u x) (U : Tensor) (t : ℝ) :
    live (component U) (t,x) = live (A.take U) (t,u) := by
  funext c
  exact (component_eq (z:=(t,x)) m.pos U c).trans (m.view _ _ _)

theorem Reads.smooth (m : Reads A u x) (q : ∀ j, Smooth T (A.take U j) (t,u)) (j : J) :
    Smooth T (component U j) (t,x) := by
  have e : Smooth T (A.take U j) (change (slide u x).φ (t,x)) := by
    change Smooth _ _ ((slide u x).map t)
    rw [slide_eq]; exact q j
  exact (e.comp (g:=(slide u x).φ) (z:=(t,x)) ((slide u x).smooth.of_le (by norm_num))).congr
    ((component_near (z:=(t,x)) m.pos U j).trans (local_view m U j t))

end Ricci5.Outside
