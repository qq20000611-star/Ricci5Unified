import Ricci5.KummerOutsideOffset

/-! # Exact differential and fibre comparison in a cone overlap -/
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

theorem Stem.jac (h : Stem x b q d) (m : Reads A u x) (k : x 0 ∈ c₁.map.target) (y : E) :
    A.jac (site b d c₁) (project x) y =
      flat (fderiv ℝ (encodeFlat d) q (lateral y),height y) := by
  rw [Site.jac,m.chart,(h.change m k).fderiv_eq]
  have a := ((hasFDerivAt_id (𝕜:=ℝ) u).sub_const u)
  have i := flat.symm.hasFDerivAt.comp u a
  have g := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=flat.symm (id u-u))).comp u i).const_add q
  have j := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=flat.symm (id u-u))).comp u i).const_add (x 0)
  have e := ((encode_analytic d h.lead_ne).differentiableAt (by simp)).restrictScalars ℝ
  have f : HasFDerivAt (encodeFlat d) (fderiv ℝ (encodeFlat d) q)
      (q + (flat.symm (id u-u)).1) := by simpa using e.hasFDerivAt
  exact DFunLike.congr_fun (flat.hasFDerivAt.comp u ((f.comp u g).prodMk j)).fderiv y

theorem Stem.read (h : Stem x b q d) (m : Reads A u x) (k : x 0 ∈ c₁.map.target)
    (U : Tensor) (t : ℝ) :
    live (component U) (t,x) = assign (A.jac (site b d c₁) (project x))
      ((site b d c₁).pick (project x) (U (t,project x))) := by
  rw [m.read,←m.live_eq,m.frame_eq,←Site.pick_convert m.mem (h.mem k),
    LinearEquiv.symm_apply_apply]

end Ricci5.Outside
