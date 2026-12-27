import Ricci5.KummerB2Geometry

/-! # The vector equation and tensor transformation laws on the fixed atlas -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {P : M.Volumes U ρ Y}

namespace Geometry
variable (Q : Geometry P)

variable {B : M.Correction U} {w : Ω} {p : Param m} {i k : ι} {x : X}
  (h : M.SmoothMetric U) (b : Scalar U a c)
  (hp : p ∈ U.dom w)

theorem variation_pull (h : M.SmoothMetric U) (b : Scalar U a c)
    (hp : p ∈ U.dom w) (hx : x ∈ ball (0:X) A.R)
    (e : (Q.cover w).chart i x ∈ (Q.cover w).patch k) (l) [FlatShape] :
    ShiftedSlice.variation (M.fibre c w i) l p x =
      Local.pb ((Q.cover w).Tr i k) (ShiftedSlice.variation (M.fibre c w k) l p) x := by
  let path := fun t : ℝ => p+t • Pi.single l (1:ℝ)
  let y := (Q.cover w).Tr i k x
  have d j z (hz : z ∈ ball (0:X) A.R) (u v) :
      HasDerivAt (fun t => M.fibre c w j (path t) z u v)
        (ShiftedSlice.variation (M.fibre c w j) l p z u v) 0 :=
    partial_line (f:=fun q => M.fibre c w j q z u v)
      ((((b.entries h u v).joint.smooth_p hp hz j).differentiableAt (by simp)).const_smul
        (M.s w j ^ 2)) l
  have t : Tendsto path (𝓝 0) (𝓝 p) := by
    simpa [path] using (show Continuous path by unfold path; fun_prop).tendsto 0
  have m : ∀ᶠ r in 𝓝 0, (1:ℝ) • M.fibre c w i (path r) x =
      (Schauder.SecondOrder.Change.jac ((Q.cover w).Tr i k) x)ᵀ *
      ((1:ℝ) • M.fibre c w k (path r) y) *
      Schauder.SecondOrder.Change.jac ((Q.cover w).Tr i k) x := by
    filter_upwards [t.eventually ((U.opens w).mem_nhds hp)] with r hr
    rw [one_smul,one_smul]
    exact Q.metric_law c _ _ _ _ hx e _ hr
  simpa only [one_smul] using! RealGeometry.pull_derivative
    (G:=fun t => M.fibre c w i (path t) x)
    (H:=fun t => M.fibre c w k (path t) y)
    (d i x hx) (d k y (Q.cover w |>.in_image e).1) m

include b hp in
theorem reg (j z) (hz : z ∈ ball (0:X) A.R) [FlatShape] :
    RegularAt (M.fibre c w j p) z :=
  regular_smul (regular_smul (M.regular w p j z hz) (b.pos _ _ hp))
    (sq_pos_of_pos (M.radius w j))

variable [FlatShape]
include h b hp

theorem vector (d : B.Bounds a ν) (v : 0 < ν) (l) :
    (Q.cover w).Vector (fun j => M.fibre c w j p) (fun j => B.vector w j l p) := by
  refine ⟨fun j z hz => reg b hp j z hz,fun j z hz => (d.smooth h ρ v w p hp j z hz l).of_le (by simp),?_⟩
  intro i k x hx e
  have t := (Q.cover w).switch hx e
  refine ⟨⟨reg b hp _ _ hx, reg b hp _ _ ((Q.cover w).in_image e).1,
    ((Q.cover w).transition i k x hx e).of_le (by simp),?_⟩,?_⟩
  · filter_upwards [t] with z hz
    exact Q.metric_law c w i k z hz.1 ⟨_,hz.2.1,hz.2.2.1⟩ p hp
  filter_upwards [t] with z hz
  have r := Q.form w i k z hz.1 ⟨_,hz.2.1,hz.2.2.1⟩ (B.b l w p)
  change lowerField _ _ z = pullForm _ _ z
  rw [pullForm,B.lower _ _ _ _ _ _ hz.1,B.lower _ _ _ _ _ _ hz.2.1,Matrix.mulVec_smul]
  exact congrArg (c w p • ·) r

end Geometry
end Marking
end Ricci5.Kummer.AxialGauge
