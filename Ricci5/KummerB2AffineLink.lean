import Ricci5.KummerB2AffineFamily

/-! # Overlap with a moving marking

In a base direction l write the marking as F ∘ R_l(t), with F its
value at t=0. Thus R_l(0)=id. T pulls back covectors by F. The two
forms b are the lowered generators of the source coordinate changes.
-/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι Λ : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {A : Atlas Λ ι V}

namespace Marking
variable {M : Marking A Ω m} {a : Ω → ℝ} {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
open Local
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {vol : M.Volumes U ρ Y} {Q : Geometry vol}
  {B : M.Correction U} {V₀ : ℝ}
  {w w' : Ω} {P P' : Param 2 → Param m} {u u' : Param 2}
  {i k : ι} {x : X}
local notation "J" => Schauder.SecondOrder.Change.jac

open OrthogonalSlice (lieMetric)
variable {T : V → V} {b : Fin 2 → V} {F : X → X} {R : Fin 2 → Maps}


structure MovingLink (M : Marking A Ω m) (c : Ω → Param m → ℝ)
    (T : V → V) (b : Fin 2 → V) (w w' : Ω) (P P' : Param 2 → Param m)
    (u u' : Param 2) (i k : ι) (F : X → X) (R : Fin 2 → Maps) (x : X) : Prop where
  source : x ∈ ball 0 A.R
  target : F x ∈ ball 0 A.R
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y
  change : ∀ l, Isotopy (R l) x
  pull : ∀ v, M.cov w i (T v) =ᶠ[𝓝 x] pullForm F (M.cov w' k v)
  velocity : ∀ l, M.cov w i (b l) =ᶠ[𝓝 x] lowerField (M.fibre c w i (P u)) (generator (R l))
  metric : ∀ l, ∀ᶠ y in 𝓝 x, ∀ᶠ t in 𝓝 0,
    M.curve c w P u l i t y =
      pb (R l t) (pb F (M.curve c w' P' u' l k t)) y

def Moving (M : Marking A Ω m) (c : Ω → Param m → ℝ)
    (T : V → V) (b : Fin 2 → V) (w w' : Ω) (P P' : Param 2 → Param m)
    (u u' : Param 2) :=
  ∀ i x, x ∈ ball (0:X) A.R → ∃ k F R, M.MovingLink c T b w w' P P' u u' i k F R x

namespace MovingLink
variable (r : M.MovingLink c T b w w' P P' u u' i k F R x)
include r

theorem metric_zero :
    M.fibre c w i (P u) =ᶠ[𝓝 x] pb F (M.fibre c w' k (P' u')) := by
  filter_upwards [r.metric 0] with y h
  have t := h.self_of_nhds
  rw [(r.change 0).origin] at t
  simpa only [curve,ray_zero,pb,jac_id,id_eq,transpose_one,Matrix.one_mul,Matrix.mul_one] using! t

variable (h : Conclusion Q B c V₀) (j : Path U w P u) (j' : Path U w' P' u')
include h j j'

theorem chart :
    MetricChangeAt (M.fibre c w i (P u)) (M.fibre c w' k (P' u')) F x :=
  ⟨(h.vary j 0 i x r.source).reg,(h.vary j' 0 k _ r.target).reg,
    r.smooth.self_of_nhds.of_le (by simp),r.metric_zero⟩

variable [FlatShape]

theorem derivative (l) :
    changeRate (M.fibre c w i) P u l -
        (show X → Mx from lieMetric (M.fibre c w i (P u)) (generator (R l))) =ᶠ[𝓝 x]
      pb F (changeRate (M.fibre c w' k) P' u' l) := by
  have v := h.vary j l i x r.source
  have t := (h.vary j' l k (F x) r.target).fixed_pull r.smooth (r.chart h j j').jac_unit
  filter_upwards [r.metric l,(r.change l).near,t.near,v.velocity,
    eventually_eventually_nhds.mpr r.metric_zero] with y e a q g near
  change M.fibre c w i (P u) =ᶠ[𝓝 y] pb F (M.fibre c w' k (P' u')) at near
  ext k₁ k₂
  have d := (g k₁ k₂).unique ((a.pull_rate q k₁ k₂).congr_of_eventuallyEq
    (e.mono fun t m => congrArg (fun G => G k₁ k₂) m))
  exact sub_eq_of_eq_add (d.trans
    (congrArg (_ + ·) (lie_germ near.symm (f:=generator (R l)) .rfl k₁ k₂)))

end MovingLink

end Marking
end Ricci5.Kummer.AxialGauge
