import Ricci5.KummerPunctureEnds
import Ricci5.KummerPunctureGrowth

/-! # Differential inequalities before taking the flat blow-up limit -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

structure Model (p : Ultrafilter I) (α T d c M : ℝ) (f : I → Field) : Prop where
  height : 0 ≤ M
  floor : 0 ≤ d
  degree : 0 ≤ c+1
  control : ∀ z ∈ domain T, Bound p α f z
  defect : ∀ z ∈ domain T, Tendsto (fun n => deficit (f n) z) p (𝓝 0)
  weight : ∀ z ∈ domain T, ∃ u : I → ℝ,
    Tendsto u p (𝓝 (M * (d + Outer.gauge z)^(c+1))) ∧ ∀ᶠ i in p, Bounds (f i) z (u i)

namespace Model
variable (k : Fraction α) (model : Model p α T d c M f)
include k model

theorem converges (h : z ∈ domain T) : Convergence p f z := (model.control z h).converges k

theorem radial (h : z ∈ domain T) : Bounds (limit p f) z (M * (d + Outer.gauge z)^(c+1)) := by
  obtain ⟨u,v,h₀⟩ := model.weight z h
  exact bounds_limit (model.converges k h) v h₀

theorem solution : Solution T (limit p f) := by
  refine ⟨fun _ h => (model.converges k h).regular,fun z h =>
    tendsto_nhds_unique (model.converges k h).residual (model.defect z h),?_⟩
  obtain ⟨n,m⟩ := exists_nat_gt (c+1)
  have := model.floor
  exact ⟨n,_,mul_nonneg model.height (Real.rpow_nonneg (by positivity : 0 ≤ d+1) _),
    fun _ h => (model.radial k h).via model.height model.floor model.degree m.le⟩

theorem decay : Rate T d c M (limit p f) := by
  intro z h
  simpa only [pow_one,div_eq_mul_inv] using (model.radial k h).value

theorem observed {x : I → Y} (e : Tendsto x p (𝓝 z)) (m : z ∈ domain T) :
    Tendsto (fun i => f i (x i)) p (𝓝 (limit p f z)) :=
  ((model.control z m).germ k).comp (tendsto_id.prodMk e)

omit model in
theorem boundary {x : I → Y} (e : Tendsto x p (𝓝 z)) (m : z ∈ closure (domain T))
    (g : ∀ y ∈ domain T, limit p f y = 0) (b : Bound p α f z) :
    Tendsto (fun i => f i (x i)) p (𝓝 0) := by
  have h := (b.converges k).regular.value
  have : (𝓝[domain T] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp m
  have r : limit p f z = 0 := tendsto_nhds_unique h.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ e => (g _ e).symm))
  rw [←r]
  exact (b.germ k).comp (tendsto_id.prodMk e)

end Model

end Ricci5.Puncture
