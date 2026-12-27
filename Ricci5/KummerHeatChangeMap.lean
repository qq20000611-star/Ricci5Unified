import Ricci5.KummerHeatChangeTransport

/-! # Time-preserving maps and their spatial Jacobians -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

def vec (φ : Ix → Field) (y : Y) : E := WithLp.toLp 2 (fun i => φ i y)
def moveTo (φ : Ix → Field) (y : Y) : Y := (y.1,vec φ y)
def sliceMap (φ : Ix → Field) (t : ℝ) (x : E) := vec φ (t,x)

theorem slab_mem (o : Interior T α D) (d : z ∈ D) : slab T ∈ 𝓝 z :=
  mem_of_superset (o.openSet.mem_nhds d) o.slabSet

theorem c₁ (o : Interior T α D) (f : high T α D F) :
    ContDiffOn ℝ 1 F D := by
  have e (u : Field) (h : ∀ y ∈ D, Local T α u y) : ContDiffOn ℝ (0:ℕ) u D := by
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun y m => ((h y m).cont o.frac).mono o.slabSet
  exact (o.smooth_iff (n:=0) f).mpr (df_class (e _ (fun y m => (f y m).time))
    (fun i => e _ (fun y m => (f y m).value.one i)))

theorem map_c (o : Interior T α D) (h : ∀ i, high T α D (φ i)) (d : z ∈ D) :
    MapAt (moveTo φ) z :=
  ⟨contDiffAt_fst.prodMk (contDiffAt_euclidean.mpr fun i =>
      (c₁ o (h i)).contDiffAt (o.openSet.mem_nhds d)),Eventually.of_forall fun _ => rfl⟩

theorem spatial_map (h : ∀ i, SpatialAt (φ i) z) :
    DifferentiableAt ℝ (sliceMap φ z.1) z.2 :=
  differentiableAt_euclidean.mpr fun i => h i

theorem spatial_chain (h : ∀ i, SpatialAt (φ i) z) (c : SpatialAt F (moveTo φ z)) :
    SpatialAt (F ∘ moveTo φ) z :=
  DifferentiableAt.comp (f:=sliceMap φ z.1) (g:=slice F z.1) z.2 c (spatial_map h)

theorem proj_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {x : X} (h : DifferentiableAt ℝ f x) (v : X) (i : Ix) :
    fderiv ℝ f x v i = fderiv ℝ (fun x => f x i) x v := by
  have a := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact congrArg (fun L : X →L[ℝ] ℝ => L v) a.symm

theorem ds_chain (h : ∀ i, SpatialAt (φ i) z) (c : SpatialAt F (moveTo φ z)) (i : Ix) :
    ds i (F ∘ moveTo φ) z = ∑ j, ds j F (moveTo φ z) * ds i (φ j) z := by
  have d := spatial_map h
  refine (chain (g:=sliceMap φ z.1) (F:=F) (z:=z) d c i).trans ?_
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (proj_eval d (e i) j)

end Ricci5.HeatChange
