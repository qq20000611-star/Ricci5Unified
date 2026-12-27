import Ricci5.KummerSourceAlgebra
import Ricci5.KummerWeightAlgebra
import Ricci5.KummerPhysicalKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted source norm obtained directly from the fibre and chart
tests. The tests are closed in their common bound, so the least possible
bound is attained for every section in the space. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

/-- The weighted pointwise and scaled chart bounds for a right-hand side. -/
def TestBound (P : BackgroundScale) (ν α F : ℝ) (u : OneForm) : Prop :=
  0 ≤ F ∧ atWeight (geometry P) (ν+2) u F ∧ SourceCharts P ν α u F

variable {P : BackgroundScale} {ν α F G : ℝ} {f g : OneForm}

namespace TestBound

theorem nonneg (h : TestBound P ν α F f) : 0 ≤ F := h.1

theorem weight (h : TestBound P ν α F f) :
    atWeight (geometry P) (ν+2) f F := h.2.1

theorem charts (h : TestBound P ν α F f) :
    SourceCharts P ν α f F := h.2.2

theorem mono (h : TestBound P ν α F f) (le : F ≤ G) :
    TestBound P ν α G f :=
  ⟨h.nonneg.trans le,fun y => (h.weight y).trans le,ForcingBound.mono h.charts le⟩

theorem zero (P : BackgroundScale) (ν α : ℝ) : TestBound P ν α 0 0 :=
  ⟨le_rfl,(weight_zero_iff _ _ _).mpr rfl,source_zero P ν α⟩

theorem sub (h : TestBound P ν α F f) (k : TestBound P ν α G g) :
    TestBound P ν α (F+G) (f-g) :=
  ⟨add_nonneg h.nonneg k.nonneg,weight_sub h.nonneg k.nonneg h.weight k.weight,
    h.charts.sub k.charts⟩

theorem smul (h : TestBound P ν α F f) (t : ℝ) :
    TestBound P ν α (|t| * F) (t • f) :=
  ⟨mul_nonneg (abs_nonneg t) h.nonneg,weight_smul t h.nonneg h.weight,h.charts.smul_abs t⟩

theorem add (h : TestBound P ν α F f) (k : TestBound P ν α G g) :
    TestBound P ν α (F+G) (f+g) := by
  have neg : (-1 : ℝ) • g = -g := by
    funext p
    apply ContinuousLinearMap.ext
    intro z
    exact neg_one_smul ℝ (g p z)
  simpa [neg] using h.sub (k.smul (-1))

end TestBound

private def testCarrier (P : BackgroundScale) (ν α : ℝ) :
    Submodule ℝ OneForm where
  carrier := {f | ∃ F, TestBound P ν α F f}
  zero_mem' := ⟨0,TestBound.zero P ν α⟩
  add_mem' := by
    rintro f g ⟨F,h⟩ ⟨G,k⟩
    exact ⟨_,h.add k⟩
  smul_mem' := by
    rintro t f ⟨F,h⟩
    exact ⟨_,h.smul t⟩

/-- Covectors satisfying all the source tests with a single finite bound. -/
def TestSource (P : BackgroundScale) (ν α : ℝ) : Type :=
  ↥(testCarrier P ν α)

namespace TestSource

instance : AddCommGroup (TestSource P ν α) :=
  inferInstanceAs (AddCommGroup ↥(testCarrier P ν α))

instance : Module ℝ (TestSource P ν α) :=
  inferInstanceAs (Module ℝ ↥(testCarrier P ν α))

def toForm : TestSource P ν α →ₗ[ℝ] OneForm :=
  (testCarrier P ν α).subtype

theorem toForm_injective (P : BackgroundScale) (ν α : ℝ) :
    Injective (toForm (P:=P) (ν:=ν) (α:=α)) :=
  (testCarrier P ν α).subtype_injective

def ofBound (h : TestBound P ν α F f) : TestSource P ν α :=
  (⟨f,F,h⟩ : ↥(testCarrier P ν α))

@[simp] theorem toForm_ofBound (h : TestBound P ν α F f) :
    toForm (ofBound h) = f := rfl

private def bounds (a : TestSource P ν α) : Set ℝ :=
  {F | TestBound P ν α F (toForm a)}

private theorem inhabited (a : TestSource P ν α) : (bounds a).Nonempty :=
  (show ↥(testCarrier P ν α) from a).property

private def size (a : TestSource P ν α) := sInf (bounds a)

private theorem upper {a : TestSource P ν α}
    (h : TestBound P ν α F (toForm a)) : size a ≤ F :=
  csInf_le (s:=bounds a) ⟨0,fun _ b => TestBound.nonneg b⟩ h

private theorem size_bound (a : TestSource P ν α) :
    TestBound P ν α (size a) (toForm a) := by
  have ne := inhabited a
  have pos : 0 ≤ size a := le_csInf ne (fun _ h => TestBound.nonneg h)
  refine ⟨pos,fun y => le_csInf ne (fun _ h => TestBound.weight h y),?_⟩
  apply (forcingBound_iff_samples pos).mpr
  intro t
  exact le_csInf ne fun _ h =>
    (forcingBound_iff_samples (TestBound.nonneg h)).mp (TestBound.charts h) t

private theorem zero_size : size (0 : TestSource P ν α) = 0 := by
  refine le_antisymm (upper ?_) (size_bound _).nonneg
  rw [map_zero]
  exact TestBound.zero P ν α

private theorem add_size (a b : TestSource P ν α) :
    size (a+b) ≤ size a + size b := by
  apply upper
  rw [map_add]
  exact (size_bound a).add (size_bound b)

private theorem smul_size (t : ℝ) (a : TestSource P ν α) :
    size (t • a) ≤ |t| * size a := by
  apply upper
  rw [map_smul]
  exact (size_bound a).smul t

private def testNorm (P : BackgroundScale) (ν α : ℝ) :
    AddGroupNorm (TestSource P ν α) where
  toFun := size
  map_zero' := zero_size
  add_le' := add_size
  neg' := by
    have le (a : TestSource P ν α) : size (-a) ≤ size a := by
      simpa using smul_size (-1) a
    exact fun a => le_antisymm (le a) (by simpa using le (-a))
  eq_zero_of_map_eq_zero' := by
    intro a h
    have bound := (size_bound a).weight
    rw [h] at bound
    apply toForm_injective P ν α
    rw [map_zero]
    exact (weight_zero_iff P _ _).mp bound

instance : NormedAddCommGroup (TestSource P ν α) :=
  (testNorm P ν α).toNormedAddCommGroup

instance : NormedSpace ℝ (TestSource P ν α) where
  norm_smul_le t a := by
    rw [Real.norm_eq_abs]
    exact smul_size t a

theorem norm_eq (a : TestSource P ν α) :
    ‖a‖ = sInf {F : ℝ | TestBound P ν α F (toForm a)} := rfl

theorem ofBound_norm_le (h : TestBound P ν α F f) : ‖ofBound h‖ ≤ F :=
  upper (a:=ofBound h) h

theorem bound (a : TestSource P ν α) :
    TestBound P ν α ‖a‖ (toForm a) := size_bound a

theorem bounded (a : TestSource P ν α) :
    TestBound P ν α ‖a‖ (toForm a) := a.bound

theorem weight (a : TestSource P ν α) :
    atWeight (geometry P) (ν+2) (toForm a) ‖a‖ := a.bound.weight

theorem charts (a : TestSource P ν α) :
    SourceCharts P ν α (toForm a) ‖a‖ := a.bound.charts

theorem norm_le_iff (a : TestSource P ν α) {B : ℝ} :
    ‖a‖ ≤ B ↔ TestBound P ν α B (toForm a) :=
  ⟨fun le => a.bound.mono le,fun h => upper h⟩

end TestSource
end Ricci5.Kummer.RealGeometry
