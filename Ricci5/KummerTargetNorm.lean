import Ricci5.KummerTargetBounds
import Ricci5.KummerWeightAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted target norm on a fixed choice of scaled balls. The
infimum is attained because each defining pointwise test is closed in
the common bound and the local regularity is independent of its value. -/
noncomputable section
open Set Function Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν α δ F : ℝ}
  {f : OneForm}

private def targetCarrier (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ) :
    Submodule ℝ OneForm where
  carrier := {f | ∃ F, TargetBound P patch ν α δ F f}
  zero_mem' := ⟨0,TargetBound.zero P patch ν α δ⟩
  add_mem' := by
    rintro f g ⟨F,h⟩ ⟨G,k⟩
    exact ⟨_,h.add k⟩
  smul_mem' := by
    rintro t f ⟨F,h⟩
    exact ⟨_,h.smul t⟩

/-- Covectors with a common weighted and local second-order bound. -/
def WeightedC2 (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ) : Type :=
  ↥(targetCarrier P patch ν α δ)

namespace WeightedC2

instance : AddCommGroup (WeightedC2 P patch ν α δ) :=
  inferInstanceAs (AddCommGroup ↥(targetCarrier P patch ν α δ))

instance : Module ℝ (WeightedC2 P patch ν α δ) :=
  inferInstanceAs (Module ℝ ↥(targetCarrier P patch ν α δ))

def toForm : WeightedC2 P patch ν α δ →ₗ[ℝ] OneForm :=
  (targetCarrier P patch ν α δ).subtype

theorem toForm_injective (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ) :
    Injective (toForm (P:=P) (patch:=patch) (ν:=ν) (α:=α) (δ:=δ)) :=
  (targetCarrier P patch ν α δ).subtype_injective

def ofBound (h : TargetBound P patch ν α δ F f) : WeightedC2 P patch ν α δ :=
  (⟨f,F,h⟩ : ↥(targetCarrier P patch ν α δ))

@[simp] theorem toForm_ofBound (h : TargetBound P patch ν α δ F f) :
    toForm (ofBound h) = f := rfl

private def bounds (a : WeightedC2 P patch ν α δ) : Set ℝ :=
  {F | TargetBound P patch ν α δ F (toForm a)}

private theorem inhabited (a : WeightedC2 P patch ν α δ) : (bounds a).Nonempty :=
  (show ↥(targetCarrier P patch ν α δ) from a).property

private def size (a : WeightedC2 P patch ν α δ) := sInf (bounds a)

private theorem upper {a : WeightedC2 P patch ν α δ}
    (h : TargetBound P patch ν α δ F (toForm a)) : size a ≤ F :=
  csInf_le (s:=bounds a) ⟨0,fun _ b => TargetBound.nonneg b⟩ h

private theorem size_bound (a : WeightedC2 P patch ν α δ) :
    TargetBound P patch ν α δ (size a) (toForm a) := by
  obtain ⟨B,hB⟩ := inhabited a
  have ne := inhabited a
  refine ⟨le_csInf ne (fun _ h => TargetBound.nonneg h),
    fun y => le_csInf ne (fun _ h => TargetBound.sup h y),?_⟩
  intro y r hr
  have test {b : ℝ} (h : b ∈ bounds a) :=
    TargetBound.localBound h y r hr
  refine ⟨fun x hx => le_csInf ne (fun _ h => (test h).value x hx),
    (test hB).reg,fun x hx => le_csInf ne (fun _ h => (test h).grad x hx),
    fun x hx => le_csInf ne (fun _ h => (test h).second x hx),?_⟩
  intro x hx z hz
  rcases (Real.rpow_nonneg (show 0 ≤ dist x z from dist_nonneg) α).eq_or_lt with he | hp
  · have e := (test hB).osc x hx z hz
    rw [← he,mul_zero] at e ⊢
    exact e
  · exact (div_le_iff₀ hp).mp (le_csInf ne fun _ h =>
      (div_le_iff₀ hp).mpr ((test h).osc x hx z hz))

private theorem zero_size : size (0 : WeightedC2 P patch ν α δ) = 0 := by
  refine le_antisymm (upper ?_) (size_bound _).nonneg
  rw [map_zero]
  exact TargetBound.zero P patch ν α δ

private theorem add_size (a b : WeightedC2 P patch ν α δ) :
    size (a+b) ≤ size a + size b := by
  apply upper
  rw [map_add]
  exact (size_bound a).add (size_bound b)

private theorem smul_size (t : ℝ) (a : WeightedC2 P patch ν α δ) :
    size (t • a) ≤ |t| * size a := by
  apply upper
  rw [map_smul]
  exact (size_bound a).smul t

private def targetNorm (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ) :
    AddGroupNorm (WeightedC2 P patch ν α δ) where
  toFun := size
  map_zero' := zero_size
  add_le' := add_size
  neg' := by
    have le (a : WeightedC2 P patch ν α δ) : size (-a) ≤ size a := by
      simpa using smul_size (-1) a
    exact fun a => le_antisymm (le a) (by simpa using le (-a))
  eq_zero_of_map_eq_zero' := by
    intro a h
    have bound := (size_bound a).sup
    rw [h] at bound
    apply toForm_injective P patch ν α δ
    rw [map_zero]
    exact (weight_zero_iff P _ _).mp bound

instance : NormedAddCommGroup (WeightedC2 P patch ν α δ) :=
  (targetNorm P patch ν α δ).toNormedAddCommGroup

instance : NormedSpace ℝ (WeightedC2 P patch ν α δ) where
  norm_smul_le t a := by
    rw [Real.norm_eq_abs]
    exact smul_size t a

theorem norm_eq (a : WeightedC2 P patch ν α δ) :
    ‖a‖ = sInf {F : ℝ | TargetBound P patch ν α δ F (toForm a)} := rfl

theorem ofBound_norm_le (h : TargetBound P patch ν α δ F f) : ‖ofBound h‖ ≤ F :=
  upper (a:=ofBound h) h

theorem bound (a : WeightedC2 P patch ν α δ) :
    TargetBound P patch ν α δ ‖a‖ (toForm a) := size_bound a

theorem norm_le_iff (a : WeightedC2 P patch ν α δ) {B : ℝ} :
    ‖a‖ ≤ B ↔ TargetBound P patch ν α δ B (toForm a) :=
  ⟨fun le => a.bound.mono le,fun h => upper h⟩

end WeightedC2
end Ricci5.Kummer.RealGeometry
