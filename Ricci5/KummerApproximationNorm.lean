import Ricci5.KummerApproximationAlgebra
import Ricci5.KummerApproximationTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A norm on the space of pointwise limits of bounded smooth approximations.
The topology is given by the infimum of the admissible uniform bounds.
The infimum need not be attained by a chosen approximating sequence. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α F G : ℝ}
  {lo : 0 < ν} {ha : 0 < α} {hb : α < 1} {f g : OneForm}

theorem BoundedApproximation.mono (h : BoundedApproximation P lo ha hb F f) (le : F ≤ G) :
    BoundedApproximation P lo ha hb G f := by
  obtain ⟨a,b,l⟩ := h
  exact ⟨a,fun n => (b n).trans le,l⟩

theorem BoundedApproximation.zero (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α)
    (hb : α < 1) : BoundedApproximation P lo ha hb 0 0 := by
  refine ⟨fun _ => 0,fun _ => ((sourceSize_zero_iff lo ha hb _).mpr rfl).le,?_⟩
  intro y w
  simp only [read_zero]
  exact tendsto_const_nhds

theorem BoundedApproximation.add (h : BoundedApproximation P lo ha hb F f)
    (k : BoundedApproximation P lo ha hb G g) :
    BoundedApproximation P lo ha hb (F+G) (f+g) := by
  have neg (w : OneForm) : (-1 : ℝ) • w = -w := by
    funext p
    apply ContinuousLinearMap.ext
    intro z
    exact neg_one_smul ℝ (w p z)
  simpa [neg] using h.sub (k.smul (-1))

private def sourceCarrier (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Submodule ℝ OneForm where
  carrier := {f | ∃ F, BoundedApproximation P lo ha hb F f}
  zero_mem' := ⟨0,BoundedApproximation.zero P lo ha hb⟩
  add_mem' := by
    rintro f g ⟨F,h⟩ ⟨G,k⟩
    exact ⟨_,h.add k⟩
  smul_mem' := by
    rintro t f ⟨F,h⟩
    exact ⟨_,h.smul t⟩

/-- Data with a bounded smooth approximation, equipped with their own norm. -/
def ApproxSource (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) : Type :=
  ↥(sourceCarrier P lo ha hb)

namespace ApproxSource

instance : AddCommGroup (ApproxSource P lo ha hb) :=
  inferInstanceAs (AddCommGroup ↥(sourceCarrier P lo ha hb))

instance : Module ℝ (ApproxSource P lo ha hb) :=
  inferInstanceAs (Module ℝ ↥(sourceCarrier P lo ha hb))

def toForm : ApproxSource P lo ha hb →ₗ[ℝ] OneForm :=
  (sourceCarrier P lo ha hb).subtype

theorem toForm_injective (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Injective (toForm (P:=P) (lo:=lo) (ha:=ha) (hb:=hb)) :=
  (sourceCarrier P lo ha hb).subtype_injective

def ofBound (h : BoundedApproximation P lo ha hb F f) : ApproxSource P lo ha hb :=
  (⟨f,F,h⟩ : ↥(sourceCarrier P lo ha hb))

@[simp] theorem toForm_ofBound (h : BoundedApproximation P lo ha hb F f) :
    toForm (ofBound h) = f := rfl

private def bounds (a : ApproxSource P lo ha hb) : Set ℝ :=
  {F | BoundedApproximation P lo ha hb F (toForm a)}

private theorem inhabited (a : ApproxSource P lo ha hb) : (bounds a).Nonempty :=
  (show ↥(sourceCarrier P lo ha hb) from a).property

private def size (a : ApproxSource P lo ha hb) := sInf (bounds a)

private theorem upper {a : ApproxSource P lo ha hb}
    (h : BoundedApproximation P lo ha hb F (toForm a)) : size a ≤ F :=
  csInf_le (s:=bounds a) ⟨0,fun _ b => BoundedApproximation.tests b |>.1⟩ h

private theorem val_bound (a : ApproxSource P lo ha hb) :
    atWeight (geometry P) (ν+2) (toForm a) (size a) :=
  fun y => le_csInf (inhabited a) fun _ b => (BoundedApproximation.tests b).2.1 y

private theorem zero_size : size (0 : ApproxSource P lo ha hb) = 0 := by
  refine le_antisymm (upper ?_) (le_csInf (inhabited _) (fun _ b =>
    (BoundedApproximation.tests b).1))
  rw [map_zero]
  exact BoundedApproximation.zero P lo ha hb

private theorem add_size (a b : ApproxSource P lo ha hb) :
    size (a+b) ≤ size a + size b := by
  apply sub_le_iff_le_add.mp
  refine le_csInf (inhabited a) ?_
  intro F hf
  rw [sub_le_iff_le_add, add_comm F, ← sub_le_iff_le_add]
  refine le_csInf (inhabited b) ?_
  intro G hg
  apply sub_le_iff_le_add.mpr
  rw [add_comm G F]
  apply upper
  rw [map_add]
  exact BoundedApproximation.add hf hg

private theorem smul_size (t : ℝ) (a : ApproxSource P lo ha hb) :
    size (t • a) ≤ |t| * size a := by
  by_cases ht : t = 0
  · simp [ht,zero_size]
  rw [mul_comm,← div_le_iff₀ (abs_pos.mpr ht)]
  apply le_csInf (inhabited a)
  intro F h
  rw [div_le_iff₀ (abs_pos.mpr ht),mul_comm]
  apply upper
  rw [map_smul]
  exact BoundedApproximation.smul h t

private def sourceNorm (P : BackgroundScale) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    AddGroupNorm (ApproxSource P lo ha hb) where
  toFun := size
  map_zero' := zero_size
  add_le' := add_size
  neg' := by
    have le (a : ApproxSource P lo ha hb) : size (-a) ≤ size a := by
      simpa using smul_size (-1) a
    exact fun a => le_antisymm (le a) (by simpa using le (-a))
  eq_zero_of_map_eq_zero' := by
    intro a h
    have bound := val_bound a
    rw [h] at bound
    apply toForm_injective P lo ha hb
    rw [map_zero]
    exact (weight_zero_iff P _ _).mp bound

instance : NormedAddCommGroup (ApproxSource P lo ha hb) :=
  (sourceNorm P lo ha hb).toNormedAddCommGroup

instance : NormedSpace ℝ (ApproxSource P lo ha hb) where
  norm_smul_le t a := by
    rw [Real.norm_eq_abs]
    exact smul_size t a

theorem norm_eq (a : ApproxSource P lo ha hb) :
    ‖a‖ = sInf {F : ℝ | BoundedApproximation P lo ha hb F (toForm a)} := rfl

theorem ofBound_norm_le (h : BoundedApproximation P lo ha hb F f) : ‖ofBound h‖ ≤ F :=
  upper (a:=ofBound h) h

theorem approx (a : ApproxSource P lo ha hb) {F : ℝ} (gt : ‖a‖ < F) :
    BoundedApproximation P lo ha hb F (toForm a) := by
  obtain ⟨B,hb,hB⟩ := exists_lt_of_csInf_lt (inhabited a) gt
  exact BoundedApproximation.mono hb hB.le

theorem weight (a : ApproxSource P lo ha hb) :
    atWeight (geometry P) (ν+2) (toForm a) ‖a‖ := val_bound a

theorem charts (a : ApproxSource P lo ha hb) :
    SourceCharts P ν α (toForm a) ‖a‖ := by
  apply (forcingBound_iff_samples (norm_nonneg a)).mpr
  intro t
  apply le_csInf (inhabited a)
  intro F h
  have tests := BoundedApproximation.tests h
  exact (forcingBound_iff_samples tests.1).mp tests.2.2 t

private theorem const_approx (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    BoundedApproximation P lo ha hb (sourceSize P lo ha hb (read_smooth u)) (readForm u) :=
  ⟨fun _ => u,fun _ => le_rfl,fun _ _ => tendsto_const_nhds⟩

/-- The original smooth source embeds without a change of size. -/
def ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    Covector P →ₗ[ℝ] ApproxSource P lo ha hb where
  toFun u := ofBound (const_approx lo ha hb u)
  map_add' u v := by
    apply toForm_injective P lo ha hb
    rw [map_add]
    exact readForm_add u v
  map_smul' t u := by
    apply toForm_injective P lo ha hb
    simp only [RingHom.id_apply,map_smul]
    exact readForm_smul t u

@[simp] theorem toForm_ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    toForm (ofSmooth lo ha hb u) = readForm u := rfl

@[simp] theorem norm_ofSmooth (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) (u : Covector P) :
    ‖ofSmooth lo ha hb u‖ = sourceSize P lo ha hb (read_smooth u) := by
  refine le_antisymm (ofBound_norm_le (const_approx lo ha hb u)) ?_
  let a := ofSmooth lo ha hb u
  exact (sourceSize_tests lo ha hb u).mpr ⟨norm_nonneg a,a.weight,a.charts⟩

end ApproxSource
end Ricci5.Kummer.RealGeometry
