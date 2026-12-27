import Ricci5.KummerPairedKernel
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Normed.Module.Connected

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Gluing primitives on cylinders using a common transverse slice. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open Metric

def PrimitiveOn (w : One C2 ℝ) (s : Set C2) (f : C2 → ℝ) :=
  ∀ x ∈ s, HasFDerivAt f (w x) x

def ClosedOn (w : One C2 ℝ) (s : Set C2) :=
  ∀ x ∈ s, DifferentiableAt ℝ w x ∧ dOne w x = 0

theorem convex_primitive {w : One C2 ℝ} {s U : Set C2} (hw : ClosedOn w s)
    (ho : IsOpen U) (hc : Convex ℝ U) (hs : U ⊆ s) : ∃ f, PrimitiveOn w U f := by
  apply hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun x hx => (hw x (hs hx)).1.differentiableWithinAt)
  intro x hx u v
  obtain ⟨hd,h⟩ := hw x (hs hx)
  apply sub_eq_zero.mp
  rw [←dOne_apply hd,h]
  rfl

theorem primitive_match {w : One C2 ℝ} {U V : Set C2} {f g : C2 → ℝ}
    (hf : PrimitiveOn w U f) (hg : PrimitiveOn w V g)
    (ho : IsOpen (U ∩ V)) (hc : IsPreconnected (U ∩ V)) :
    ∃ c : ℝ, ∀ x ∈ U ∩ V, f x = g x + c :=
  ho.exists_eq_add_of_fderiv_eq hc
    (fun x hx => (hf x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx.1).fderiv.trans (hg x hx.2).fderiv.symm)

theorem glue_primitives {w : One C2 ℝ} {U V : Set C2} (hu : IsOpen U) (hv : IsOpen V)
    (hc : IsPreconnected (U ∩ V)) (h₁ : ∃ f, PrimitiveOn w U f) (h₂ : ∃ g, PrimitiveOn w V g) :
    ∃ f, PrimitiveOn w (U ∪ V) f := by
  classical
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₂
  obtain ⟨c,hc⟩ := primitive_match hf hg (hu.inter hv) hc
  let F := fun x => if x ∈ U then f x else g x + c
  refine ⟨F,?_⟩
  intro x hx
  rcases hx with h|h
  · apply (hf x h).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds h] with z hz
    simp [F,hz]
  apply ((hg x h).add_const c).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds h] with z hz
  by_cases ht : z ∈ U
  · simpa [F,ht] using hc z ⟨ht,hz⟩
  simp [F,ht]

/-- Each cylinder meets the reference slice, also on every nonempty
pairwise overlap. The common normalization fixes the additive constants. -/
theorem primitive_tubes {w : One C2 ℝ} {s T A : Set C2} (hw : ClosedOn w s)
    (ot : IsOpen T) (ct : Convex ℝ T) (st : T ⊆ s)
    (U : A → Set C2) (op : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i))
    (inc : ∀ i, U i ⊆ s) (inside : ∀ i, U i ⊆ A) (own : ∀ i, i.val ∈ U i)
    (hit : ∀ i j, (U i ∩ U j).Nonempty → (U i ∩ U j ∩ T).Nonempty) :
    ∃ f, PrimitiveOn w A f := by
  classical
  obtain ⟨g,hg⟩ := convex_primitive hw ot ct st
  choose f hf using fun i => convex_primitive hw (op i) (cv i) (inc i)
  choose c hc using fun i => primitive_match hg (hf i) (ot.inter (op i))
    (ct.inter (cv i)).isPreconnected
  let F (i : A) (x : C2) := f i x + c i
  have hf' (i : A) : PrimitiveOn w (U i) (F i) := fun x hx => (hf i x hx).add_const _
  have match' (i j : A) (x) (hx : x ∈ U i ∩ U j) : F i x = F j x := by
    obtain ⟨z,⟨hi,hj⟩,ht⟩ := hit i j ⟨x,hx⟩
    obtain ⟨b,hb⟩ := primitive_match (hf' i) (hf' j) ((op i).inter (op j))
      ((cv i).inter (cv j)).isPreconnected
    have he : F i z = F j z := (hc i z ⟨ht,hi⟩).symm.trans (hc j z ⟨ht,hj⟩)
    have bz := hb z ⟨hi,hj⟩
    have bx := hb x hx
    linarith
  let H (x : C2) := if h : x ∈ A then F ⟨x,h⟩ x else 0
  refine ⟨H,?_⟩
  intro x hx
  let i : A := ⟨x,hx⟩
  apply (hf' i x (own i)).congr_of_eventuallyEq
  filter_upwards [(op i).mem_nhds (own i)] with z hz
  have h := inside i hz
  unfold H
  rw [dite_eq_left h]
  exact match' _ i z ⟨own _,hz⟩

end Ricci5.Kummer.Forms.IndependentMarking
