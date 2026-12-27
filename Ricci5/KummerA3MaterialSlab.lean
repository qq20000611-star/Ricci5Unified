import Ricci5.KummerA3Differentiation

/-! # Reading continuous sections with no differentiability beyond the two time endpoints -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
variable {U E : Type*} [TopologicalSpace U] [TopologicalSpace E]

variable (s : Slab)
abbrev Section (U E : Type*) [TopologicalSpace U] [TopologicalSpace E] := Field C(U,E)

def closed (s : Slab) := Icc s.lo s.hi
def clip (s : Slab) (t : ℝ) := (projIcc s.lo s.hi s.duration.le t).1

theorem clip_mem (t : ℝ) : clip s t ∈ closed s := (projIcc _ _ s.duration.le t).2

theorem clip_id {t : ℝ} (h : t ∈ closed s) : clip s t = t := by
  rw [clip,projIcc_of_mem s.duration.le h]

theorem clip_open {t : ℝ} (h : t ∈ Ioo s.lo s.hi) : clip s t = t :=
  clip_id _ (Ioo_subset_Icc_self h)

def prolong (q : Section U E) (t z : ℝ) := q (clip s t) z

def Joint (q : Section U E) :=
  ContinuousOn (fun p : (ℝ × ℝ) × U => q p.1.1 p.1.2 p.2)
    {p | p.1.1 ∈ closed s}

theorem prolong_cont {q : Section U E} (h : Joint s q) :
    Continuous (Function.uncurry (prolong s q)) := by
  let φ : (ℝ × ℝ) × U → (ℝ × ℝ) × U :=
    fun p => ((clip s p.1.1,p.1.2),p.2)
  have c : Continuous φ := by
    have k : Continuous (clip s) := continuous_subtype_val.comp continuous_projIcc
    unfold φ
    fun_prop
  have v := h.comp_continuous c (fun p => clip_mem s _)
  exact (ContinuousMap.curry (⟨_,v⟩ : C((ℝ × ℝ) × U,E))).continuous

/-- Only pointwise differentiability in the base and joint continuity
    on the closed slab times the material support are required. -/
structure Rates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Slab) (q qt qz qzz : Section U E) : Prop where
  cont : Joint s q
  time_cont : Joint s qt
  first_cont : Joint s qz
  second_cont : Joint s qzz
  periodic : ∀ t ∈ Ioo s.lo s.hi, ∀ z y, q t (z+s.period) y = q t z y
  first : ∀ t ∈ Ioo s.lo s.hi, ∀ z y, HasDerivAt (fun r => q t r y) (qz t z y) z
  second : ∀ t ∈ Ioo s.lo s.hi, ∀ z y, HasDerivAt (fun r => qz t r y) (qzz t z y) z
  time : ∀ t ∈ Ioo s.lo s.hi, ∀ z y, HasDerivAt (fun r => q r z y) (qt t z y) t

end Fibre

end Ricci5.Kummer.MovingCap
