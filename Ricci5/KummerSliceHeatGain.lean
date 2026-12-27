import Ricci5.KummerSliceHeatPrefix

/-! # Short-time estimate for first-order feedback on a compact base -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable [T2Space X] {R : Section X J → Section X J} (c : Cover S B)
  {P : c.Index → Tower} {b : ℝ}

def effect (R : Section X J → Section X J) (U : c.Index → Tower) :=
  localize T (c.encode (R (c.build U)))

theorem Feedback.bound (h : Feedback S R) (k : Fraction α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sample c.Index T α,
      Source u.t α (C * (samples c.Index T α).size u)
        (localize u.t (c.encode (R (c.build u.U)))) := by
  have a := h.bounded (build c (P:=fun s : Sample c.Index T α => s.U) k (sample_first _ _ _))
  choose M p q using fun i => encode c k a i
  obtain ⟨N,g⟩ := (finite_range M).bddAbove
  let C := max 0 N
  have j : 0 ≤ C := le_max_left _ _
  refine ⟨C,j,fun u => ?_⟩
  have w := (samples c.Index T α).nn u
  have e := mul_nonneg j w
  refine ⟨e,fun i => extend_rough k e ?_ ?_⟩
  · exact (q i u).1.mono (mul_le_mul_of_nonneg_right ((g (mem_range_self i)).trans (le_max_right _ _)) w)
  exact (q i u).2.mono (mul_le_mul_of_nonneg_right ((g (mem_range_self i)).trans (le_max_right _ _)) w)

omit [T2Space X] in
theorem earlier_source (h : ∀ u : Sample c.Index T α,
    Source u.t α (C * (samples c.Index T α).size u) (localize u.t (c.encode (R (c.build u.U)))))
    (r : Range T α δ b) (q : Prefix T α δ M P) (g : t ∈ Icc 0 T) :
    Source t α (gain δ t * (C*factor α δ*M)) (localize t (c.encode (R (c.build P)))) := by
  rw [show gain δ t * (C*factor α δ*M) = C*(factor α δ*(gain δ t*M)) by ring]
  exact h ⟨P,b,δ,M,t,r,q,g⟩

theorem localize_twice {I : Type} (g : t ≤ T) (f : I → Field) :
    localize t (localize T f) = localize t f := by
  funext i z
  by_cases x : z ∈ slab t
  · simp only [localize,ext_eq _ x,ext_eq _ (show z ∈ slab T from ⟨x.1,x.2.trans g⟩)]
  simp only [localize,ext_out _ x]

end Ricci5.SliceHeat
