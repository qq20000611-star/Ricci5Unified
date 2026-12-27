import Ricci5.KummerSliceHeatGain

/-! # Parabolic solvability with bounded nonlocal first-order feedback -/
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

theorem Feedback.lower (h : Feedback S R) (k : Fraction α) (t : 0 < T) :
    Lower T α (effect c R) := by
  obtain ⟨C,p,q⟩ := h.bound c k
  intro ε e
  have w := (factor_lim k).const_mul C
  rw [mul_zero] at w
  filter_upwards [w.eventually (gt_mem_nhds e)] with δ d
  intro b r
  have j := mul_nonneg p (factor_nn α r.pos)
  refine ⟨C*factor α δ,d.le,r,j,?_,?_⟩
  · intro M P v
    refine ⟨mul_nonneg j v.1,earlier_source c q r v (right_mem_Icc.mpr t.le),fun s m => ?_⟩
    rw [effect,localize_twice m.2]
    exact earlier_source c q r v m
  intro M N P Q a f
  have y := h.sub (c.strong k t (a.2 _ (right_mem_Icc.mpr t.le)))
    (c.strong k t (f.2 _ (right_mem_Icc.mpr t.le)))
  funext i z
  by_cases m : z ∈ slab T
  · simp only [Pi.sub_apply,effect,localize,ext_eq _ m,build_sub,encode_eqOn c y _ m,c.encode_sub]
  simp only [Pi.sub_apply,effect,localize,ext_out _ m,sub_zero]

variable [CompactSpace X]

theorem exists_solution (h : Feedback S R) (k : Fraction α) (t : 0 < T)
    (e : Coherent S) {f : Section X J} (b : Cover.Forcing S f) :
    ∃ u, Solution S (f + R u) u ∧ Strong S u := by
  have j : 0 < T + 1 := by positivity
  obtain ⟨d⟩ := cover S k j
  obtain ⟨U,_,q,a⟩ := d.solve_extra e k t j (by nlinarith) b
    (fun V => R (d.build V)) (h.lower d k t) (fun _ _ _ m => ext_eq _ m)
  exact ⟨_,a,d.strong k t q⟩

theorem inverse {A : Parabolic X J T α} (h : Feedback A.atlas R) (e : A.Compatible)
    (k : Fraction α) (t : 0 < T) {f : Section X J} (q : A.Source f) :
    ∃ u, (∀ x, u (0,x) = 0) ∧ A.Solves (f + R u) u := by
  obtain ⟨v,b,a⟩ := exists_solution h k t (A.coherent e) (A.forcing q)
  exact ⟨v,b.zero,A.from_atlas b a k⟩

end Ricci5.SliceHeat
