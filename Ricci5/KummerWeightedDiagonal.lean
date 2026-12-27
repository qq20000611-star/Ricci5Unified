import Ricci5.KummerWeightedInverse

/-! # Converting a joint ultralimit to a sequence on a sigma-compact space -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

variable {X Y₁ : Type*} [TopologicalSpace X] [SigmaCompactSpace X] [PseudoMetricSpace Y₁]
  {Z : X → Y₁} {V₁ : I → X → Y₁}

def Joint (p : Ultrafilter I) (F : I → X → Y₁) (g : X → Y₁) :=
  ∀ x : X, Tendsto (Function.uncurry F) ((p : Filter I) ×ˢ 𝓝 x) (𝓝 (g x))

omit [SigmaCompactSpace X] in
theorem Joint.uniform (a : Joint p V₁ Z) {K : Set X} (c : IsCompact K)
    (e : 0 < ε) : ∀ᶠ i in p, ∀ x ∈ K, dist (V₁ i x) (Z x) < ε := by
  apply sweep c
  intro u x _ t _
  have b := a x
  have h : ∀ᶠ v in (p : Filter I) ×ˢ 𝓝 x, dist (V₁ v.1 v.2) (Z x) < ε/2 :=
    b.eventually (ball_mem_nhds _ (half_pos e))
  obtain ⟨A,j,D,d,g⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [t.eventually d,j] with i m l
  have q : Tendsto (fun n => V₁ n (u i)) p (𝓝 (Z (u i))) :=
    (a (u i)).comp (tendsto_id.prodMk tendsto_const_nhds)
  have v : dist (Z (u i)) (Z x) ≤ ε/2 :=
    le_of_tendsto (q.dist tendsto_const_nhds) (Eventually.mono j fun n y =>
      (show dist (V₁ n (u i)) (Z x) < ε/2 from g (show (n,u i) ∈ A ×ˢ D from ⟨y,m⟩)).le)
  exact (dist_triangle _ (Z x) _).trans_lt ((add_lt_add_of_lt_of_le
    (show dist (V₁ i (u i)) (Z x) < ε/2 from g (show (i,u i) ∈ A ×ˢ D from ⟨l,m⟩))
    ((dist_comm _ _).trans_le v)).trans_eq (add_halves _))

theorem Joint.diagonal (a : Joint p V₁ Z) {P : I → Prop} (h : ∀ᶠ i in p, P i) :
    ∃ u : ℕ → I, (∀ n, P (u n)) ∧ ∀ x, Tendsto (fun n => V₁ (u n) x) atTop (𝓝 (Z x)) := by
  have pick (n : ℕ) := (h.and (a.uniform (isCompact_compactCovering X n)
    (show 0 < 1/((n:ℝ)+1) by positivity))).exists
  choose u b d using pick
  refine ⟨u,b,fun x => Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  obtain ⟨N,m⟩ := exists_mem_compactCovering x
  filter_upwards [eventually_ge_atTop N,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds e)] with n i j using (d n x (compactCovering_subset X i m)).trans j

end Ricci5.Weighted
