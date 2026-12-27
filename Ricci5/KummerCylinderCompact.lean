import Ricci5.KummerCylinderSweep

/-! # Vanishing of the full scaled norm on compact subsets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

theorem pair_limit (k : Fraction α) (v : 0 < ε) (c : Vanishing l T α f z) (d : Vanishing l T α f y)
    {x u : I → Y} (a : Tendsto x l (𝓝[slab T] z)) (b : Tendsto u l (𝓝[slab T] y)) :
    ∀ᶠ i in l, Pair (tower T (f i)) α ε (x i) (u i) := by
  by_cases eq : y = z
  · subst y
    obtain ⟨D,m,h⟩ := c _ v
    filter_upwards [h,a.eventually m,b.eventually m] with i w e r using pairs.mp w _ e _ r
  let δ := min (dist y z/2) 1
  have j := dist_pos.mpr eq
  have w : 0 < δ := lt_min (half_pos j) one_pos
  have h : δ < dist y z := (min_le_left _ _).trans_lt (half_lt_self j)
  have q := (b.mono_right nhdsWithin_le_nhds).dist (a.mono_right nhdsWithin_le_nhds)
  have e : 0 < ε*δ^(1+α)/2 := by positivity
  filter_upwards [q.eventually (le_mem_nhds h),c.sample e a,d.sample e b] with i m x₀ u₀
    using far k v w (min_le_right _ _) m x₀ u₀

theorem compact_norm (k : Fraction α) (v : 0 < ε) (c : IsCompact D) (d : D ⊆ slab T)
    (h : ∀ y ∈ D, Vanishing p T α f y) :
    ∀ᶠ i in p, Whole D (tower T (f i)) 2 α ε := by
  have j : ∀ᶠ i in p, ∀ u ∈ D ×ˢ D, Pair (tower T (f i)) α ε u.1 u.2 := by
    apply sweep (c.prod c)
    intro u w m t a
    exact pair_limit k v (h _ m.1) (h _ m.2)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.comp t,a.mono fun _ j => d j.1⟩)
      (tendsto_nhdsWithin_iff.mpr ⟨continuousAt_snd.tendsto.comp t,a.mono fun _ j => d j.2⟩)
  exact j.mono fun _ b => pairs.mpr fun x e y l => b (x,y) ⟨e,l⟩

theorem compact_schauder [Fintype J] (k : Fraction α) (t : 0 < T) (s : T ≤ 1)
    (v : 0 < ε) (c : IsCompact D) (d : D ⊆ slab T)
    (a : ∀ x ∈ D, ∀ j, Envelope p T α (u j) x)
    (e : ∀ x ∈ D, ∀ j, fieldLimit p u j =ᶠ[𝓝[slab T] x] 0)
    (b : ∀ x ∈ D, OperatorBound p T α q x) (r : ∀ x ∈ D, OperatorLimit p T q Q x)
    (w : ∀ x ∈ D, pos Q x) (i : ∀ x ∈ D, ∀ j, Admissible p T (u j) x)
    (o : ∀ x ∈ D, ∀ j, Decays p T α (fun n => (q n).act T (fun c => u c n) j) x) :
    ∀ᶠ n in p, ∀ j, Whole D (tower T (u j n)) 2 α ε :=
  eventually_all.mpr fun j => compact_norm k v c d fun x m =>
    schauder k t s (a x m) (e x m) (b x m) (r x m) (w x m) j (i x m j) (o x m j)

end Ricci5.Cylinder
