import Ricci5.KummerA6WeakSystem
import Ricci5.KummerA6Exponent

/-! # Uniqueness from the initial trace for local distributional solutions -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Divergence
open Young
open scoped RealInnerProductSpace
variable {H J Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {a b t γ C D η M N : ℝ} {ι : J →L[ℝ] H} {G : J →L[ℝ] Z} {u v : ℝ → J}

variable {L : System J H Z}

theorem Regular.restrict {s r : ℝ} (k : Regular L a b) (l : a ≤ s) (m : r ≤ b) :
    Regular L s r :=
  have z := Icc_subset_Icc l m
  ⟨k.principal.mono z,k.drift.mono z,k.potential.mono z,k.source.mono z⟩

theorem Solution.squares (q : Solution L a b u) (r : Solution L a b v)
    (k : Regular L a b) (i : t ∈ Ioo a b) :
    HasDerivAt (fun s => ‖L.inc (u s - v s)‖^2)
      (2 * (L.rhs u t - L.rhs v t) (u t-v t)) t := by
  obtain ⟨α,C,p,h⟩ := q.time
  obtain ⟨β,D,m,g⟩ := r.time
  have d := lt_min h.pos g.pos
  exact q.deriv r k i (by rcases le_total α β with e|e
                          · rwa [min_eq_left e]
                          · rwa [min_eq_right e])
    (h.weaken d (min_le_left _ _)) (g.weaken d (min_le_right _ _))

/-- Local solutions need only be continuous in the energy norm at the two ends. -/
structure Local (L : System J H Z) (a b : ℝ) (u : ℝ → J) : Prop where
  trace : ContinuousOn (L.inc ∘ u) (Icc a b)
  compact : ∀ s r : ℝ, a < s → s < r → r < b → Solution L s r u

theorem Elliptic.initial (h : Elliptic L a b η) (k : Regular L a b)
    (p : ContinuousOn (L.inc ∘ u) (Icc a b)) (q : ContinuousOn (L.inc ∘ v) (Icc a b))
    (e : u a = v a) (j : ∀ t ∈ Ioo a b, HasDerivAt (fun s => ‖L.inc (u s - v s)‖^2)
      (2 * (L.rhs u t - L.rhs v t) (u t-v t)) t) :
    EqOn u v (Icc a b) := by
  obtain ⟨K,w⟩ := h.difference k
  have c : ContinuousOn (fun s => ‖L.inc (u s - v s)‖^2) (Icc a b) := by
    simp only [map_sub]
    exact (p.sub q).norm.pow 2
  have z := Time.zero (M:=2*K) c (by simp [e]) j (fun t i => by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← real_inner_self_eq_norm_sq]
    exact w u v t i)
  intro t i
  have l : L.inc (u t - v t) = 0 := norm_eq_zero.mp (by
    have m := z t i
    nlinarith only [m])
  exact sub_eq_zero.mp (L.inj (l.trans (map_zero _).symm))

theorem Elliptic.local_unique (h : Elliptic L a b η) (k : Regular L a b)
    (q : Local L a b u) (r : Local L a b v) (e : u a = v a) :
    EqOn u v (Icc a b) := by
  apply h.initial k q.trace r.trace e
  intro t i
  obtain ⟨x,l,m⟩ := exists_between i.1
  obtain ⟨y,s,p⟩ := exists_between i.2
  exact (q.compact x y l (m.trans s) p).squares (r.compact x y l (m.trans s) p)
    (k.restrict l.le p.le) ⟨m,s⟩

theorem Elliptic.unique (h : Elliptic L a b η) (k : Regular L a b)
    (q : Solution L a b u) (r : Solution L a b v) (e : u a = v a) :
    EqOn u v (Icc a b) :=
  h.initial k (L.inc.continuous.comp_continuousOn q.strong)
    (L.inc.continuous.comp_continuousOn r.strong) e (fun _ i => q.squares r k i)

end Divergence

end Ricci5.A6
