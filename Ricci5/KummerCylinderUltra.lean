import Ricci5.KummerCylinderLimit

/-! # A pointwise ultralimit is a joint limit under a uniform local modulus -/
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

variable {p : Ultrafilter I} {β : ℝ}

theorem ultra_compact {X : Type*} [TopologicalSpace X] {S : Set X} {u : I → X}
    (c : IsCompact S) (e : ∀ᶠ i in p, u i ∈ S) : ∃ x ∈ S, Tendsto u p (𝓝 x) := by
  have t := c.ultrafilter_le_nhds (p.map u)
  rw [Ultrafilter.coe_map,le_principal_iff] at t
  exact t e

def limit (l : Filter I) (f : I → Field) (z : Y) := l.limUnder (fun i => f i z)

theorem ultra_bdd {d : I → ℝ} (e : ∀ᶠ i in p, |d i| ≤ M) :
    Tendsto d p (𝓝 ((p : Filter I).limUnder d)) := by
  obtain ⟨x,_,h⟩ := ultra_compact (u:=d) (isCompact_Icc (a:=-M) (b:=M))
    (e.mono fun _ b => abs_le.mp b)
  exact tendsto_nhds_limUnder ⟨x,h⟩

theorem Controlled.point (c : Controlled p T β f z) (m : z ∈ slab T) :
    Tendsto (fun i => f i z) p (𝓝 (limit p f z)) := by
  obtain ⟨D,d,M,_,b⟩ := c
  exact ultra_bdd (M:=M) (b.mono fun _ h => h.1 z (mem_of_mem_nhdsWithin m d))

theorem Controlled.joint_of_tendsto (c : Controlled l T β f z) (m : z ∈ slab T)
    (a : 0 < β) (e : Tendsto (fun i => f i z) l (𝓝 (F z))) : Converges l T f F z := by
  obtain ⟨D,d,M,_,b⟩ := c
  rw [Upgrade.Converges,Metric.tendsto_nhds]
  intro ε v
  have w := half_pos v
  obtain ⟨r,u,j⟩ := small_modulus a M w
  have y : ball z (min r (r^2)) ∈ 𝓝[slab T] z :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))
  filter_upwards [joint_snd.eventually d,joint_snd.eventually y,joint_fst.eventually b,
    joint_fst.eventually (e.eventually (ball_mem_nhds _ w))] with i h g k q
  refine (dist_triangle _ (f i.1 z) _).trans_lt ((add_lt_add ?_ q).trans_eq (add_halves _))
  rw [Real.dist_eq]
  exact (k.2 (mem_of_mem_nhdsWithin m d) h u (near_of_dist g)).trans_lt j

theorem Controlled.converges (c : Controlled p T β f z) (m : z ∈ slab T)
    (a : 0 < β) : Converges p T f (limit p f) z :=
  c.joint_of_tendsto m a (c.point m)

end Ricci5.Cylinder
