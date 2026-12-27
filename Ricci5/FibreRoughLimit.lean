import Ricci5.FibreDualSmooth
import Ricci5.FibreRoughWeight

/-! The rough equation and both dual norms pass to a nondegenerate
metric limit at moving points. The Christoffel symbols are differentiated
before taking the limit. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => LocalMetric.partialDeriv
variable {d : ℕ} {ι : Type*} {L : Filter ι}
  {x : ι → CoordinateSpace d} {p : CoordinateSpace d}
  {A : ι → CoordinateSpace d → CoordinateMatrix d} {g : CoordinateSpace d → CoordinateMatrix d}
  {U : ι → CoordinateSpace d → CoordinateSpace d} {b : CoordinateSpace d → CoordinateSpace d}

structure OneFormJetLimit {d : ℕ} {ι : Type*} (L : Filter ι)
    (x : ι → CoordinateSpace d) (p : CoordinateSpace d)
    (U : ι → CoordinateSpace d → CoordinateSpace d) (b : CoordinateSpace d → CoordinateSpace d) : Prop where
  entries : ∀ j, FirstJetLimit L x p (fun u y => U u y j) (fun y => b y j)
  derivatives : ∀ i j, FirstJetLimit L x p
    (fun u y => D (fun z => U u z j) i y) (fun y => D (fun z => b z j) i y)

namespace OneFormJetLimit

theorem grad (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det ≠ 0) (i j : Fin d) :
    FirstJetLimit L x p (fun u y => gradOne (A u) (U u) y i j)
      (fun y => gradOne g b y i j) := by
  unfold gradOne connOne
  apply (B.derivatives i j).sub
  apply FirstJetLimit.sum
  exact fun k _ => (J.christoffel hn k i j).mul (B.entries k)

theorem second (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det ≠ 0) (i k j : Fin d) :
    Tendsto (fun u => nablaTensor (A u) (gradOne (A u) (U u)) (x u) i k j) L
      (𝓝 (nablaTensor g (gradOne g b) p i k j)) := by
  unfold nablaTensor
  refine Tendsto.sub (((B.grad J hn k j).partial_limit i).sub ?_) ?_
  · exact tendsto_finset_sum _ fun l _ =>
      (J.christoffel hn l i k).value.mul (B.grad J hn l j).value
  · exact tendsto_finset_sum _ fun l _ =>
      (J.christoffel hn l i j).value.mul (B.grad J hn k l).value

theorem rough (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det ≠ 0) (j : Fin d) :
    Tendsto (fun u => roughOne (A u) (U u) (x u) j) L (𝓝 (roughOne g b p j)) := by
  unfold roughOne
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro k _
  exact (FirstJetLimit.inv_entry J.entries hn i k).value.mul (B.second J hn i k j)

theorem norm_limit (J : MetricTwoJetLimit L x p A g) (hn : (g p).det≠0)
    {v : ι → CoordinateSpace d} {w : CoordinateSpace d}
    (hv : ∀ j, Tendsto (fun u => v u j) L (𝓝 (w j))) :
    Tendsto (fun u => Dilation.dualLength (A u (x u)) (v u)) L
      (𝓝 (Dilation.dualLength (g p) w)) := by
  simp only [Dilation.dualLength,← Bochner.contract_dot,Bochner.contract]
  apply Tendsto.sqrt
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro k _
  exact (FirstJetLimit.inv_entry J.entries hn i k).value.mul ((hv i).mul (hv k))

theorem length (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det≠0) :
    Tendsto (fun u => Dilation.dualLength (A u (x u)) (U u (x u))) L
      (𝓝 (Dilation.dualLength (g p) (b p))) :=
  norm_limit J hn (v:=fun u => U u (x u)) (w:=b p) fun i => (B.entries i).value

theorem forcing (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det≠0) :
    Tendsto (fun u => Dilation.dualLength (A u (x u)) (roughOne (A u) (U u) (x u))) L
      (𝓝 (Dilation.dualLength (g p) (roughOne g b p))) :=
  norm_limit J hn (v:=fun u => roughOne (A u) (U u) (x u)) (w:=roughOne g b p) (B.rough J hn)

end OneFormJetLimit

end Ricci5.LocalMetric.ShiftedSlice
