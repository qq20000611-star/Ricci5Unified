import Ricci5.KummerPathExtension
import Ricci5.KummerPathMonodromy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm Hopf PathLift
namespace Paths
variable {o : Resolved}

/-- Lifts on the regular locus extend coherently, since the locus is dense. -/
theorem global_sheet (o : Resolved) : ∃ s : Resolved → Sheet o, Lifts id s univ := by
  let := ChartedSpace.locallyPathConnectedSpace C2 Resolved
  obtain ⟨g,hg⟩ := descend o
  choose U h op mem hl agree using extend_near hg
  let H := fun x => h x x
  refine ⟨H,?_⟩
  intro y _
  apply (hl y).local_congr (mem y) EventuallyEq.rfl
  filter_upwards [(op y).mem_nhds (mem y)] with z hz
  change h y z = h z z
  by_contra ne
  apply mem_closure_iff_frequently.mp (regular_dense z)
  filter_upwards [(hl y).same_near (hl z) (x:=z) ⟨hz,mem z⟩,
    (op y).mem_nhds hz,(op z).mem_nhds (mem z)] with w eq h₁ h₂
  exact fun hw => ne (eq.mpr (((agree y) ⟨hw,h₁⟩).symm.trans ((agree z) ⟨hw,h₂⟩)))

theorem resolved_simply_connected : SimplyConnectedSpace Resolved := by
  obtain ⟨_,h⟩ := global_sheet (bolt 0 north)
  exact PathLift.simply_connected h

end Paths
end Ricci5.Kummer.Forms.IndependentMarking
