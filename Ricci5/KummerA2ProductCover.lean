import Ricci5.KummerA2ProductCell

/-! # The single-axis and simultaneous weighted problems on the same product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

def central : Cover :=
  let D := bounded L p
  let r := separated L c
  Cover.single (periods L c) D.choose r.choose D.choose_spec.1 D.choose_spec.2
    r.choose_spec.1 r.choose_spec.2

theorem stable : (central L p).Stable := by
  rintro v ⟨⟨k,h⟩,m⟩
  exact ⟨⟨k,by simp [reflectSign,h]⟩,by rw [tail_reflect]; exact L.neg_mem m⟩

def simultaneous : Cover := (central L p).allAxes (stable L p)

theorem simultaneous_stable : (simultaneous L p).Stable := stable L p

@[simp] theorem group : (simultaneous L p).Λ = periods L c := rfl

theorem marks (x : E) : x ∈ (simultaneous L p).marks ↔ tail x + tail x ∈ L :=
  vertical L c x

theorem zero (x : E) :
    (simultaneous L p).radius.ρ x = 0 ↔ tail x + tail x ∈ L :=
  ((central L p).fixed_iff _ x).trans (vertical L c x)

theorem central_zero (x : E) : (central L p).radius.ρ x = 0 ↔ tail x ∈ L := by
  rw [Cover.zero_iff]
  constructor
  · rintro ⟨v,⟨_,t⟩,u,rfl⟩
    rw [map_add,show tail (axisPt u) = 0 from by ext i; simp [axisPt,e],zero_add]
    exact t
  intro t
  refine ⟨normalPart x,⟨⟨0,by simp [normal_apply]⟩,?_⟩,x 0,by unfold normalPart; abel⟩
  rwa [show tail (normalPart x) = tail x from by ext i; simp [normal_apply]]

end ProductLattice

end Ricci5.Kummer.AxisHeat
