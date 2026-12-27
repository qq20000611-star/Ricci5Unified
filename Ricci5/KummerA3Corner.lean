import Ricci5.KummerA3Equation

/-! # The compatible data subspace and sources supported off the moving face -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
variable {D V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Here D ranges over the material cylinder and V contains the fibre
    components. The gap is the distance to the lateral face, or the
    relative gap 1-r/R on a fixed smooth truncation. -/
structure Boundary (D V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  atPoint : D → Y →L[ℝ] V
  gap : D → ℝ
  initial : Set D

namespace Boundary
variable (b : Boundary D V Y)

def Away (f : Y) := ∃ δ : ℝ, 0 < δ ∧ ∀ x, b.gap x < δ → b.atPoint x f = 0

def Corner := {x : D // x ∈ b.initial ∧ b.gap x = 0}

def compatible : Submodule ℝ Y := ⨅ x : b.Corner, (b.atPoint x.val).ker

theorem mem {f : Y} : f ∈ b.compatible ↔
    ∀ x ∈ b.initial, b.gap x = 0 → b.atPoint x f = 0 := by
  rw [compatible,Submodule.mem_iInf]
  exact ⟨fun h x hx hg => h ⟨x,hx,hg⟩,fun h x => h x.val x.property.1 x.property.2⟩

theorem closed : IsClosed (b.compatible : Set Y) := by
  rw [compatible,Submodule.coe_iInf]
  exact isClosed_iInter fun i => (b.atPoint i.val).isClosed_ker

instance [CompleteSpace Y] : CompleteSpace b.compatible :=
  @IsClosed.completeSpace_coe _ _ _ _ b.closed

variable {b}
theorem Away.mem {f : Y} (h : b.Away f) : f ∈ b.compatible := by
  obtain ⟨δ,hδ,e⟩ := h
  exact b.mem.mpr fun x _ hx => e x (hx.trans_lt hδ)

theorem Away.add {f g : Y} (hf : b.Away f) (hg : b.Away g) : b.Away (f+g) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,k⟩ := hg
  refine ⟨min r s,lt_min hr hs,fun x hx => ?_⟩
  rw [map_add,h x (lt_min_iff.mp hx).1,k x (lt_min_iff.mp hx).2,add_zero]

/-- A fixed core support r ≤ C a suffices once C a ≤ R/2. -/
theorem away_of_support {f : Y} {r R a : D → ℝ} {C : ℝ}
    (p : ∀ x, 0 < R x) (gap : ∀ x, b.gap x = 1-r x/R x)
    (core : ∀ x, C * a x ≤ R x / 2) (h : ∀ x, C * a x < r x → b.atPoint x f = 0) :
    b.Away f := by
  refine ⟨1/2,by norm_num,fun x hx => h x ((core x).trans_lt ?_)⟩
  rw [gap] at hx
  have e := (lt_div_iff₀ (p x)).mp (show 1/2 < r x / R x by linarith)
  linarith

end Boundary

end Ricci5.Kummer.MovingCap
