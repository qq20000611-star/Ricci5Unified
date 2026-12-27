import Ricci5.KummerA3Corner

/-! # Construction from ordinary Dirichlet solvability on a single truncation -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
variable {D V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Boundary D V Y}

/-- All maps except the unprojected inverse act between the original
    spaces. The mode injection lands in the collar-free class. -/
structure Ordinary (b : Boundary D V Y) (X Z : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  P : X →L[ℝ] Y
  C : Y →L[ℝ] Z
  N : X →L[ℝ] Z
  M : Z →L[ℝ] Y
  corner : ∀ w, P w ∈ b.compatible
  modes : ∀ v, b.Away (M v)
  dirichlet : ∀ f ∈ b.compatible, ∃! w, P w = f
  gram : ∀ z, ∃! v, C (M v) = z

namespace Ordinary
variable (d : Ordinary b X Z)

def compatibleP := d.P.codRestrict b.compatible d.corner
def injection := d.M.codRestrict b.compatible fun v => (d.modes v).mem

theorem bijective : Function.Bijective d.compatibleP := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro f
  obtain ⟨w,h,u⟩ := d.dirichlet f.val f.property
  exact ⟨w,Subtype.ext h,fun v hv => u v (congrArg Subtype.val hv)⟩

theorem invertible : Function.Bijective (d.C.comp d.M) :=
  (Function.bijective_iff_existsUnique _).mpr d.gram

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

def problem : Problem X b.compatible Z where
  P := ContinuousLinearEquiv.ofBijective d.compatibleP
    (LinearMap.ker_eq_bot.mpr d.bijective.1) (LinearMap.range_eq_top.mpr d.bijective.2)
  M := d.injection
  C := d.C.comp b.compatible.subtypeL
  N := d.N
  G := ContinuousLinearEquiv.ofBijective (d.C.comp d.M)
    (LinearMap.ker_eq_bot.mpr d.invertible.1) (LinearMap.range_eq_top.mpr d.invertible.2)
  gram _ := rfl

theorem equation {f : Y} (hf : b.Away f) (w : X) (v : Z) :
    d.problem.P w = ⟨f,hf.mem⟩ + d.problem.M v ↔ d.P w = f + d.M v :=
  ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

end Ordinary

end Ricci5.Kummer.MovingCap
