import Ricci5.KummerCapWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The affine change acts on normalized one-forms in either direction.
The second direction uses that both the transition and its cotangent
lift are involutions on the overlap. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine HodgeOverlap

theorem opposite_dual_twice {p : C2} (hp : p.1 ≠ 0) (w : C2) :
    (transition p).dual ((transition (affineChange p)).dual w) = w := by
  simp only [Frame.dual_apply,transition,affineChange]
  apply Prod.ext <;> dsimp only <;> field_simp [hp]
  ring

theorem opposite_normal {i k : Bool} {p : C2} (ne : k ≠ i)
    (a δ : ℝ) (u : OneForm) (b : Tip) (hp : p.1 ≠ 0)
    (hi : CapHodgeScale.linear a p ∈ affineDomain) :
    capNormal a δ u b i p = HodgeOverlap.pull (capNormal a δ u b k) p := by
  cases i <;> cases k
  · exact (ne rfl).elim
  · have dom : CapHodgeScale.linear a (affineChange p) ∈ affineDomain := by
      change radiusSq (CapScale.dilate a (affineChange p)) < coreRadius^2
      change radiusSq (CapScale.dilate a p) < coreRadius^2 at hi
      rw [CapScale.dilate_radius,radiusSq_change hp,← CapScale.dilate_radius]
      exact hi
    have inv : (affineChange p).1 ≠ 0 := inv_ne_zero hp
    rw [pull,cap_normal_change a δ u b inv dom,pull,affineChange_twice hp,
      opposite_dual_twice hp]
  · exact cap_normal_change a δ u b hp hi
  · exact (ne rfl).elim

end Ricci5.Kummer.RealGeometry
