import Ricci5.KummerLocalHolderFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The estimates on a fixed background only need common bounds in
each local frame, independently of how the sequence was produced. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine Concentration

structure HolderFamily (α : ℝ) where
  form : ℕ → OneForm
  holder_chart : 0 ≤ α → α ≤ 1 → ∀ (i : ChartIndex) (p : C2), p ∈ i.domain →
    UniformHolderNear α (fun n => representative (form n) i) p

def Smoothing.family {α : ℝ} {u : OneForm} (D : Smoothing u α) : HolderFamily α :=
  ⟨D.form, D.holder_chart⟩

end Ricci5.Kummer.RealGeometry.Localize
