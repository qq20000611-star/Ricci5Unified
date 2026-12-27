import Ricci5.KummerCanonicalForm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A bounded affine overlap in the second chart is closed even in the
first chart's ambient space. The reciprocal bound excludes the pole. -/
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

theorem isClosed_affine_sublevel {X : Type*} [TopologicalSpace X] {v : X → C2}
    (hv : Continuous v) (B : ℝ) :
    IsClosed {z | (v z).1 ≠ 0 ∧ ‖affineChange (v z)‖ ≤ B} := by
  have eq : {z | (v z).1 ≠ 0 ∧ ‖affineChange (v z)‖ ≤ B} =
      {z | 1 ≤ B * ‖(v z).1‖} ∩ {z | ‖(v z).1 ^ 2 * (v z).2‖ ≤ B} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,affineChange,Prod.norm_def,max_le_iff,norm_inv]
    by_cases hn : (v z).1 = 0
    · simp [hn]
    · rw [← one_div,div_le_iff₀ (norm_pos_iff.mpr hn),and_iff_right hn]
  rw [eq]
  exact (isClosed_le continuous_const (continuous_const.mul hv.fst.norm)).inter
    (isClosed_le (((hv.fst.pow 2).mul hv.snd).norm) continuous_const)

end Ricci5.Kummer.RealGeometry

