import Ricci5.KummerB3CompactFrames

/-! # The affine metric path in a bounded symmetric direction -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


namespace TwoForms

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem eventually_pos {A : K → Mat} (c : Continuous A) (b : ∀ y, (A y)ᵀ = A y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, (1 + t • A y).PosDef := by
  let q : ℝ × K × Space4 → ℝ := fun p =>
    p.2.2 ⬝ᵥ ((1+p.1 • A p.2.1) *ᵥ p.2.2)
  have cq : Continuous q :=
    continuous_snd.snd.dotProduct ((continuous_const.add
      (continuous_fst.smul (c.comp continuous_snd.fst))).matrix_mulVec continuous_snd.snd)
  have op := isOpen_lt (continuous_const (y:=(0:ℝ))) cq
  have near : {(0:ℝ)} ×ˢ ((univ : Set K) ×ˢ Metric.sphere (0:Space4) 1) ⊆ {p | 0 < q p} := by
    rintro ⟨_,y,v⟩ ⟨rfl,_,hv⟩
    have e : v ≠ 0 := by rintro rfl; simp at hv
    simpa [q,star_trivial] using (Matrix.PosDef.one (n:=I) (R:=ℝ)).dotProduct_mulVec_pos e
  obtain ⟨u,_,o,_,h,k,e⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod (isCompact_sphere _ _)) op near
  filter_upwards [o.mem_nhds (h (mem_singleton 0))] with t ht
  intro y
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    change (1 + t • A y)ᵀ = _
    rw [transpose_add,transpose_one,transpose_smul,b]
  intro v hv
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have s : r • v ∈ Metric.sphere (0:Space4) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have a : 0 < q (t,y,r • v) := e ⟨ht,k ⟨mem_univ y,s⟩⟩
  simp only [q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at a
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right a hr.le) hr.le

def straight (A : K → Mat) (c : Continuous A) (b : ∀ y, (A y)ᵀ = A y) :
    FramePath K where
  g t y := 1 + t • A y
  U _ := A
  W _ _ := 0
  center _ := by simp
  positive := eventually_pos c b
  metric := .of_forall fun s y => by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (A y)).const_add (1:Mat)
  accel := .of_forall fun s y => hasDerivAt_const s (A y)
  cg := .of_forall fun _ _ =>
    (continuous_const.add (continuous_fst.smul (c.comp continuous_snd))).continuousAt
  cu := .of_forall fun _ _ => (c.comp continuous_snd).continuousAt
  cw := .of_forall fun _ _ => continuousAt_const

end TwoForms
end Ricci5.Kummer.Projection.Tensor

