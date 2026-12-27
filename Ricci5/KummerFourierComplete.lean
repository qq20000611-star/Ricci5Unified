import Ricci5.KummerFourierBest

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- For all sufficiently large finite frequency sets the same projection controls
each component. The comparison polynomial may depend on the component. -/
theorem component_error {u : Form} (hu : ClosedLink u) (j : Fin 3)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset Freq, ∀ s ⊇ S,
      (∫ z in box, |u j z - form s (expansion hu probe) j z|) ≤ volume.real box * (2*δ) := by
  obtain ⟨S,hS⟩ := project_near hu j hd
  refine ⟨S,fun s hs => ?_⟩
  have hi : IntegrableOn (fun z => |u j z - form s (expansion hu probe) j z|) box :=
    (((hu.cont j).sub (form_cont s (expansion hu probe) j)).abs).integrableOn_compact compact_box
  have hc : IntegrableOn (fun _ : Angle => 2*δ) box :=
    continuousOn_const.integrableOn_compact compact_box
  obtain ⟨i,e⟩ := tor_integral hi
  obtain ⟨k,f⟩ := tor_integral hc
  exact e.trans_le ((setIntegral_mono_on i k measurableSet_Icc (hS s hs)).trans_eq
    (f.symm.trans (setIntegral_const _)))

theorem complete_projection {u : Form} (hu : ClosedLink u) :
    projectionApproximation u := by
  intro ε he
  let δ := ε / (6*volume.real box + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha⟩ := component_error hu 0 hd
  obtain ⟨b,hb⟩ := component_error hu 1 hd
  obtain ⟨c,hc⟩ := component_error hu 2 hd
  let s := a ∪ b ∪ c
  have i : a ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have j : b ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have k : c ⊆ s := Finset.subset_union_right
  let w := expansion hu probe
  refine ⟨Freq,s,w,project_ok hu probe (all_ok s),project_derivative hu probe (all_ok s),?_⟩
  have hi (l) : IntegrableOn (fun z => |u l z - form s w l z|) box :=
    (((hu.cont l).sub (form_cont s w l)).abs).integrableOn_compact compact_box
  unfold integral discrepancy
  rw [integral_add ((hi 0).fun_add (hi 1)) (hi 2),integral_add (hi 0) (hi 1)]
  refine (add_le_add (add_le_add (ha s i) (hb s j)) (hc s k)).trans ?_
  have e : δ * (6*volume.real box + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [e,hd]

theorem closed_helicity {u : Form} (hu : ClosedLink u) :
    |integral (wedge u)| ≤ integral (density u) :=
  projected_helicity hu.toRegular (hu.energy.integrableOn_compact compact_box) (complete_projection hu)

end Ricci5.EguchiHanson.Link.Mode
