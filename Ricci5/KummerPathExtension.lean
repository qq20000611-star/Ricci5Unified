import Ricci5.KummerPathDescent

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Function Set Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm Hopf PathLift
namespace Paths
variable {o : Resolved}

theorem extend_near {g : Resolved → Sheet o} (hg : Lifts id g (blowdown ⁻¹' regular))
    (y : Resolved) : ∃ (U : Set Resolved) (h : Resolved → Sheet o),
      IsOpen U ∧ y ∈ U ∧ Lifts id h U ∧ EqOn g h ((blowdown ⁻¹' regular) ∩ U) := by
  by_cases hr : blowdown y ∈ regular
  · exact ⟨_,g,regular_open.preimage continuous_blowdown,hr,hg,fun _ _ => rfl⟩
  obtain ⟨b,s,p,he⟩ : ∃ b s, y ∈ range (chartParam b s) := by
    rcases two_kinds_of_charts y with ⟨t,q,rfl⟩|h
    · exact (hr (window_regular t q)).elim
    · exact h
  let i := ChartIndex.cap b s
  let : Nonempty i.domain := ⟨p⟩
  let F : SurfaceFrame y := ⟨i,p,he⟩
  have hp : p.val.2 = 0 := by
    by_contra hn
    exact hr (he ▸ (regular_iff_normal_ne_zero b s p).mpr hn)
  obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp i.domain_open p.val p.property
  let B := ball p.val r
  let S := {z : C2 | z.2 ≠ 0}
  have os : IsOpen S := isOpen_ne_fun continuous_snd continuous_const
  have cont : ContinuousOn i.chart.symm B :=
    i.chart.symm.continuousOn.mono (by change B ⊆ i.chart.target;rw [i.chart_target];exact sub)
  obtain ⟨u,hu⟩ := on_convex o cont isOpen_ball (convex_ball _ _)
  have maps : MapsTo i.chart.symm (B ∩ S) (blowdown ⁻¹' regular) := by
    intro z hz
    let q : i.domain := ⟨z,sub hz.1⟩
    change blowdown (i.chart.symm q.val) ∈ regular
    rw [i.chart_symm_param]
    exact (regular_iff_normal_ne_zero b s q).mpr hz.2
  have hg' : Lifts i.chart.symm (g ∘ i.chart.symm) (B ∩ S) :=
    hg.comp (isOpen_ball.inter os) (cont.mono inter_subset_left) maps
  obtain ⟨v,hv,match'⟩ := hg'.align hu
    (by rw [inter_assoc,inter_comm S B,←inter_assoc,inter_self];exact punctured_cap_connected hp rp)
  let U := i.chart.source ∩ i.chart ⁻¹' B
  have op : IsOpen U := i.chart.isOpen_inter_preimage isOpen_ball
  have here : i.chart y ∈ B := by
    rw [show i.chart y = p.val from F.value]
    exact mem_ball_self rp
  refine ⟨U,v ∘ i.chart,op,⟨F.in_source,here⟩,?_,?_⟩
  · have m : MapsTo i.chart U B := fun _ h => h.2
    apply (hv.comp op (i.chart.continuousOn.mono inter_subset_left) m).congr op
    · exact fun _ hz => i.chart.left_inv hz.1
    · exact fun _ _ => rfl
  · rintro z ⟨hz,hs,hb⟩
    obtain ⟨q,rfl⟩ := i.source_rep hs
    change i.chart (i.param q) ∈ B at hb
    rw [i.chart_param] at hb
    have hm := match' (x:=q.val) ⟨⟨hb,(regular_iff_normal_ne_zero b s q).mp hz⟩,hb⟩
    rw [comp_apply,i.chart_symm_param] at hm
    rw [comp_apply,i.chart_param]
    exact hm

end Paths
end Ricci5.Kummer.Forms.IndependentMarking
