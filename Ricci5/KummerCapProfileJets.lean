import Ricci5.KummerPrescribedCap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness of the rescaled prescribed source, uniform in all directions. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart PoleFrame
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
local notation "∞" => (⊤ : ℕ∞)
local notation "ω" => (⊤ : WithTop ℕ∞)

def capRegion (c C B : ℝ) : Set FullVariables :=
  (Set.pi Set.univ fun _ : Tip => annulus c C) ×ˢ closedBall (0:ℍ) B

theorem capRegion_compact (c C B : ℝ) : IsCompact (capRegion c C B) :=
  (isCompact_univ_pi fun _ => compact_annulus c C).prod (isCompact_closedBall _ _)

def capGood (b : Tip) (x : ℝ × FullVariables) : Prop :=
  ContDiffAt ℝ ω (capInput b) x ∧ 0 < magnitude (capInput b x)

theorem capGood_near (b : Tip) (v : FullVariables) (h : 0 < magnitude (v.1 b)) :
    ∀ᶠ x in 𝓝 ((0:ℝ),v), capGood b x := by
  let L := fun x : ℝ × FullVariables => ((x.1^8)^4,x.2.1)
  have sl : ContDiff ℝ ω L := by unfold L; fun_prop
  have hl : L (0,v) = (0,v.1) := by simp [L]
  have r : Regular (L (0,v)) := hl.symm ▸ (regular_at_zero v.1).self_of_nhds
  have sd : ContDiffAt ℝ ω (capInput b) (0,v) :=
    (contDiff_apply ℝ Period b).contDiffAt.comp _ (r.2.1.comp _ sl.contDiffAt)
  have e : capInput b (0,v) = v.1 b := by simp [capInput,changeLabels]
  exact (sd.eventually (by simp)).and
    (continuousAt_const.eventually_lt (mag_cont.continuousAt.comp sd.continuousAt)
      (by simpa only [Function.comp_apply,e] using h))

theorem capProfile_smooth {b : Tip} {x : ℝ × FullVariables} (h : capGood b x)
    (i j : Fin 3) : ContDiffAt ℝ ∞ (capProfile b i j) x := by
  let V := fun z : ℝ × FullVariables => (capInput b z,z.2.2)
  have si : ContDiffAt ℝ ∞ (capInput b) x := h.1.of_le le_top
  have sv : ContDiffAt ℝ ∞ V x :=
    si.prodMk (contDiffAt_snd.comp x contDiffAt_snd)
  have hp : 0 < magnitude (V x).1 := h.2
  have hs : (relativeData (V x)).1.2 ≠ 0 := (ratio_pos hp).2.ne'
  have sr : ContDiffAt ℝ ∞ (fun z => radialPart (relativeData (V z))) x :=
    (radialPart_smooth (v:=relativeData (V x)) hs).comp (f:=fun z => relativeData (V z)) x
      ((relative_smooth (v:=V x) hp).comp x sv)
  have sm : ContDiffAt ℝ ∞ (fun z => magnitude (capInput b z)) x :=
    (mag_smooth h.2).comp x si
  have s1 : ContDiffAt ℝ ∞ (fun z : ℝ × FullVariables =>
      z.1^4 * ((∑ c, z.2.1 c i * z.2.1 c j)/2)) x := by fun_prop
  have s2 : ContDiffAt ℝ ∞ (fun z : ℝ × FullVariables => z.2.1 b i * z.2.1 b j) x := by fun_prop
  exact s1.add ((sr.div (sm.pow 2) (pow_ne_zero 2 h.2.ne')).mul s2)

theorem cap_uniform_profile {c : ℝ} (hc : 0 < c) (C B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : Tip) (i j : Fin 3) (n : ℕ), ∃ K : ℝ, 0 < K ∧
    ∀ R ∈ Icc 0 ε, ∀ v ∈ capRegion c C B,
      ContDiffAt ℝ ∞ (capProfile b i j) (R,v) ∧
      ‖iteratedFDeriv ℝ n (capProfile b i j) (R,v)‖ ≤ K := by
  let U := interior {x | ∀ b, capGood b x}
  have inc : {(0:ℝ)} ×ˢ capRegion c C B ⊆ U := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    exact eventually_all.mpr fun b => capGood_near b v
      (hc.trans_le (hv.1 b (mem_univ _)).1)
  obtain ⟨u,w,hu,_,h0,hs,h⟩ := generalized_tube_lemma isCompact_singleton
    (capRegion_compact c C B) isOpen_interior inc
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton _)))
  refine ⟨r/2,half_pos rp,?_⟩
  intro b i j n
  let S := Icc 0 (r/2) ×ˢ capRegion c C B
  have sm (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ (capProfile b i j) x := by
    have tu : x.1 ∈ u := hr (mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1.1]
      exact hx.1.2.trans_lt (half_lt_self rp)))
    have mem : x ∈ {x | ∀ b, capGood b x} := interior_subset (h ⟨tu,hs hx.2⟩)
    exact capProfile_smooth (mem b) _ _
  have ct : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n (capProfile b i j) x‖) S := by
    intro x hx
    exact ((sm x hx).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨L,l⟩ := (isCompact_Icc.prod (capRegion_compact c C B)).bddAbove_image ct
  exact ⟨max L 1,one_pos.trans_le (le_max_right _ _),fun R hR v hv =>
    ⟨sm _ ⟨hR,hv⟩,(l (mem_image_of_mem _ ⟨hR,hv⟩)).trans (le_max_left _ _)⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
