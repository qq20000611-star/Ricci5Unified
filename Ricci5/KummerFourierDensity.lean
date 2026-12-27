import Ricci5.KummerFourierAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem seam_match {a b : ℝ} (ha : a ∈ az) (hb : b ∈ az)
    (hc : cos a = cos b) (hs : sin a = sin b) (f : ℝ → ℝ) (seam : f (2*π) = f 0) :
    f a = f b := by
  have e : cos (a-b) = 1 := by
    rw [cos_sub,hc,hs]
    nlinarith only [sin_sq_add_cos_sq b]
  rcases lt_or_ge (a-b) (2*π) with h|h
  · rcases lt_or_ge (-(2*π)) (a-b) with g|g
    · exact congrArg f (sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt g h).mp e))
    rw [show a=0 by linarith [ha.1,hb.2],show b=2*π by linarith [ha.1,hb.2],seam]
  rw [show b=0 by linarith [hb.1,ha.2],show a=2*π by linarith [hb.1,ha.2],seam]

theorem cylinder_agree {u : Form} (h : Regular u) (j : Fin 3) (z t : box)
    (eq : wrapBox z = wrapBox t) : u j z.val = u j t.val := by
  obtain ⟨⟨x,p,q⟩,hx,hp,hq⟩ := z
  obtain ⟨⟨y,v,w⟩,_,hv,hw⟩ := t
  have e := congrArg Subtype.val eq
  have ex : x = y := congrFun e 0
  subst y
  exact (seam_match hp hv (congrFun e 1) (congrFun e 2) (fun a => u j (x,a,q))
    (h.seamY j x hx q hq)).trans (seam_match hq hw (congrFun e 3) (congrFun e 4)
      (fun a => u j (x,v,a)) (h.seamZ j x hx v hv))

theorem angular_density {u : Form} (h : Regular u) (j : Fin 3) {ε : ℝ} (hp : 0 < ε) :
    ∃ p, AngularPoly p ∧ ∀ z ∈ box, |p z - u j z| < ε := by
  let : CompactSpace ↥box := isCompact_iff_compactSpace.mp compact_box
  let : CompactSpace Cylinder := ⟨by
    rw [←Set.range_eq_univ.mpr wrapBox_surj]; exact isCompact_range wrapBox.continuous⟩
  have q := wrapBox.continuous.isClosedMap.isQuotientMap wrapBox.continuous wrapBox_surj
  let g : C(↥box,ℝ) := ⟨fun z => u j z.val,(h.cont j).domRestrict⟩
  have same : Function.FactorsThrough g wrapBox := fun {a b} e => cylinder_agree h j a b e
  let f := q.lift g same
  obtain ⟨v,ev⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    angularAlgebra angular_separates f f.continuous ε hp
  obtain ⟨p,poly,ep⟩ := v.property
  refine ⟨p,poly,?_⟩
  intro z hz
  let t : box := ⟨z,hz⟩
  have ef : f (wrapBox t) = u j z := DFunLike.congr_fun (q.lift_comp g same) t
  have hh : ‖v.val (wrapBox t) - f (wrapBox t)‖ < ε := ev _
  rw [ef,ep,Real.norm_eq_abs] at hh
  exact hh

end Ricci5.EguchiHanson.Link.Mode
