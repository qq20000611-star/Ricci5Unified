import Ricci5.KummerRoughMaximum
import Ricci5.KummerRoughPropagation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Odd harmonic functions of subcritical growth on the punctured
four-torus vanish. The proof does not assume a removable extension. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone

variable {f : Torus → ℝ} {δ M : ℝ}

theorem HarmonicOff.locally_constant_at_max (h : HarmonicOff f)
    (m : ∀ y∈regularPart, f y≤M) {x : Torus} (hx : x∈regularPart) (eqn : f x=M) :
    ∀ᶠ y in 𝓝 x, y∈regularPart ∧ f y=M := by
  obtain ⟨r,hr,k⟩ := Metric.mem_nhds_iff.mp (regular_open.mem_nhds hx)
  let b := (r/2/shapeBound)^2
  have hr' := div_pos (half_pos hr) shape_pos
  have bp : 0<b := pow_pos hr' _
  apply transfer_near (P:=fun y => y∈regularPart ∧ f y=M)
  have o : mass (0:Source)<b := by simpa [mass] using! bp
  filter_upwards [(isOpen_lt mass_smooth.continuous continuous_const).mem_nhds o] with v hv
  let y := x+wrap v
  have vt : ‖v‖<r/2/shapeBound := (norm_le_sqrt_mass v).trans_lt ((Real.sqrt_lt' hr').mpr hv)
  have dy : dist y x<r/2 := by
    rw [dist_eq_norm,show y-x=wrap v by simp [y]]
    exact (norm_wrap_le v).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ shape_pos).mp vt)
  have ry := k (mem_ball.mpr (dy.trans (half_lt_self hr)))
  have u (z : Source) (hz : mass z≤b) : y+wrap z∈regularPart := by
    have q : ‖z‖≤r/2/shapeBound :=
      (norm_le_sqrt_mass z).trans ((Real.sqrt_le_iff).mpr ⟨hr'.le,hz⟩)
    apply k
    apply mem_ball.mpr
    refine (dist_triangle _ y _).trans_lt ?_
    rw [show dist (y+wrap z) y=‖wrap z‖ by rw [dist_eq_norm]; simp]
    have hq := (norm_wrap_le z).trans ((mul_comm _ _).trans_le ((le_div_iff₀ shape_pos).mp q))
    linarith only [dy,hq]
  refine ⟨ry,le_antisymm (m y ry) ?_⟩
  by_contra! bad
  have e : mass (-v)<b := by
    change mass v<b at hv
    simpa [mass] using! hv
  have j := ball_gap (f:=translated f y) (M:=M)
    (fun z hz => h.smooth y z (u z hz)) (fun z hz => h.harmonic y z (u z hz))
    (fun z hz => m _ (u z hz)) (by simpa [translated] using! bad) e
  simpa [translated,y,wrap_neg,eqn] using! j

theorem HarmonicOff.constant (h : HarmonicOff f) (hg : TipBound f δ) (lo : -2<δ) (hi : δ<0) :
    ∃ M : ℝ, ∀ x∈regularPart, f x=M := by
  obtain ⟨p,hp,m⟩ := h.maximum hg lo hi
  let A := {x | x∈regularPart ∧ f x=f p}
  let B := {x | x∈regularPart ∧ f x<f p}
  have a : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hx =>
    h.locally_constant_at_max m hx.1 hx.2
  have b : IsOpen B := isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (regular_open.mem_nhds hx.1) ((h.cont hx.1).eventually_lt_const hx.2)
  have d : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2.ne ha.2
  have u : regularPart ⊆ A∪B := by
    intro y hy
    rcases (m y hy).eq_or_lt with r|r
    · exact Or.inl ⟨hy,r⟩
    · exact Or.inr ⟨hy,r⟩
  have q : regularPart ⊆ A := regular_connected.isPreconnected.subset_left_of_subset_union
    a b d u ⟨p,hp,hp,rfl⟩
  exact ⟨f p,fun _ hy => (q hy).2⟩

theorem regular_neg {x : Torus} (hx : x∈regularPart) : -x∈regularPart := by
  rintro ⟨i,h⟩
  exact hx ⟨i,(neg_halfPeriod i).symm.trans ((congrArg Neg.neg h).trans (neg_neg _))⟩

theorem HarmonicOff.odd_zero (h : HarmonicOff f) (hg : TipBound f δ)
    (lo : -2<δ) (hi : δ<0) (odd : ∀ x∈regularPart, f (-x)= - f x) {x : Torus}
    (hx : x∈regularPart) : f x=0 := by
  obtain ⟨c,hc⟩ := h.constant hg lo hi
  linarith only [hc x hx,hc (-x) (regular_neg hx),odd x hx]

end Ricci5.Kummer.FlatHodge
