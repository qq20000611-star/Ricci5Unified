import Ricci5.EguchiHansonMaximum
import Ricci5.FlatHeatMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compact parabolic cylinders covering the two affine charts of
the resolution. At each time all values on the overlap are identified. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric


abbrev HeatPoint := ℝ × ℝ × C2
abbrev Quantity := ℝ → ℝ → Bool → C2 → ℝ
def pastSet (T : ℝ) : Set HeatPoint := Iic T ×ˢ univ
def cylinder (s T l u L : ℝ) : Set HeatPoint :=
  Icc s T ×ˢ (Icc l u ×ˢ (fibreSquare ⁻¹' Iic L))

variable {s T l u L : ℝ} {f : Quantity}

theorem cylinder_max (hc : ∀ i, ContinuousOn
      (fun q : HeatPoint => f q.1 q.2.1 i q.2.2) (pastSet T))
    (hg : ∀ t≤T, ∀ z, Compatible (f t z)) (hL : 0<L) (ht : s≤T) (hz : l≤u) :
    ∃ i t z p, (t,z,p)∈cylinder s T l u L ∧
      ∀ j r y w, (r,y,w)∈cylinder s T l u L → f r y j w≤f t z i p := by
  let S : Set C2 := (closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) (L+1)) ∩ (fibreSquare ⁻¹' Iic L)
  have hK : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_Iic.preimage fibreSquare_smooth.continuous)
  have h₀ : S.Nonempty := by
    refine ⟨(0,0),?_⟩
    simp [S,fibreSquare,hL.le,show (0:ℝ)≤L+1 by linarith]
  let D := Icc s T ×ˢ (Icc l u ×ˢ S)
  have cd : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod hK)
  have nd : D.Nonempty := (nonempty_Icc.mpr ht).prod ((nonempty_Icc.mpr hz).prod h₀)
  let F := fun (i : Bool) (q : HeatPoint) => f q.1 q.2.1 i q.2.2
  have attain (i : Bool) : ∃ q∈D, IsMaxOn (F i) D q :=
    cd.exists_isMaxOn nd ((hc i).mono fun _ m => ⟨m.1.2,mem_univ _⟩)
  choose q mem top using attain
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ (fun j => F j (q j)) Finset.univ_nonempty
  refine ⟨i,(q i).1,(q i).2.1,(q i).2.2,⟨(mem i).1,(mem i).2.1,(mem i).2.2.2⟩,?_⟩
  have member {y : C2} (hs : ‖y.1‖≤1) (hr : fibreSquare y≤L) : y∈S := by
    refine ⟨⟨mem_closedBall_zero_iff.mpr hs,mem_closedBall_zero_iff.mpr ?_⟩,hr⟩
    have hw : 1 ≤ CapMetric.weight y.1 := le_add_of_nonneg_right (Complex.normSq_nonneg _)
    have hw' : 1≤CapMetric.weight y.1^2 := one_le_pow₀ hw
    have hnorm : ‖y.2‖^2≤fibreSquare y := by
      rw [←Complex.normSq_eq_norm_sq]
      exact le_mul_of_one_le_right (Complex.normSq_nonneg _) hw'
    nlinarith [sq_nonneg (‖y.2‖-1)]
  intro j r y w m
  have bound (b : Bool) (x : C2) (h : x∈S) : f r y b x ≤ F i (q i) :=
    ((top b) (show (r,y,x)∈D from ⟨m.1,m.2.1,h⟩)).trans (best b (Finset.mem_univ _))
  by_cases hs : ‖w.1‖≤1
  · exact bound j w (member hs m.2.2)
  · have hn : w.1≠0 := by intro h; simp [h] at hs
    rw [←hg r m.1.2 y j w hn]
    apply bound (!j) _ (member _ ((fibreSquare_change hn).le.trans m.2.2))
    change ‖w.1⁻¹‖≤1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hs)

end Ricci5.Kummer.EHMaximum
