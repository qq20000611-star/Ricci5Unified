import Ricci5.EguchiHansonSmoothedHodge
import Ricci5.EguchiHansonStableMaximum

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A lower bound for the actual metric Laplacian of a regularized
covector energy. The first-order source has zero limit at moving points. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapSmoothing
open CanonicalForm Wirtinger EHMaximum HodgeOverlap ChartCompactness

def source (h : Mat) (w : Vec) : Scalar :=
  (∑ j, rowFlux h w j * cj (w j)) + ∑ j, rowFlux h (partner h w) j * cj (partner h w j)

theorem energy_source_lower {a : ℝ} (ha : 0<a) (w : Vec) (p : C2) :
    16*((source (inverse a ha) w).val p).re ≤
      lap a (fun x => affineDualSquare a x (ChartCompactness.coordinates w x)) p := by
  let h := inverse a ha
  let u := fun x => toCoframe x (ChartCompactness.coordinates w x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) u := coframe_smooth ((smooth (w 0)).prodMk (smooth (w 1)))
  have coeffEq : affineCoeffs u hs = w := by
    funext j
    apply Wirtinger.ext
    intro x
    have ev (v : C2) := (evaluate_affine u hs x v).trans (coframe_eval x (ChartCompactness.coordinates w x) v)
    fin_cases j
    · simpa [atPoint_apply,evaluate,ChartCompactness.coordinates,HodgeAffine.covPair] using ev (1,0)
    · simpa [atPoint_apply,evaluate,ChartCompactness.coordinates,HodgeAffine.covPair] using ev (0,1)
  let N := pair h w w
  have eq : (fun x => affineDualSquare a x (ChartCompactness.coordinates w x)) = fun x => ((N+N).val x).re := by
    funext x
    change dualSquare a x (u x) = _
    rw [dualSquare_pair ha u hs,coeffEq,add_apply,Complex.add_re]
    change 2*(N.val x).re=_
    ring
  have tr : trace h (N+N)=trace h N+trace h N := by
    simp only [trace,Z,B,W_add,mul_add,Finset.sum_add_distrib]
  have pos (v : Vec) : 0≤(atPoint p (jetEnergy h v)).re := by
    rw [energy_squares h v p (fun k => component (frame p k)) (frameWeight a p)
      (inverse_frame ha p), Complex.ofReal_re]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (frameWeight_pos ha p k).le (frameWeight_pos ha p l).le)
        (Complex.normSq_nonneg _)
  have recast : trace h N = (jetEnergy h w + jetEnergy h (partner h w)) + source h w := by
    change trace h (pair h w w) = _
    rw [bochner_identity_with_source (inverse_volume ha)]
    unfold source
    abel
  have hbound : ((source h w).val p).re ≤ ((trace h N).val p).re := by
    rw [recast,add_apply,Complex.add_re]
    apply le_add_of_nonneg_left
    rw [add_apply,Complex.add_re]
    exact add_nonneg (pos w) (pos (partner h w))
  rw [eq,lap_trace ha]
  change _ ≤ 8*((trace h (N+N)).val p).re
  rw [tr,add_apply,Complex.add_re]
  linarith only [hbound]

theorem smoothForm_value_tendsto {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    {r : ℕ → ℝ} (hn : ∀ n,r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p)) (j : Fin 2) :
    Tendsto (fun n => (smoothForm w hw (r n) (hn n) j).val (x n)) atTop (𝓝 (coeff w j p)) := by
  have H := (average_continuous kernel_smooth.continuous kernel_compact (coeff_C1 hw j).continuous).tendsto (0,p)
  change Tendsto (fun n => average kernel (coeff w j) (r n) (x n)) atTop (𝓝 (coeff w j p))
  simpa only [average_kernel_zero,Function.comp_def] using H.comp (hr.prodMk_nhds hx)

theorem source_tendsto {a : ℝ} (ha : 0<a) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hz : ∀ p, residual a ha w p=0) {r : ℕ → ℝ} (hn : ∀ n,r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun n => (source (inverse a ha) (smoothForm w hw (r n) (hn n))).val (x n)) atTop (𝓝 0) := by
  let h := inverse a ha
  let U (n : ℕ) := smoothForm w hw (r n) (hn n)
  let G (n : ℕ) := Wirtinger.gauge h (U n)
  have hcoe (i j : Fin 2) : Tendsto (fun n => (h i j).val (x n)) atTop (𝓝 ((h i j).val p)) :=
    (smooth _).continuous.continuousAt.tendsto.comp hx
  have lim (j : Fin 2) := smoothForm_value_tendsto hw hn hr hx j
  have ZG (j : Fin 2) : Tendsto (fun n => (Z j (G n)).val (x n)) atTop (𝓝 0) := by
    have d (v : C2) := gauge_deriv_tendsto ha hw hz hn hr hx v
    simpa only [Z,W,mul_apply,C_apply,add_apply,dir_apply,mul_zero,add_zero,G,U,h] using
      (tendsto_const_nhds (x:=(1/2:ℂ))).mul ((d (axis j)).add
        ((tendsto_const_nhds (x:=sign false)).mul (d (Complex.I • axis j))))
  have row₁ (j : Fin 2) : Tendsto (fun n => (rowFlux h (U n) j).val (x n)) atTop (𝓝 0) := by
    have curl0 (n : ℕ) : curl (U n)=0 := curl_smooth_zero hw hz (hn n)
    simpa only [rowFlux, Fin.sum_univ_two, curl0, W_zero, mul_zero, add_zero,
      add_apply,mul_apply, G,U,h] using ((hcoe 0 j).mul (ZG 0)).add ((hcoe 1 j).mul (ZG 1))
  have row₂ (j : Fin 2) : Tendsto (fun n => (rowFlux h (partner h (U n)) j).val (x n)) atTop (𝓝 0) := by
    have curl0 (n : ℕ) : curl (U n)=0 := curl_smooth_zero hw hz (hn n)
    have gauge0 (n : ℕ) : Wirtinger.gauge h (partner h (U n))=0 := by
      rw [gauge_partner_eq (inverse_volume ha),curl0,cj_zero,neg_zero]
    have term (b : Fin 2) := (((hcoe 0 b).mul (hcoe 1 j)).sub ((hcoe 1 b).mul (hcoe 0 j))).mul (ZG b).star
    simpa only [rowFlux, Fin.sum_univ_two,gauge0,W_zero,mul_zero,zero_add,curl_partner (inverse_volume ha),
      W_cj,Bool.not_true,add_apply,mul_apply,sub_apply,cj_apply,star_zero,add_zero,G,U,h] using
      (term 0).add (term 1)
  have rlim (j : Fin 2) : ∃ c : ℂ, Tendsto (fun n => (raise h (U n) j).val (x n)) atTop (𝓝 c) :=
    ⟨_,by simpa only [raise,Fin.sum_univ_two,add_apply,mul_apply,U] using
      ((hcoe 0 j).mul (lim 0)).add ((hcoe 1 j).mul (lim 1))⟩
  have plim (j : Fin 2) : ∃ c : ℂ, Tendsto (fun n => (partner h (U n) j).val (x n)) atTop (𝓝 c) := by
    fin_cases j
    · obtain ⟨c,H⟩ := rlim 1
      exact ⟨_,H.star.neg⟩
    · obtain ⟨c,H⟩ := rlim 0
      exact ⟨_,H.star⟩
  have term₁ (j : Fin 2) := (row₁ j).mul (lim j).star
  have term₂ (j : Fin 2) : Tendsto (fun n => (rowFlux h (partner h (U n)) j).val (x n) *
      star ((partner h (U n) j).val (x n))) atTop (𝓝 0) := by
    obtain ⟨c,H⟩ := plim j
    simpa only [zero_mul] using (row₂ j).mul H.star
  simpa only [source,Fin.sum_univ_two,add_apply,mul_apply,cj_apply,zero_mul,add_zero,U] using
    ((term₁ 0).add (term₁ 1)).add ((term₂ 0).add (term₂ 1))

end Ricci5.Kummer.CapSmoothing
