import Ricci5.KummerCapLocalCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A pointwise limit on a fixed local cube is C¹ at its center whenever
the sequence has a common scaled Hölder estimate on the first derivatives.
The derivative is identified using locally uniform convergence on the open cube. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open Schauder ChartCompactness

def vectorize (f : I → E → ℝ) (x : E) : E := fun j => f j x

theorem vector_entry {f : I → E → ℝ} {x : E} (hd : ∀ j,DifferentiableAt ℝ (f j) x) (j i : I) :
    fderiv ℝ (vectorize f) x (Pi.single i 1) j=chartGrad f j i x := by
  change fderiv ℝ (fun z k => f k z) x (Pi.single i 1) j=_
  rw [fderiv_pi hd]; rfl

theorem vector_derivative_bound (L : E →L[ℝ] E) {B : ℝ} (hp : 0≤B) (h : ∀ i j, |L (Pi.single i 1) j|≤B) :
    ‖L‖≤4*B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg x))).mpr
  intro j
  let T:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j).comp L
  have hb : ‖T‖≤4*B := scalar_derivative_bound T hp (fun i => h i j)
  exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg x))

theorem interior_jet_limit_on {f : ℕ → I → E → ℝ} {v : E → E} {r α A : ℝ}
    (hr : 0<r) (ha : 0<α) (hA : 0≤A) (hv : ∀ x∈ball (0:E) (r/2), Tendsto (fun n => vectorize (f n) x) atTop (𝓝 (v x)))
    (reg : ∀ᶠ n in atTop, (∀ j x, x∈closedBall (0:E) (r/2) → DifferentiableAt ℝ (f n j) x) ∧
      ∀ j i, ScaledBounds (chartGrad (f n) j i) (closedBall 0 (r/2)) r α A) :
    ContDiffAt ℝ 1 v 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n,DifferentiableAt ℝ (vectorize (f (φ n))) 0) ∧
      Tendsto (fun n => fderiv ℝ (vectorize (f (φ n))) 0) atTop (𝓝 (fderiv ℝ v 0)) := by
  classical
  let O:=ball (0:E) (r/2)
  have o0 : (0:E)∈O := mem_ball_self (half_pos hr)
  have incl : O⊆closedBall (0:E) (r/2) := ball_subset_closedBall
  letI : Nonempty O:=⟨⟨0,o0⟩⟩
  obtain ⟨θ,hθ,H⟩:=extraction_of_eventually_atTop reg
  let J (n : ℕ) (x : E):=fderiv ℝ (vectorize (f (θ n))) x
  have diff (n : ℕ) (x : E) (hx : x∈O) : DifferentiableAt ℝ (vectorize (f (θ n))) x :=
    differentiableAt_pi.mpr (fun j => (H n).1 j x (incl hx))
  have entry (n : ℕ) (x : E) (hx : x∈O) (j i : I) : J n x (Pi.single i 1) j=chartGrad (f (θ n)) j i x :=
    vector_entry (fun k => (H n).1 k x (incl hx)) j i
  let B:=4*(A/r^(1+α))
  have rt:=Real.rpow_pos_of_pos hr (1+α)
  have bound (n : ℕ) (x : O) : ‖J n x.val‖≤4*(A/r) := by
    apply vector_derivative_bound _ (div_nonneg hA hr.le)
    intro i j
    rw [entry n x x.property,le_div_iff₀ hr]
    simpa only [mul_comm r] using ((H n).2 j i).1 x (incl x.property)
  have osc (n : ℕ) (x y : O) : ‖J n x.val-J n y.val‖≤B*‖x.val-y.val‖^α := by
    let d:=‖x.val-y.val‖^α
    have dn : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
    have hp : 0≤A/r^(1+α)*d := mul_nonneg (div_nonneg hA rt.le) dn
    have comp (i j : I) : |(J n x.val-J n y.val) (Pi.single i 1) j|≤A/r^(1+α)*d := by
      change |J n x.val _ j-J n y.val _ j|≤_
      rw [entry n x x.property,entry n y y.property,div_mul_eq_mul_div,le_div_iff₀ rt]
      simpa only [mul_comm (r^(1+α))] using ((H n).2 j i).2 x (incl x.property) y (incl y.property)
    exact (vector_derivative_bound _ hp comp).trans_eq (by dsimp [B,d]; ring)
  have equi : TailEquicontinuous (fun n (x : O) => J n x.val) := by
    intro x ε he
    have cont : Continuous (fun t : ℝ => B*t^α) := continuous_const.mul (Real.continuous_rpow_const ha.le)
    obtain ⟨δ,hd,small⟩:=Metric.continuous_iff.mp cont 0 ε he
    refine ⟨δ,hd,Eventually.of_forall fun n y hy => ?_⟩
    have hdist : ‖y.val-x.val‖<δ := hy
    have hs:=small ‖y.val-x.val‖ (by simpa using hdist)
    rw [Real.dist_eq,Real.zero_rpow ha.ne',mul_zero,sub_zero] at hs
    simpa only [dist_eq_norm] using (osc n y x).trans_lt ((le_abs_self _).trans_lt hs)
  obtain ⟨ψ,w,hψ,near,cont,uniform⟩:=extract_on_tails _ (fun x : O => ⟨_,Eventually.of_forall (fun n => bound n x)⟩) equi
  let W (x : E):=if h : x∈O then w ⟨x,h⟩ else 0
  have restrict (x : O) : W x.val=w x := dif_pos x.property
  have wc : ContinuousOn W O := continuousOn_iff_continuous_restrict.mpr (by
    rw [show O.domRestrict W=w from funext restrict]
    exact cont)
  have unif : TendstoLocallyUniformlyOn (fun n => J (ψ n)) W atTop O := by
    apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
    simpa only [comp_def,restrict] using uniform
  have hd (x : E) (hx : x∈O) : HasFDerivAt v (W x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball unif (fun n z hz => (diff (ψ n) z hz).hasFDerivAt)
      (fun z hz => (hv z hz).comp (hθ.comp hψ).tendsto_atTop) hx
  refine ⟨contDiffAt_one_iff.mpr ⟨W,O,ball_mem_nhds _ (half_pos hr),wc,hd⟩,θ ∘ ψ,hθ.comp hψ,fun n => diff (ψ n) _ o0,?_⟩
  rw [(hd 0 o0).fderiv]
  exact (restrict ⟨0,o0⟩).symm ▸ near.pointwise ⟨0,o0⟩

/-- Specialization to a sequence with pointwise convergence on the whole chart. -/
theorem interior_jet_limit {f : ℕ → I → E → ℝ} {v : E → E} {r α A : ℝ}
    (hr : 0<r) (ha : 0<α) (hA : 0≤A) (hv : ∀ x, Tendsto (fun n => vectorize (f n) x) atTop (𝓝 (v x)))
    (reg : ∀ᶠ n in atTop, (∀ j x, x∈closedBall (0:E) (r/2) → DifferentiableAt ℝ (f n j) x) ∧
      ∀ j i, ScaledBounds (chartGrad (f n) j i) (closedBall 0 (r/2)) r α A) :
    ContDiffAt ℝ 1 v 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n,DifferentiableAt ℝ (vectorize (f (φ n))) 0) ∧
      Tendsto (fun n => fderiv ℝ (vectorize (f (φ n))) 0) atTop (𝓝 (fderiv ℝ v 0)) :=
  interior_jet_limit_on hr ha hA (fun x _ => hv x) reg

end Ricci5.Kummer.Concentration
