import Ricci5.EguchiHansonHeatCylinder
import Ricci5.CapStrongDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A spacetime maximum in the two affine charts is incompatible with
the signed Laplace inequality. Only the left derivative is needed at T. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

open Ricci5.Kummer.CapHeat

structure AncientSubheat (a c T : ℝ) (f : Quantity) where
  ft : Quantity
  fz : Quantity
  fzz : Quantity
  continuous : ∀ i, ContinuousOn (fun q : HeatPoint => f q.1 q.2.1 i q.2.2) (pastSet T)
  glue : ∀ t≤T, ∀ z, Compatible (f t z)
  dt : ∀ t≤T, ∀ z i x, HasDerivWithinAt (fun r => f r z i x) (ft t z i x) (Iic T) t
  dz : ∀ t≤T, ∀ z i x, HasDerivAt (fun y => f t y i x) (fz t z i x) z
  dzz : ∀ t≤T, ∀ z i x, HasDerivAt (fun y => fz t y i x) (fzz t z i x) z
  smooth : ∀ t≤T, ∀ z i, ContDiff ℝ 2 (f t z i)
  pde : ∀ t≤T, ∀ z i x, ft t z i x≤c*fzz t z i x+lap a (f t z i) x

def penalize (f : Quantity) (η D δ T z₀ : ℝ) : Quantity :=
  fun t z i x => f t z i x+η*fibreSquare x+D*(t-T)-δ*(z-z₀)^2

variable {a c s T l u L η D δ z₀ : ℝ} {f : Quantity}

theorem lap_lower (ha : 0<a) (p : C2) : 16*a^2≤lap a fibreSquare p := by
  rw [lap_fibreSquare]
  have h : a^2≤Q a p := by
    rw [Q,Real.le_sqrt (sq_nonneg _) (by have := fibreSquare_nonneg p; positivity)]
    nlinarith [fibreSquare_nonneg p]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0≤(16:ℝ))).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (fibreSquare_nonneg p)) (Q_pos ha p).le))

theorem AncientSubheat.no_peak (h : AncientSubheat a c T f) (ha : 0<a) (hc : 0≤c)
    (he : 0<η) (cut : D+2*c*δ<η*(16*a^2)) {t z : ℝ} {i : Bool} {p : C2}
    (m : t∈Ioc s T) (n : z∈Ioo l u) (q : fibreSquare p<L)
    (top : ∀ r y w, (r,y,w)∈cylinder s T l u L →
      penalize f η D δ T z₀ r y i w≤penalize f η D δ T z₀ t z i p) : False := by
  have P : p∈fibreSquare ⁻¹' Iic L := q.le
  have Z : z∈Icc l u := ⟨n.1.le,n.2.le⟩
  have A : t∈Icc s T := ⟨m.1.le,m.2⟩
  have mx : IsLocalMax (fun w => f t z i w+η*fibreSquare w) p := by
    filter_upwards [fibreSquare_smooth.continuous.continuousAt.eventually
      (gt_mem_nhds q)] with w hw
    have e := top t z w ⟨A,Z,(show fibreSquare w<L from hw).le⟩
    unfold penalize at e
    change f t z i w+η*fibreSquare w ≤ f t z i p+η*fibreSquare p
    linarith only [e]
  have cl := lap_nonpos_at_max ha
    (((h.smooth t m.2 z i).continuous.add (continuous_const.mul
      fibreSquare_smooth.continuous)).continuousAt) mx
  change lap a (fun w => f t z i w+η*fibreSquare w) p≤0 at cl
  rw [lap_add_barrier (h.smooth t m.2 z i)] at cl
  have tm : 0≤h.ft t z i p+D := by
    let w := extendPast T (fun r => f r z i p) (fun r => h.ft r z i p)
    have d : HasDerivAt w (h.ft t z i p) t :=
      extendPast_deriv (fun r b => h.dt r b z i p) m.2
    have e : HasDerivAt (fun r => w r+D*(r-T)) (h.ft t z i p+D) t := by
      simpa using! d.add (((hasDerivAt_id' t).sub_const T).const_mul D)
    rw [←e.deriv]
    apply FlatHeat.past_derivative m.1 e.differentiableAt
    intro r b
    have v := top r z p ⟨⟨b.1,b.2.trans m.2⟩,Z,P⟩
    unfold w
    rw [extendPast_eq (b.2.trans m.2),extendPast_eq m.2]
    unfold penalize at v
    linarith
  have az : h.fzz t z i p-δ*2≤0 := by
    let g := fun y => f t y i p-δ*(y-z₀)^2
    have j (y) : HasDerivAt g (h.fz t y i p-δ*(2*(y-z₀))) y := by
      simpa [g] using! (h.dz t m.2 y i p).sub ((((hasDerivAt_id' y).sub_const z₀).pow 2).const_mul δ)
    have k : HasDerivAt (fun y => h.fz t y i p-δ*(2*(y-z₀))) (h.fzz t z i p-δ*2) z := by
      simpa using! (h.dzz t m.2 z i p).sub
        ((((hasDerivAt_id' z).sub_const z₀).const_mul 2).const_mul δ)
    have peak : IsLocalMax g z := by
      filter_upwards [isOpen_Ioo.mem_nhds n] with y hy
      have v := top t y p ⟨A,⟨hy.1.le,hy.2.le⟩,P⟩
      unfold penalize at v
      change g y≤g z
      unfold g
      linarith
    have v := FlatCone.line_second_nonpos peak (j z).continuousAt
    rw [show deriv g=fun y => h.fz t y i p-δ*(2*(y-z₀)) from funext fun y => (j y).deriv,
      k.deriv] at v
    exact v
  linarith only [tm,cut,cl,h.pde t m.2 z i p,mul_nonpos_of_nonneg_of_nonpos hc az,
    mul_le_mul_of_nonneg_left (lap_lower ha p) he.le]

end Ricci5.Kummer.EHMaximum
