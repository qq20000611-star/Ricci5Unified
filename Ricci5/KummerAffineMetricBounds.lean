import Ricci5.KummerCoreArithmetic
import Ricci5.KummerSeedDensityBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Bounds for the full Hermitian metric in either affine chart, including
the exceptional divisor and chart parameters far from the coordinate origin. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Radial

theorem affine_momentum_bounds {P : BackgroundScale} (ha : P.a≤1) (hs : P.a^2≤P.S)
    (p : affineDomain) : P.a^2≤capQ P.a P.S p ∧ capQ P.a P.S p≤2 := by
  let x := radiusSq p.val
  have hx : 0≤x := radiusSq_nonneg _
  have one : x≤1 := (le_of_lt p.property).trans (core_sq_le.trans (by norm_num))
  have form := momentum_sq P.a P.S x
  have nonneg : 0≤momentum P.a P.S x := Real.sqrt_nonneg _
  change P.a^2≤momentum P.a P.S x ∧ momentum P.a P.S x≤2
  constructor
  · by_cases bound : x≤P.S
    · rw [cutoff_inner ((div_le_one P.hS).mpr bound),mul_one] at form
      nlinarith only [form,sq_nonneg x,nonneg,sq_nonneg P.a]
    · have H := mul_nonneg (by positivity : 0≤P.a^4) (cutoff_nonneg (x/P.S))
      have lower : x≤momentum P.a P.S x := by nlinarith only [form,H,nonneg,hx]
      exact hs.trans ((le_of_not_ge bound).trans lower)
  · have small := pow_le_one₀ P.ha.le ha (n:=4)
    have coeff := mul_le_of_le_one_right (by positivity : 0≤P.a^4) (cutoff_le_one (x/P.S))
    nlinarith only [form,coeff,small,pow_le_one₀ hx one (n:=2)]

theorem affine_density_bounds {P : BackgroundScale} (hs : seedError P≤1/2) (b : Tip) (s : Bool)
    (p : affineDomain) : 1/2≤capD P.a P.S p ∧ capD P.a P.S p≤2 := by
  have e := abs_le.mp (background_density_error P (chartParam b s p))
  rw [P.relativeDensity_cap b s p] at e
  constructor <;> linarith only [e.1,e.2,hs]

private theorem fst_bound (w : C2) : ‖w.1‖≤‖w‖ := le_max_left _ _
private theorem snd_bound (w : C2) : ‖w.2‖≤‖w‖ := le_max_right _ _

theorem affine_weight_bounds (p : C2) :
    1≤CapMetric.weight p.1 ∧ CapMetric.weight p.1≤(1+‖p‖)^2 ∧ ‖coefficient p‖≤2*(1+‖p‖)^2 := by
  have one : 1≤CapMetric.weight p.1 := by unfold CapMetric.weight; linarith [Complex.normSq_nonneg p.1]
  have sq := pow_le_pow_left₀ (norm_nonneg _) (fst_bound p) 2
  have prod := mul_le_mul (snd_bound p) (fst_bound p) (norm_nonneg _) (norm_nonneg _)
  refine ⟨one,?_,?_⟩
  · rw [CapMetric.weight,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg p]
  · simp only [coefficient,norm_mul,norm_star,show ‖(2:ℂ)‖=2 by norm_num]
    nlinarith [norm_nonneg p]

theorem affine_vertical_bound (p v : C2) : ‖vertical p v‖≤3*(1+‖p‖)^2*‖v‖ := by
  obtain ⟨wlo,wup,coeff⟩ := affine_weight_bounds p
  have hp := mul_le_mul wup (snd_bound v) (norm_nonneg _) (sq_nonneg _)
  have hq := mul_le_mul coeff (fst_bound v) (norm_nonneg _) (by positivity : 0≤2*(1+‖p‖)^2)
  have tri := norm_add_le ((CapMetric.weight p.1:ℂ)*v.2) (coefficient p*v.1)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos p.1)] at tri
  change ‖(CapMetric.weight p.1:ℂ)*v.2+coefficient p*v.1‖≤_
  linarith only [tri,hp,hq]

/-- Polynomial comparison with the ordinary coordinate norm, without a
bound on the angular affine coordinate. The squared powers suffice for
transferring Hölder estimates with a small positive exponent. -/
theorem affine_metric_bounds {P : BackgroundScale} (ha : P.a≤1) (hs : P.a^2≤P.S)
    (small : seedError P≤1/2) (b : Tip) (s : Bool) (p : affineDomain) (v : C2) :
    P.a^2*backgroundEnergy P.a P.S p v≤11*(1+‖p.val‖)^4*‖v‖^2 ∧
    P.a^2*‖v‖^2≤40*(1+‖p.val‖)^8*backgroundEnergy P.a P.S p v := by
  let W := CapMetric.weight p.val.1
  let H := 1+‖p.val‖
  let Q := capQ P.a P.S p
  let D := capD P.a P.S p
  let E := backgroundEnergy P.a P.S p v
  let U := ‖v.1‖
  let V := ‖vertical p v‖
  have ⟨qlo,qhi⟩ := affine_momentum_bounds ha hs p
  have ⟨dlo,dhi⟩ := affine_density_bounds small b s p
  have ⟨wlo,whi,coef⟩ := affine_weight_bounds p
  change P.a^2≤Q at qlo
  change Q≤2 at qhi
  change (1:ℝ)/2≤D at dlo
  change D≤2 at dhi
  change 1≤W at wlo
  change W≤H^2 at whi
  have qpos : 0<Q := (sq_pos_of_pos P.ha).trans_le qlo
  have wpos : 0<W := zero_lt_one.trans_le wlo
  have one : 1≤H := le_add_of_nonneg_right (norm_nonneg _)
  have h4 := one_le_pow₀ one (n:=4)
  have h8 := one_le_pow₀ one (n:=8)
  have ale := pow_le_one₀ P.ha.le ha (n:=2)
  have he : E=Q/W^2*U^2+D/(4*Q)*V^2 := by
    simp only [E,backgroundEnergy,energy,Complex.normSq_eq_norm_sq,W,Q,D,U,V]
  have first : 0≤Q/W^2*U^2 := by positivity
  have dpos : 0<D := by linarith
  have second : 0≤D/(4*Q)*V^2 := by positivity
  have ep : 0≤E := he ▸ add_nonneg first second
  have lower1 : P.a^2*U^2≤H^4*E := by
    have den : W^2≤H^4 := by simpa only [←pow_mul] using pow_le_pow_left₀ wpos.le whi 2
    have key : Q*U^2≤W^2*E := by
      calc
        _ = W^2*(Q/W^2*U^2) := by field_simp [wpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (he ▸ le_add_of_nonneg_right second) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right qlo (sq_nonneg _)).trans (key.trans (mul_le_mul_of_nonneg_right den ep))
  have lower2 : V^2≤16*E := by
    have cf : 1/16≤D/(4*Q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have vup := (mul_le_mul_of_nonneg_right cf (sq_nonneg V)).trans (he ▸ le_add_of_nonneg_left first)
    linarith only [vup]
  constructor
  · have c1 : Q/W^2≤2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [one_le_pow₀ wlo (n:=2)])
    have c2 : P.a^2*(D/(4*Q))≤1 := by
      rw [←mul_div_assoc,div_le_one (by positivity : 0<4*Q)]
      have h := mul_le_mul_of_nonneg_left dhi (sq_nonneg P.a)
      linarith
    have bu : U^2≤‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) (fst_bound v) 2
    have bv : V^2≤9*H^4*‖v‖^2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (affine_vertical_bound p v) 2).trans_eq ?_
      dsimp [H]; ring
    have upper1 := mul_le_mul (mul_le_mul ale c1 (by positivity) zero_le_one) bu (sq_nonneg U) (by norm_num : (0:ℝ)≤1*2)
    have upper2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg V)
    change P.a^2*E≤11*H^4*‖v‖^2
    rw [he]
    nlinarith only [upper1,upper2,bv,mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖v‖)]
  · have v2 : ‖v.2‖≤V+2*H^2*U := by
      have eqn : (W:ℂ)*v.2=vertical p v-coefficient p*v.1 := by dsimp [W,vertical]; ring
      have bound := norm_sub_le (vertical p v) (coefficient p*v.1)
      rw [←eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wpos,norm_mul] at bound
      have b₁ := mul_le_mul_of_nonneg_right wlo (norm_nonneg v.2)
      have b₂ := mul_le_mul_of_nonneg_right coef (norm_nonneg v.1)
      change ‖v.2‖≤‖vertical p v‖+2*(1+‖p.val‖)^2*‖v.1‖
      linarith only [bound,b₁,b₂]
    have v2sq : ‖v.2‖^2≤2*V^2+8*H^4*U^2 := by
      have square := pow_le_pow_left₀ (norm_nonneg _) v2 2
      nlinarith only [square,sq_nonneg (V-2*H^2*U)]
    have extra : H^4≤H^8 := by
      calc
        _ ≤ H^4*H^4 := le_mul_of_one_le_right (by positivity) h4
        _ = _ := by ring
    have r₁ := mul_le_mul_of_nonneg_left lower1 (show 0≤H^4 by positivity)
    have r₂ := mul_le_mul ale lower2 (sq_nonneg V) (by norm_num : (0:ℝ)≤1)
    have r₃ := mul_le_mul_of_nonneg_right h8 ep
    have r₄ := mul_le_mul_of_nonneg_right extra ep
    change P.a^2*‖v‖^2≤40*H^8*E
    rw [Prod.norm_def]
    rcases max_cases ‖v.1‖ ‖v.2‖ with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    · change P.a^2*U^2≤_
      linarith only [lower1,r₄,mul_nonneg (show 0≤H^8 by positivity) ep]
    · have v2a := mul_le_mul_of_nonneg_left v2sq (sq_nonneg P.a)
      nlinarith only [r₁,r₂,r₃,v2a]

end Ricci5.Kummer.Variational
