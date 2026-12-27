import Ricci5.KummerAffineMetricBounds
import Ricci5.KummerPhysicalGradientChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Polynomial distortion of the normalized moving affine coordinates.
The comparison is valid for all admissible cores, including those whose
center goes to infinity in an affine coordinate on the exceptional sphere. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration HodgeAffine

private theorem fst_le (v : C2) : ‖v.1‖≤‖v‖ := le_max_left _ _
private theorem snd_le (v : C2) : ‖v.2‖≤‖v‖ := le_max_right _ _

private theorem unit_momentum_bounds (p : C2) :
    1≤EHMaximum.Q 1 p ∧ EHMaximum.Q 1 p≤2*(1+‖p‖)^3 := by
  let H := 1+‖p‖
  let b := radiusSq p
  let q := EHMaximum.Q 1 p
  have h := Real.sq_sqrt (show 0≤(1:ℝ)^4+fibreSquare p by nlinarith [fibreSquare_nonneg p])
  change q^2=1^4+fibreSquare p at h
  have rb : b^2=fibreSquare p := radiusSq_square p
  have hp : 0<q := EHMaximum.Q_pos (by norm_num) _
  have bpos : 0≤b := radiusSq_nonneg _
  have up : b≤H^3 := by
    calc
      _ ≤ H*H^2 := mul_le_mul ((snd_le p).trans (by dsimp [H]; linarith)) (affine_weight_bounds p).2.1
        (CapMetric.weight_pos _).le (by dsimp [H]; positivity)
      _ = _ := by ring
  have add : q≤1+b := by nlinarith only [h,rb,bpos,hp]
  have h3 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg p)) (n:=3)
  change 1≤q ∧ q≤2*H^3
  exact ⟨by nlinarith only [h,fibreSquare_nonneg p,hp],by dsimp [H] at *; linarith only [add,up,h3]⟩

theorem centered_frame_bounds (p : C2) :
    CenteredCap.gain p≤(1+‖p‖)^2 ∧ (CenteredCap.gain p)⁻¹≤2*(1+‖p‖)^3 ∧
      ‖CenteredCap.tilt p‖≤2*(1+‖p‖)^2 := by
  let q := EHMaximum.Q 1 p
  have ⟨lo,up⟩ := unit_momentum_bounds p
  have ⟨wlo,whi,coef⟩ := affine_weight_bounds p
  have qpos := EHMaximum.Q_pos (by norm_num : (0:ℝ)<1) p
  have rt : 1≤Real.sqrt q := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using lo)
  have sr : Real.sqrt q≤q := by
    have e := Real.sq_sqrt qpos.le
    nlinarith only [e,lo,mul_nonneg (sub_nonneg.mpr rt) (zero_le_one.trans rt)]
  constructor
  · exact (div_le_self (CapMetric.weight_pos _).le rt).trans whi
  constructor
  · rw [CenteredCap.gain,inv_div]
    exact (div_le_self (Real.sqrt_nonneg _) wlo).trans (sr.trans up)
  · change ‖-coefficient p/(CapMetric.weight p.1:ℂ)‖≤_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (CapMetric.weight_pos _)]
    exact (div_le_self (norm_nonneg _) wlo).trans coef

private theorem tangent_bound (T : Frame) (K : ℝ) (b : ‖T.base‖≤K) (s : ‖T.shear‖≤K) (f : ‖T.fibre‖≤K) (v : C2) :
    ‖T.tangent v‖≤2*K*‖v‖ := by
  have hp := (norm_nonneg _).trans b
  have lhs (d : ℂ) (k : ‖d‖≤K) (x : ℂ) (xv : ‖x‖≤‖v‖) : ‖d*x‖≤K*‖v‖ := by
    rw [norm_mul]; exact mul_le_mul k xv (norm_nonneg _) hp
  rw [Frame.tangent_apply,Prod.norm_def,max_le_iff]
  exact ⟨(lhs _ b _ (fst_le v)).trans (by nlinarith [mul_nonneg hp (norm_nonneg v)]),
    (norm_add_le _ _).trans (by linarith only [lhs _ s _ (fst_le v),lhs _ f _ (snd_le v)])⟩

set_option maxHeartbeats 800000 in
theorem adapted_frame_distortion (p v : C2) :
    ‖(CenteredCap.adapted p).tangent v‖≤4*(1+‖p‖)^4*‖v‖ ∧
    ‖CenteredCap.back p v‖≤4*(1+‖p‖)^4*‖v‖ := by
  let H := 1+‖p‖
  let K := 2*H^4
  have one : 1≤H := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : H^2≤H^4 := pow_le_pow_right₀ one (by decide : 2≤4)
  have h3 : H^3≤H^4 := pow_le_pow_right₀ one (by decide : 3≤4)
  have ⟨g,inv,tilt⟩ := centered_frame_bounds p
  have gn : ‖(CenteredCap.gain p:ℂ)‖=CenteredCap.gain p :=
    (Complex.norm_real _).trans (abs_of_pos (CenteredCap.gain_pos _))
  have bn : ‖(CenteredCap.gain p:ℂ)‖≤K := by rw [gn]; change _≤2*H^4; nlinarith only [g,h2,sq_nonneg (H^2)]
  have fn : ‖(CenteredCap.gain p:ℂ)⁻¹‖≤K := by rw [norm_inv,gn]; exact inv.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have sn : ‖CenteredCap.tilt p*(CenteredCap.gain p:ℂ)‖≤K := by
    rw [norm_mul,gn]
    have bd := mul_le_mul tilt g (CenteredCap.gain_pos p).le (by positivity : 0≤2*(1+‖p‖)^2)
    refine bd.trans_eq ?_; dsimp [K,H]; ring
  let T : Frame := ⟨(CenteredCap.gain p:ℂ)⁻¹,-(CenteredCap.tilt p*(CenteredCap.gain p:ℂ)),(CenteredCap.gain p:ℂ)⟩
  have invForm : CenteredCap.back p v=T.tangent v := by
    rw [Frame.tangent_apply]; dsimp [T,CenteredCap.back]; congr 1; ring
  have fill (a : ℝ) (bd : a≤2*K*‖v‖) : a≤4*(1+‖p‖)^4*‖v‖ := by dsimp [K,H] at bd; linarith only [bd]
  refine ⟨fill _ (tangent_bound (CenteredCap.adapted p) K bn sn fn v),?_⟩
  rw [invForm]
  exact fill _ (tangent_bound T K fn (by change ‖-(_ : ℂ)‖≤K; rwa [norm_neg]) bn v)

end Ricci5.Kummer.Variational
