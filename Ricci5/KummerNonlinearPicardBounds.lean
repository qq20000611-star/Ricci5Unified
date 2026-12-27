import Ricci5.KummerGlobalNonlinearDifference
import Ricci5.KummerPicardRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The untruncated quadratic determinant iteration preserves a fixed
ball and the successive trace forcings decay geometrically, uniformly
along the Kummer degeneration. The linear equations here are those
solved by the smooth compact Poisson solver. -/
noncomputable section
open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

private theorem zero_monge (P : BackgroundScale) (x : Resolved) :
    mongeLinear P (fun _ => 0) x=0 ∧ mongeDensity P (fun _ => 0) 0 x=0 := by
  let z := fun _ : Resolved => (0:ℝ)
  have sm : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) z := contMDiff_const
  exact ⟨by simpa only [zero_mul,add_zero] using mongeLinear_combine P sm sm 0 0 x,
    by simpa only [zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_add] using mongeDensity_polynomial P sm 0 0 x⟩

theorem picard_forcing_bounds {P : BackgroundScale} {δ α K S : ℝ} (hK : 0≤K) (hS : 0<S)
    (small : K*S≤1/20) {g : Resolved → ℝ} (seed : ScalarForcingBound P δ α g S)
    (quad : ∀ {v : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) v → ∀ {B : ℝ}, 0≤B →
      ScalarForcingBound P δ α (mongeLinear P v) B → ScalarForcingBound P δ α (mongeDensity P v 0) (K*B^2))
    (u : ℕ → Resolved → ℝ) (smooth : ∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n))
    (initial : u 0=fun _ => 0)
    (step : ∀ n x, mongeLinear P (u (n+1)) x=g x-mongeDensity P (u n) 0 x) (n : ℕ) :
    ScalarForcingBound P δ α (mongeLinear P (u n)) (2*S) ∧
    ScalarForcingBound P δ α (fun x => mongeLinear P (u (n+1)) x-mongeLinear P (u n) x)
      (S*(1/2:ℝ)^n) := by
  let L (n : ℕ) := mongeLinear P (u n)
  let Q (n : ℕ) := mongeDensity P (u n) 0
  have lz : L 0=fun _ => 0 := by funext x; dsimp only [L]; rw [initial]; exact (zero_monge P x).1
  have qz : Q 0=fun _ => 0 := by funext x; dsimp only [Q]; rw [initial]; exact (zero_monge P x).2
  have succ (k : ℕ) : L (k+1)=(fun x => g x-Q k x) := funext (step k)
  have twop : 0<2*S := by linarith
  have invBd (k : ℕ) : ScalarForcingBound P δ α (L k) (2*S) := by
    induction k with
    | zero => rw [lz]; exact (scalar_zero_forcing P δ α).weaken twop.le
    | succ k ih =>
      rw [succ]
      apply (seed.difference (quad (smooth k) twop.le ih)).weaken
      nlinarith only [mul_le_mul_of_nonneg_right small hS.le,hS.le]
  refine ⟨invBd n,?_⟩
  change ScalarForcingBound P δ α (fun x => L (n+1) x-L n x) (S*(1/2:ℝ)^n)
  induction n with
  | zero => simpa only [succ,qz,lz,sub_zero,pow_zero,mul_one] using seed
  | succ n ih =>
    let d := S*(1/2:ℝ)^n
    let v := fun x => u (n+1) x-u n x
    have dp : 0<d := by dsimp [d]; positivity
    have ds : d≤S := mul_le_of_le_one_right hS.le (pow_le_one₀ (by norm_num) (by norm_num))
    have sv : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) v := (smooth (n+1)).sub (smooth n)
    have diff : mongeLinear P v=(fun x => L (n+1) x-L n x) := by
      funext x
      simpa only [one_mul,neg_one_mul,sub_eq_add_neg,v,L] using mongeLinear_combine P (smooth (n+1)) (smooth n) 1 (-1) x
    have bd : ScalarForcingBound P δ α (mongeLinear P v) d := diff ▸ ih
    have inc := nonlinear_increment_bound quad (smooth n) sv twop dp (invBd n) bd
    have vadd : (fun y => u n y+v y)=u (n+1) := by funext x; dsimp [v]; ring
    rw [vadd] at inc
    have neg := inc.rescale (-1)
    simp only [abs_neg,abs_one,one_mul,neg_one_mul] at neg
    have e : (fun x => L (n+1+1) x-L (n+1) x)=(fun x => -(Q (n+1) x-Q n x)) := by
      funext x; rw [succ (n+1),succ n]; dsimp only; ring
    rw [e]
    apply neg.weaken
    have fac : K*(4*(2*S)+d)≤1/2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ds hK,small]
    exact (mul_le_mul_of_nonneg_right fac dp.le).trans_eq (by dsimp only [d]; rw [pow_succ]; ring)

theorem kummer_untruncated_picard {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) → ∀ n,
        ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P (u n)) (2*(M*R^26)) ∧
        ScalarForcingBound P (-(1/4):ℝ) α (fun x => mongeLinear P (u (n+1)) x-mongeLinear P (u n) x)
          ((M*R^26)*(1/2:ℝ)^n) := by
  obtain ⟨r,K,hr,hK,quad⟩ := global_quadratic_forcing hα hu
  obtain ⟨s,M,hs,hM,seed⟩ := scalar_seed_forcing_eighth hα.le (by linarith only [hα,hu])
  obtain ⟨e,he,tiny⟩ := picard_radius K M (lt_min hr hs)
  refine ⟨e,M,he,hM,?_⟩
  intro R hR P ha hS _ μ _ _ _ u smooth initial step n
  obtain ⟨less,small⟩ := tiny R hR
  obtain ⟨qr,sr⟩ := lt_min_iff.mp less
  have kp : 0≤K/R^21 := div_nonneg hK.le (pow_nonneg hR.1.le _)
  have sp : 0<M*R^26 := mul_pos hM (pow_pos hR.1 _)
  apply picard_forcing_bounds kp sp small (seed R ⟨hR.1,sr⟩ P ha hS μ) _ u smooth initial step n
  intro v hv B bp bound
  rw [div_mul_eq_mul_div]
  exact quad R ⟨hR.1,qr⟩ P ha hS hv bp bound

end Ricci5.Kummer.Variational
