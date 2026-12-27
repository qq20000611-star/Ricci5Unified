import Ricci5.KummerCoreArithmetic
import Ricci5.KummerQuadraticHolderRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Radius costs in the scalar Monge--Ampère forcing norm. These are
expressed in the physical parameter a=R^8 of the Kummer resolution. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration FibreWeight Forms

theorem scalar_factors_bounded {P : BackgroundScale} {δ h : ℝ} {c : LocalPatch} (hd : δ≤1)
    (ha : P.a≤1) (hh : 0<h) (h1 : h≤1) (ok : Admissible P h c) :
    0≤scalarRowFactor P δ c ∧ scalarRowFactor P δ c≤1 ∧ 0<rowWeight δ h c ∧ rowWeight δ h c≤1 := by
  have pair {r : ℝ} (hr : 0<r) (hr' : r≤1) :
      0≤r^2*multiplier r δ ∧ r^2*multiplier r δ≤1 := by
    rw [multiplier_eq hr,←Real.rpow_natCast r 2,←Real.rpow_add hr]
    have e : (↑(2:ℕ):ℝ)+ -(1+δ)=1-δ := by norm_num; ring
    rw [e]
    exact ⟨Real.rpow_nonneg hr.le _,Real.rpow_le_one hr.le hr' (sub_nonneg.mpr hd)⟩
  cases c with
  | core b s p => exact ⟨(pair P.ha ha).1,(pair P.ha ha).2,one_pos,le_rfl⟩
  | shell b s r z =>
    have pr := pair (P.ha.trans_le ok.1) (ok.2.1.trans core_le_one)
    exact ⟨pr.1,pr.2,one_pos,le_rfl⟩
  | window t => exact ⟨zero_le_one,le_rfl,Real.rpow_pos_of_pos hh _,Real.rpow_le_one hh.le h1 (sub_nonneg.mpr hd)⟩

theorem ordinary_to_scalar_forcing {P : BackgroundScale} {δ α B : ℝ} (hd : δ≤1) (hα : 0≤α)
    (ha : P.a≤1) (hB : 0≤B) {g : Resolved → ℝ} (values : ∀ p, |g p|≤B)
    (osc : ∀ {c : LocalPatch} {h : ℝ}, 0<h → h≤1 → Admissible P h c →
      ∀ x∈closedBall (0:E) h, ∀ y∈closedBall (0:E) h, ∀ p q,
      AtCoordinate P p x c → AtCoordinate P q y c → |g p-g q|≤B*‖y-x‖^α) :
    ScalarForcingBound P δ α g (2*B) := by
  intro c h hh h1 ok
  let F := scalarRowFactor P δ c
  let w := rowWeight δ h c
  obtain ⟨fn,f1,wp,w1⟩ := scalar_factors_bounded hd ha hh h1 ok
  have den : 0<w*h^α := mul_pos wp (Real.rpow_pos_of_pos hh _)
  have du : w*h^α≤1 := mul_le_one₀ w1 (Real.rpow_nonneg hh.le _) (Real.rpow_le_one hh.le h1 hα)
  have val {t : ℝ} : |F*(2*t)|≤2*|t| := by
    rw [abs_mul,abs_mul,abs_of_nonneg fn,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_left (by positivity) f1
  constructor
  · intro x hx p px
    apply (le_div_iff₀ wp).mpr
    exact (mul_le_of_le_one_right (abs_nonneg _) w1).trans ((val.trans (mul_le_mul_of_nonneg_left (values p) (by norm_num))))
  · intro x hx y hy p q px qy
    rw [←mul_sub,←mul_sub]
    have dd := osc hh h1 ok x hx y hy p q px qy
    rw [norm_sub_rev y x] at dd
    have scale : 2*B≤2*B/(w*h^α) := (le_div_iff₀ den).mpr (mul_le_of_le_one_right (by positivity) du)
    calc
      _ ≤ 2*|g p-g q| := val
      _ ≤ 2*(B*‖x-y‖^α) := mul_le_mul_of_nonneg_left dd (by norm_num)
      _ = 2*B*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg (norm_nonneg _) _)

theorem eighth_radius_data {ε : ℝ} (he : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      R≤1 ∧ SmallScale P ε ∧ P.a≤1 ∧ P.a^2≤P.S ∧ seedError P≤1/2 ∧ P.a^4/P.S^3≤1 := by
  have sm (n : ℕ) (hn : n≠0) : ∀ᶠ R : ℝ in 𝓝 0, R^n<ε :=
    (continuous_id.pow n).continuousAt.eventually_lt continuousAt_const (by simpa [hn] using he)
  have ct : Continuous (fun R : ℝ => cutoffDerivativeBound/2*R^28) := by fun_prop
  have er : ∀ᶠ R : ℝ in 𝓝 0, cutoffDerivativeBound/2*R^28<1/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp ((sm 8 (by decide)).and ((sm 2 (by decide)).and ((sm 14 (by decide)).and er)))
  refine ⟨min r 1,lt_min hr one_pos,?_⟩
  intro R hR P ha hs
  have pos := hR.1
  have one := (lt_min_iff.mp hR.2).2.le
  have data := inc (show R∈ball (0:ℝ) r by simpa [Real.dist_eq,abs_of_pos pos] using (lt_min_iff.mp hR.2).1)
  have ratio : P.a^2/P.S=R^14 := by rw [ha,hs]; field_simp [pos.ne']
  have ratio' : P.a^4/P.S^3=R^26 := by rw [ha,hs]; field_simp [pos.ne']
  refine ⟨one,?_,ha ▸ pow_le_one₀ pos.le one,?_,?_,ratio' ▸ pow_le_one₀ pos.le one⟩
  · unfold SmallScale; rw [ratio,ha,hs]; exact ⟨data.1,data.2.1,data.2.2.1⟩
  · exact (div_le_one P.hS).mp (ratio ▸ pow_le_one₀ pos.le one)
  · rw [seedError_eighth pos ha hs]; exact data.2.2.2.le

theorem eighth_holder_loss {R C α : ℝ} (hp : 0<R) (hu : R≤1) (hc : 1≤C)
    (ha : 0≤α) (ha' : 368*α≤1) : (C/(R^8)^46)^α≤C/R := by
  have cn := zero_le_one.trans hc
  have pa : 0<(R^8)^46 := by positivity
  rw [Real.div_rpow cn pa.le]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos pa α) hp).mpr
  have cp : C ^ α ≤ C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc (by linarith only [ha,ha'] : α≤1)
  have rp : R≤((R^8)^46)^α := by
    rw [←pow_mul,←Real.rpow_natCast R (8*46),←Real.rpow_mul hp.le]
    have e : ((↑(8*46:ℕ)):ℝ)*α=368*α := by norm_num
    rw [e]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hu ha'
  exact mul_le_mul cp rp hp.le cn

end Ricci5.Kummer.Variational
