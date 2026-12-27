import Ricci5.KummerGlobalHolderTransfer
import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A uniform estimate on the actual nonlinear volume error in the full
forcing norm of the compact K3 Schauder inverse. On a=R^8 the loss
is at most R⁻²¹, against the R²⁶ gained by the determinant source. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

private theorem marked_factor_eighth {R : ℝ} (pos : 0<R) {P : BackgroundScale} (ha : P.a=R^8)
    (one : P.a≤1) {c : LocalPatch} {h : ℝ} (ok : Admissible P h c) :
    R^20≤(scalarRowFactor P (-(1/4):ℝ) c)^2 := by
  have fac := scalarRowFactor_lower (δ:=(-(1/4):ℝ)) (by norm_num) one ok
  have powF : P.a^(1-(-(1/4):ℝ))=R^10 := by
    rw [ha,←Real.rpow_natCast R 8,←Real.rpow_mul pos.le]
    norm_num
  rw [powF] at fac
  exact (show R^20=(R^10)^2 by ring).trans_le (pow_le_pow_left₀ (by positivity) fac 2)

theorem global_quadratic_forcing {α : ℝ} (hα : 0<α) (hsα : 368*α≤1) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ {f : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → ∀ {B : ℝ}, 0≤B →
      ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P f) B →
      ScalarForcingBound P (-(1/4):ℝ) α (mongeDensity P f 0) (K*B^2/R^21) := by
  let δ : ℝ := -(1/4)
  have α1 : α<1 := by linarith only [hα,hsα]
  obtain ⟨ε,d,C₀,C₁,he,hd,_,h1,sca⟩ := uniform_scalar_schauder (δ:=δ) (by norm_num [δ]) (by norm_num [δ]) hα α1
  obtain ⟨r,hr,good⟩ := eighth_radius_data he
  obtain ⟨L,hL,localBd⟩ := marked_quadratic_holder α1.le
  obtain ⟨C,hC,gl⟩ := global_holder_from_marked hα.le hd
  have cpos := zero_lt_one.trans_le hC
  refine ⟨r,6*(12+L)*C*C₁^2,hr,by positivity,?_⟩
  intro R hR P ha hS f hf B hB source
  have pos := hR.1
  obtain ⟨one,small,a1,aS,se,rho⟩ := good R hR P ha hS
  let g := mongeDensity P f 0
  let A := C₁*B
  let V := (12+L)*A^2/R^20
  have a0 : 0≤A := mul_nonneg h1.le hB
  have v0 : 0≤V := by dsimp only [V]; positivity
  have R20 : 0<R^20 := pow_pos pos _
  have R21 : 0<R^21 := pow_pos pos _
  have density (p : Resolved) : 1/2≤P.relativeDensity p := by
    linarith only [(abs_le.mp (background_density_error P p)).1,se]
  have values (p : Resolved) : |g p|≤V := by
    obtain ⟨m,s,ds,_,ok,⟨z,hz,pz⟩,est⟩ := sca P small p
    have sp := hd.trans_le ds
    have grad := (est hf hB source).2
    have zh := closedBall_subset_closedBall (x:=(0:E)) (by linarith : s/4≤s/2) hz
    have bound := marked_quadratic_bound ok sp.le zh pz hf a0 grad
    have fac := marked_factor_eighth pos ha a1 ok
    have wf := mul_le_mul fac (density p) (by norm_num : (0:ℝ)≤1/2) (sq_nonneg _)
    have q := (mul_le_mul_of_nonneg_right wf (abs_nonneg (g p))).trans bound
    have cA := mul_nonneg hL (sq_nonneg A)
    apply (le_div_iff₀ R20).mpr
    dsimp only [V,g] at *
    nlinarith only [q,cA,sq_nonneg A]
  have charts (p : Resolved) : ∃ (m : LocalPatch) (s : ℝ), d≤s ∧ s≤1 ∧ Admissible P s m ∧
      (∃ z∈closedBall (0:E) (s/4), AtCoordinate P p z m) ∧
      ∀ z∈closedBall (0:E) (s/2), ∀ w∈closedBall (0:E) (s/2), ∀ u v,
      AtCoordinate P u z m → AtCoordinate P v w m → |g u-g v|≤V*‖w-z‖^α := by
    obtain ⟨m,s,ds,s1,ok,located,est⟩ := sca P small p
    refine ⟨m,s,ds,s1,ok,located,?_⟩
    intro z hz w hw u v uz vw
    have sp := hd.trans_le ds
    have grad := (est hf hB source).2
    have b := localBd P δ s A m sp.le s1 ok se z hz w hw u v uz vw hf a0 grad
    have fac := marked_factor_eighth pos ha a1 ok
    have bound := (mul_le_mul_of_nonneg_right fac (abs_nonneg (g u-g v))).trans b
    rw [norm_sub_rev z w] at bound
    have coeff : 12+L*(P.a^4/P.S^3)≤12+L := add_le_add_right (mul_le_of_le_one_right hL rho) _
    have t := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (sq_nonneg A))
      (Real.rpow_nonneg (norm_nonneg (w-z)) α))
    change |g u-g v|≤((12+L)*A^2/R^20)*‖w-z‖^α
    rw [div_mul_eq_mul_div,le_div_iff₀ R20,mul_comm _ (R^20)]
    exact bound.trans t
  let W := 3*V*(C/R)
  have w0 : 0≤W := by dsimp only [W]; positivity
  have vW : V≤W := by
    have cdiv : 1≤C/R := (one_le_div pos).mpr (one.trans hC)
    exact (show V≤3*V by linarith).trans (le_mul_of_one_le_right (by positivity) cdiv)
  have loss : (C/P.a^46)^α≤C/R := ha ▸ eighth_holder_loss pos one hC hα.le hsα
  have result := ordinary_to_scalar_forcing (δ:=δ) (by norm_num [δ]) hα.le a1 w0 (fun p => (values p).trans vW)
    (fun hh h1' ok x hx y hy p q px qy => by
      have est := gl a1 aS se v0 v0 values charts h1' ok x hx y hy p q px qy
      change |g p-g q|≤W*‖y-x‖^α
      have scale := mul_le_mul_of_nonneg_left loss (by positivity : 0≤V+2*V)
      have eqn : (V+2*V)*(C/R)=W := by dsimp only [W]; ring
      exact est.trans (mul_le_mul_of_nonneg_right (scale.trans_eq eqn) (Real.rpow_nonneg (norm_nonneg _) _)))
  have eqn : 2*W=6*(12+L)*C*C₁^2*B^2/R^21 := by
    dsimp only [W,V,A]; field_simp [pos.ne']; ring
  exact eqn ▸ result

end Ricci5.Kummer.Variational
