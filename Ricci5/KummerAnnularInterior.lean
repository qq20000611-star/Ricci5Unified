import Ricci5.KummerAnnularChartRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform estimates on relative shells, including the moving cutoff.
The length of the shell and the gluing radius are independent variables.
All norms of the residual are evaluated in the displayed real coordinates. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Schauder

def centers : Set C2 := flatNorm ⁻¹' Icc (1/2:ℝ) 2

theorem centers_compact : IsCompact centers := by
  have hc : Continuous flatNorm := (normSq_smooth.continuous.comp continuous_fst).add
    (normSq_smooth.continuous.comp continuous_snd)
  apply (isCompact_closedBall (0:C2) 2).of_isClosed_subset (isClosed_Icc.preimage hc)
  intro z hz
  have h : Complex.normSq z.1+Complex.normSq z.2≤2 := hz.2
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  rw [mem_closedBall_zero_iff]
  change max ‖z.1‖ ‖z.2‖≤2
  exact max_le (by nlinarith [sq_nonneg ‖z.2‖]) (by nlinarith [sq_nonneg ‖z.1‖])

theorem center_cubes : ∃ r₀ : ℝ, 0<r₀ ∧ r₀≤1/2 ∧ ∀ z∈centers, ∀ x∈closedBall (0:E) r₀,
    1/4<flatNorm (location z x) ∧ flatNorm (location z x)<4 := by
  have hc : Continuous flatNorm := (normSq_smooth.continuous.comp continuous_fst).add
    (normSq_smooth.continuous.comp continuous_snd)
  let O := (fun v : C2 × E => flatNorm (location v.1 v.2)) ⁻¹' Ioo (1/4:ℝ) 4
  have ho : IsOpen O := isOpen_Ioo.preimage (hc.comp location_smooth.continuous)
  have sub : centers ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain rfl : x=0 := hx
    change 1/4<flatNorm (location z 0) ∧ flatNorm (location z 0)<4
    rw [location_zero]
    exact ⟨(by norm_num : (1:ℝ)/4<1/2).trans_le hz.1,hz.2.trans_lt (by norm_num)⟩
  obtain ⟨U,V,_,hv,hU,hV,hUV⟩ := generalized_tube_lemma centers_compact isCompact_singleton ho sub
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hV (mem_singleton 0)))
  refine ⟨min r (1/2),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  exact fun z hz x hx => hUV (a:=(z,x)) ⟨hU hz,hrV (closedBall_subset_closedBall (min_le_left _ _) hx)⟩

private def family (k j i : I) (v : Parameters × E) :=
  realProfile v.1.1 v.1.2.1 (location v.1.2.2 v.2) k j i

/-- The bound on the scaled coefficient norm is quantitative in t=(a/r)^4
and uniform even when r²/S tends to zero or to infinity. -/
theorem shell_coefficients :
    ∃ t₀ h₀ M : ℝ, 0<t₀ ∧ 0<h₀ ∧ 0≤M ∧
      (∀ z∈centers, ∀ x∈closedBall (0:E) h₀, 1/4<flatNorm (location z x) ∧ flatNorm (location z x)<4) ∧
      ∀ {a S r h α : ℝ}, 0<r → 0<S → (a/r)^4≤t₀ → 0<α → α≤1 → 0<h → h≤h₀ →
      ∀ z∈centers, CoefficientBounds (coefficients a S r z) 0 h α ((a/r)^4*M) := by
  obtain ⟨t₀,ht₀,hvol⟩ := density_window
  obtain ⟨h₀,hh₀,half,hcube⟩ := center_cubes
  let K : Set Parameters := Icc (0:ℝ) t₀ ×ˢ (Icc (0:ℝ) 9 ×ˢ centers)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod centers_compact)
  have reg (k j i : I) (v : Parameters × E) (hv : v∈K ×ˢ closedBall 0 h₀) :
      ContDiffAt ℝ (⊤ : ℕ∞) (family k j i) v := by
    have b := (hcube v.1.2.2 hv.1.2.2 v.2 hv.2).1
    have vol := hvol _ hv.1.1 _ hv.1.2.1 _ b.le
    have smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : Parameters × E => (w.1.1,w.1.2.1,location w.1.2.2 w.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk
        (location_smooth.comp (((contDiff_snd.comp contDiff_snd).comp contDiff_fst).prodMk contDiff_snd)))
    exact (profile_smooth k j i (v:=(v.1.1,v.1.2.1,location v.1.2.2 v.2)) hv.1.1.1 (by linarith)
      (by linarith)).comp v smooth.contDiffAt
  obtain ⟨M,hM,B⟩ := compact_profile_bounds hK h₀ family reg
  refine ⟨t₀,h₀,M,ht₀,hh₀,hM,hcube,?_⟩
  intro a S r h α hr hS ht₁ hα hα' hh hh' z hz
  let t:=(a/r)^4
  let s:=r^2/S
  let v : Parameters := (t,min s 9,z)
  have ht : t∈Icc (0:ℝ) t₀ := ⟨by dsimp [t]; positivity,ht₁⟩
  have hs : min s 9∈Icc (0:ℝ) 9 := ⟨le_min (div_nonneg (sq_nonneg _) hS.le) (by norm_num),min_le_right _ _⟩
  have hv : v∈K := ⟨ht,hs,hz⟩
  have inc : closedBall (0:E) h⊆closedBall 0 h₀ := closedBall_subset_closedBall hh'
  apply factored_bounds (f:=fun k j i x => family k j i (v,x)) hh ht.1 hM (hh'.trans half) hα hα'
  · intro k j i x hx
    have b := (hcube z hz x (inc hx)).1
    have D := hvol _ ht _ hs _ b.le
    obtain ⟨eqQ,eqD⟩ := bounded_parameter b t s
    unfold coefficients
    rw [inverse_scale hr hS]
    change ComplexChart.principal (chartMatrix (halfInverse (momentumN t s _) (densityN t s _) _)) k j i=_
    rw [eqQ,eqD]
    exact principal_expansion ht.1 (by linarith) (by linarith) k j i
  · intro k j i
    obtain ⟨amp,lip⟩ := B v hv k j i
    exact ⟨fun x hx => amp x (inc hx),fun x hx y hy => lip x (inc hx) y (inc hy)⟩

def InteriorAt (α h₀ C a S r : ℝ) (z : C2) : Prop :=
  ∀ (Ω : Set C2) (w : C2 → C2) {h U J : ℝ}, 0<h → h≤h₀ → 0≤U → 0≤J →
    IsOpen Ω → (∀ x∈closedBall (0:E) h, r • location z x∈Ω) → ContDiffOn ℝ (⊤ : ℕ∞) w Ω →
    (∀ j x, x∈closedBall (0:E) h → |localForm r z w j x|≤U) →
    (∀ k, HolderOn (physicalRows a S r z w k) (closedBall 0 h) α J) →
    ∀ j i, ScaledBounds (chartGrad (localForm r z w) j i) (closedBall 0 (h/2)) h α
      (C*(U+h^(1+α)*(r^2*J)))

private theorem apply_rows {α h₀ C ε a S r : ℝ} {z : C2}
    (est : ∀ (O : Set E) (o : E) (b : Coefficients) (u : I → E → ℝ) {h U J : ℝ},
      0<h → 0≤U → 0≤J → IsOpen O → closedBall o h⊆O →
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) → CoefficientBounds b o h α ε →
      (∀ j x, x∈closedBall o h → |u j x|≤U) → (∀ k, HolderOn (chartVariableRows b u k) (closedBall o h) α J) →
      ∀ j i, ScaledBounds (chartGrad u j i) (closedBall o (h/2)) h α (C*(U+h^(1+α)*J)))
    (hc : ∀ h, 0<h → h≤h₀ → CoefficientBounds (coefficients a S r z) 0 h α ε) : InteriorAt α h₀ C a S r z := by
  intro Ω w h U J hh hh' hU hJ ho inc hw hu hj
  have hs : ContDiff ℝ (⊤ : ℕ∞) (location z) := location_smooth.comp (contDiff_const.prodMk contDiff_id)
  apply est ((fun x => r • location z x) ⁻¹' Ω) 0 _ _ hh hU (mul_nonneg (sq_nonneg _) hJ)
    (ho.preimage ((continuous_const_smul (T:=C2) r).comp hs.continuous)) (fun x hx => inc x hx) (localForm_smoothOn hw r z)
    (hc h hh hh') hu
  intro k x hx y hy
  have diff (q : E) (hq : q∈closedBall 0 h) : DifferentiableAt ℝ w (r • location z q) :=
    ((hw _ (inc q hq)).contDiffAt (ho.mem_nhds (inc q hq))).differentiableAt (by simp)
  rw [chart_rows (diff x hx),chart_rows (diff y hy),←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj k x hx y hy) (sq_nonneg _)

theorem relative_interior {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ τ h₀ C : ℝ, 0<τ ∧ 0<h₀ ∧ 0<C ∧
      (∀ z∈centers, ∀ x∈closedBall (0:E) h₀, 1/4<flatNorm (location z x) ∧ flatNorm (location z x)<4) ∧
      ∀ {a S r : ℝ}, 0<r → 0<S → (a/r)^4≤τ → ∀ z∈centers, InteriorAt α h₀ C a S r z := by
  obtain ⟨ε,C,hε,hC,est⟩ := variable_interior hα hα'
  obtain ⟨t₀,h₀,M,ht,hh,hM,cubes,H⟩ := shell_coefficients
  have hpos : 0<1+M := by linarith
  refine ⟨min t₀ (ε/(1+M)),h₀,C,lt_min ht (div_pos hε hpos),hh,hC,cubes,?_⟩
  intro a S r hr hS small z hz
  apply apply_rows est
  intro h hp hfit
  have H' := H hr hS (small.trans (min_le_left _ _)) hα hα'.le hp hfit z hz
  have le := (le_div_iff₀ hpos).mp (small.trans (min_le_right _ _))
  have bound : (a/r)^4*M≤ε := by nlinarith [show 0≤(a/r)^4 by positivity]
  exact coefficientBounds_restrict hp.le le_rfl hα.le bound (Subset.rfl) H'

end Ricci5.Kummer.Annular
