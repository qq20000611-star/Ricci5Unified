import Ricci5.KummerPhysicalPotentialJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Convert the uniform intrinsic bound for the cotangent section into an
ordinary first derivative estimate in every physical chart of a fixed K3. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight HodgeAffine ChartCompactness Wirtinger Concentration Annular RadialHodge

theorem physical_partial_from_mass {P : BackgroundScale} (a1 : P.a≤1) (asq : P.a^2≤P.S)
    (small : seedError P≤1/2) (δ : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ {h : ℝ}, h≤1 → ∀ {c : LocalPatch} (ok : Admissible P h c)
      [Nonempty (patchIndex c).domain] {f : Resolved → ℝ},
      ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → ∀ {B : ℝ}, 0≤B →
      (∀ y, Real.sqrt (mass P δ (scalarGradient P (fun z => (f z:ℂ))) y)≤B) →
      ∀ x∈closedBall (0:E) h, ∀ j : I, |LocalMetric.partialDeriv (f ∘ realizedChart ok) j x|≤K*B := by
  let w := fun y => (fourth P.a y)^(δ/2)
  have cw : Continuous w := (fourth_continuous P.a).rpow_const (fun y => Or.inl (fourth_pos P.ha y).ne')
  obtain ⟨T,hT⟩ := isCompact_univ.exists_bound_of_continuousOn cw.continuousOn
  let W := max 1 T
  have wp : 0<W := zero_lt_one.trans_le (le_max_left _ _)
  have weights (x) : w x≤W := (le_abs_self _).trans ((hT x (mem_univ x)).trans (le_max_right _ _))
  obtain ⟨C,c1,eng⟩ := all_chart_energy_bounds
  have cp := zero_lt_one.trans_le c1
  let J := C/P.a^46
  have jp : 0<J := div_pos cp (pow_pos P.ha _)
  refine ⟨2*Real.sqrt (W*J),by positivity,?_⟩
  intro h h1 c ok _ f hf B b0 sup x hx j
  let u := scalarGradient P (fun z => (f z:ℂ))
  obtain ⟨p,val,hp,active⟩ := physicalParameter ok hx
  let i := patchIndex c
  let y := i.param p
  let F := i.atParam p
  let v := fderiv ℂ (patchCoordinates P c) (ordinaryMap x) (oriented j)
  let l := (u y (F.components.symm v)).re
  have reg : ∀ b s r p, c=.shell b s r p → lead s (r • (p+ordinaryMap x))≠0 := by
    rintro b s r p rfl; exact shell_lead ok hx
  have pair := (pulled_potential_gradient (δ:=δ) ok hx hf j).symm.trans (physical_values_pull u c reg j)
  change (patchGain P δ c/2)*LocalMetric.partialDeriv (f ∘ realizedChart ok) j x=
    patchGain P δ c*(covPair (representative u i (physicalMap P c x)) v).re at pair
  rw [←val,representative_at,chart_eval] at pair
  have dp : LocalMetric.partialDeriv (f ∘ realizedChart ok) j x=2*l := by
    apply mul_left_cancel₀ (patchGain_pos ok δ).ne'
    change _=patchGain P δ c*(2*(u y (F.components.symm v)).re)
    linarith only [pair]
  have mass_bd : Bounded P δ (B^2) u := fun z => (Real.sqrt_le_iff.mp (sup z)).2
  have du := (bounded_iff P δ (B^2) u).mp mass_bd y
  have uv := (real_dual_test P y (u y) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (fourth_pos P.ha y).le _))).mp du (F.components.symm v)
  have ef := coordinateEnergy_intrinsic (P:=P) F rfl val.symm active (oriented j)
  change l^2≤(B^2*w y)*P.energy y (F.components.symm v) at uv
  rw [ef] at uv
  have onorm : ‖oriented j‖=1 := by fin_cases j <;> simp [oriented,Prod.norm_def]
  have ee := (eng a1 asq small h1 ok x hx (oriented j)).1
  rw [onorm,one_pow,mul_one] at ee
  have ej : coordinateEnergy P c x (oriented j)≤J :=
    (le_div_iff₀ (pow_pos P.ha 46)).mpr (by rwa [mul_comm])
  have ww := mul_le_mul_of_nonneg_left (weights y) (sq_nonneg B)
  have w0 : 0≤B^2*w y := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (fourth_pos P.ha y).le _)
  have s : l^2≤(Real.sqrt (W*J)*B)^2 :=
    (uv.trans ((mul_le_mul_of_nonneg_left ej w0).trans (mul_le_mul_of_nonneg_right ww jp.le))).trans_eq
      (by rw [mul_pow,Real.sq_sqrt (mul_nonneg wp.le jp.le)]; ring)
  have ab := (sq_le_sq₀ (abs_nonneg l) (mul_nonneg (Real.sqrt_nonneg _) b0)).mp (sq_abs l ▸ s)
  rw [dp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ab (by norm_num)

end Ricci5.Kummer.Variational
