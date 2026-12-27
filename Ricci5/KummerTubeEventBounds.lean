import Ricci5.KummerTubeSeedJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Quantitative material-coordinate coefficients at the two collapse events
for the prescribed radius. All constants are independent of the Fourier
amplitude and of the position and time in either event neighborhood. -/
noncomputable section
open Set
namespace Ricci5.CircleHeat

private theorem pair_at_cos_zero (n j : ℕ) (a : ℝ) (ha : Real.cos a=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ r s x : ℝ, 0<r → r≤1 → |s|≤r^2 → |x|≤r →
      jetPairSize n j s (a+x)≤C*r^(n-j) := by
  obtain ⟨B,hB,e⟩ := event_jet_bound n j a ha
  obtain ⟨D,hD,f⟩ := event_jet_bound (n+1) j a ha
  refine ⟨B+D,add_nonneg hB hD,?_⟩
  intro r s x hr hr1 hs hx
  have h := (f r s x hr hr1 hs hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hr1 (by omega : n-j≤n+1-j)) hD)
  rw [jetPairSize,add_mul]
  exact add_le_add (e r s x hr hr1 hs hx) h

private theorem pair_at_events (n j : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ a∈
    ({Real.pi/2,-(Real.pi/2)} : Set ℝ), ∀ r s x : ℝ, 0<r → r≤1 → |s|≤r^2 → |x|≤r →
      jetPairSize n j s (a+x)≤C*r^(n-j) := by
  obtain ⟨B,hB,e⟩ := pair_at_cos_zero n j (Real.pi/2) Real.cos_pi_div_two
  obtain ⟨D,hD,f⟩ := pair_at_cos_zero n j (-(Real.pi/2)) (by simp)
  refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
  intro a ha r s x hr hr1 hs hx
  rcases ha with ha | ha
  · subst a
    exact (e r s x hr hr1 hs hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _))
  · have eqn : a= -(Real.pi/2) := ha
    subst a
    exact (f r s x hr hr1 hs hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _))

/-- The extra inverse power comes from the gap between the two consecutive
heat-polynomial degrees at a crossing. -/
theorem event_jet_ratio (n j : ℕ) (hj : j≤n) :
    ∃ C R : ℝ, 0≤C ∧ 0<R ∧ R≤1 ∧ ∀ s x r : ℝ, s≤0 → 0<r → r≤R → r^2=x^2-s →
      ∀ a∈({Real.pi/2,-(Real.pi/2)} : Set ℝ), 0<seedNorm n s (a+x) ∧
        jetPairSize n j s (a+x)/seedNorm n s (a+x)≤C/r^(j+1) := by
  obtain ⟨c,_,R,hc,hR,hR1,sep⟩ := periodic_seed_bounds n
  obtain ⟨B,hB,top⟩ := pair_at_events n j
  refine ⟨B/(c/2),R,div_nonneg hB (half_pos hc).le,hR,hR1,?_⟩
  intro s x r hs hr hrR he a ha
  have hx : |x|≤r := by
    simpa only [abs_of_pos hr] using sq_le_sq.mp (show x^2≤r^2 by linarith)
  have ht : |s|≤r^2 := by rw [abs_of_nonpos hs]; nlinarith [sq_nonneg x]
  have upper := top a ha r s x hr (hrR.trans hR1) ht hx
  have lower : c/2*r^(n+1)≤seedNorm n s (a+x) := by
    linarith [(sep s x r hs hr hrR he a ha).1,(seedNorm_comparison n s (a+x)).1]
  have hp := (mul_pos (half_pos hc) (pow_pos hr (n+1))).trans_le lower
  refine ⟨hp,(div_le_div_iff₀ hp (pow_pos hr (j+1))).mpr ?_⟩
  calc
    _ ≤ (B*r^(n-j))*r^(j+1) := mul_le_mul_of_nonneg_right upper (pow_nonneg hr.le _)
    _ = B*r^(n+1) := by rw [mul_assoc,←pow_add,show n-j+(j+1)=n+1 by omega]
    _ = B/(c/2)*(c/2*r^(n+1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (div_nonneg hB (half_pos hc).le)

/-- Slow axial and time variation of the actual radius, including times arbitrarily
close to the two events. The time estimate gains one power over the required r⁻⁴. -/
theorem tube_event_rates (m : ℕ) (hm : 0<m) :
    ∃ C R : ℝ, 0≤C ∧ 0<R ∧ R≤1 ∧ ∀ s x r : ℝ, s≤0 → 0<r → r≤R → r^2=x^2-s →
      ∀ a∈({Real.pi/2,-(Real.pi/2)} : Set ℝ), ∀ lam>0,
        |deriv (tubeRadius m lam s) (a+x)|≤ C*tubeRadius m lam s (a+x)/r^2 ∧
        |deriv (fun t => tubeRadius m lam t (a+x)) s|≤ C*tubeRadius m lam s (a+x)/r^3 := by
  obtain ⟨A,R,hA,hR,hR1,ax⟩ := event_jet_ratio (2*m) 1 (by omega)
  obtain ⟨B,S,hB,hS,_,tm⟩ := event_jet_ratio (2*m) 2 (by omega)
  let C := max A B
  have hC : 0≤C := hA.trans (le_max_left _ _)
  refine ⟨(tubePower/2)*C,min R S,mul_nonneg (by norm_num [tubePower]) hC,
    lt_min hR hS,(min_le_left _ _).trans hR1,?_⟩
  intro s x r hs hr hrs he a ha lam hlam
  obtain ⟨hp,ar⟩ := ax s x r hs hr (hrs.trans (min_le_left _ _)) he a ha
  obtain ⟨_,tr⟩ := tm s x r hs hr (hrs.trans (min_le_right _ _)) he a ha
  have E := tube_derivative_bound m hlam hp
  let Z := tubeRadius m lam s (a+x)
  have hZ : 0≤Z := Real.rpow_nonneg (mul_nonneg hlam.le (Real.sqrt_nonneg _)) _
  have fac : 0≤Z*(tubePower/2) := mul_nonneg hZ (by norm_num [tubePower])
  have row (k : ℕ) (D : ℝ) (hD : D≤C) (b t : ℝ) (e : t≤Z*(tubePower/2)*b)
      (h : b≤D/r^k) : t≤tubePower/2*C*Z/r^k := by
    calc
      _ ≤ Z*(tubePower/2)*(C/r^k) := e.trans (mul_le_mul_of_nonneg_left
        (h.trans (div_le_div_of_nonneg_right hD (pow_nonneg hr.le _))) fac)
      _ = _ := by ring
  exact ⟨row 2 A (le_max_left _ _) _ _ E.1 ar,row 3 B (le_max_right _ _) _ _ E.2 tr⟩

/-- The speed of the lateral boundary tends to zero on the physical
radius-scale boxes. The explicit factor λ^(21/50) is uniform over both
event neighborhoods. -/
theorem tube_boundary_freezes (m : ℕ) (hm : 8≤m) :
    ∃ C R : ℝ, 0≤C ∧ 0<R ∧ R≤1 ∧ ∀ s x r : ℝ, s≤0 → 0<r → r≤R → r^2=x^2-s →
      ∀ a∈({Real.pi/2,-(Real.pi/2)} : Set ℝ), ∀ lam>0,
        tubeRadius m lam s (a+x) ≤ C*lam^tubePower*r^3 ∧
        |deriv (tubeRadius m lam s) (a+x)|≤ C*lam^tubePower*r ∧
        |deriv (fun t => tubeRadius m lam t (a+x)) s|≤ C*lam^tubePower := by
  obtain ⟨A,R,hA,hR,hR1,rate⟩ := tube_event_rates m (by omega)
  obtain ⟨_,B,S,_,hB,hS,rad⟩ := seed_radius_bounds m
  let D := B^tubePower
  have hD : 0≤D := Real.rpow_nonneg hB.le _
  let C := max D (A*D)
  have hc : 0≤C := hD.trans (le_max_left _ _)
  refine ⟨C,min R S,hc,lt_min hR hS,(min_le_left _ _).trans hR1,?_⟩
  intro s x r hs hr hrs he a ha lam hlam
  have hr1 := (hrs.trans (min_le_left _ _)).trans hR1
  obtain ⟨dz,dt⟩ := rate s x r hs hr (hrs.trans (min_le_left _ _)) he a ha lam hlam
  have raw := (rad lam s x r hlam hs hr (hrs.trans (min_le_right _ _)) he a ha).2
  have hpow : (r^m)^tubePower≤r^3 := by
    rw [←Real.rpow_natCast_mul hr.le,←Real.rpow_natCast r 3]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    have hm' : (8:ℝ)≤m := by exact_mod_cast hm
    dsimp [tubePower]; linarith
  have pos : 0≤seedRadius m lam s (a+x) := mul_nonneg hlam.le (Real.sqrt_nonneg _)
  have L : 0≤lam^tubePower := Real.rpow_nonneg hlam.le _
  have bound : tubeRadius m lam s (a+x) ≤ D*lam^tubePower*r^3 := by
    apply (Real.rpow_le_rpow pos raw (by norm_num [tubePower])).trans
    rw [Real.mul_rpow (mul_nonneg hlam.le hB.le) (pow_nonneg hr.le m),Real.mul_rpow hlam.le hB.le]
    simpa only [D,mul_comm (lam^tubePower) (B^tubePower)] using
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hD L))
  have cD : D≤C := le_max_left _ _
  have cAD : A*D≤C := le_max_right _ _
  refine ⟨bound.trans (by gcongr),?_,?_⟩
  · apply dz.trans
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    calc
      _ ≤ A*(D*lam^tubePower*r^3) := mul_le_mul_of_nonneg_left bound hA
      _ = (A*D)*lam^tubePower*r*r^2 := by ring
      _ ≤ _ := by gcongr
  · apply dt.trans
    apply (div_le_iff₀ (pow_pos hr 3)).mpr
    calc
      _ ≤ A*(D*lam^tubePower*r^3) := mul_le_mul_of_nonneg_left bound hA
      _ = (A*D)*lam^tubePower*r^3 := by ring
      _ ≤ _ := by gcongr

end Ricci5.CircleHeat
