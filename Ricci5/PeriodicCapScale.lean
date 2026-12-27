import Ricci5.PeriodicSeedBounds
import Ricci5.CapScales

/-! The central reference cap radius is computed from the Euclidean norm
of the actual two-component periodic heat solution, with amplitude λ². -/

noncomputable section
open Set Filter Topology
namespace Ricci5.CircleHeat

def seedNorm (n : ℕ) (s z : ℝ) : ℝ :=
  Real.sqrt ((jet 0 n 0 0 s z)^2 + (jet 0 (n+1) 0 0 s z)^2)

def seedRadius (m : ℕ) (lam s z : ℝ) : ℝ := lam * Real.sqrt (seedNorm (2*m) s z)

theorem seedNorm_comparison (n : ℕ) (s z : ℝ) :
    seedSize n s z/2 ≤ seedNorm n s z ∧ seedNorm n s z ≤ seedSize n s z := by
  let u := jet 0 n 0 0 s z
  let v := jet 0 (n+1) 0 0 s z
  change (|u|+|v|)/2 ≤ Real.sqrt (u^2+v^2) ∧ Real.sqrt (u^2+v^2) ≤ |u|+|v|
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ u^2+v^2)
  constructor
  · have hu : |u| ≤ Real.sqrt (u^2+v^2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v])
    have hv : |v| ≤ Real.sqrt (u^2+v^2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u])
    linarith
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]⟩

/-- Both transverse radius powers follow from the generated phase. The
lower power is written r^m sqrt(r), so that only integer powers are needed. -/
theorem seed_radius_bounds (m : ℕ) :
    ∃ b B R : ℝ, 0 < b ∧ 0 < B ∧ 0 < R ∧ ∀ lam s x r : ℝ,
      0 < lam → s ≤ 0 → 0 < r → r ≤ R → r^2 = x^2-s →
        ∀ a ∈ ({Real.pi/2, -(Real.pi/2)} : Set ℝ),
          lam*b*r^m*Real.sqrt r ≤ seedRadius m lam s (a+x) ∧
          seedRadius m lam s (a+x) ≤ lam*B*r^m := by
  obtain ⟨c,C,R,hc,hR,_,h⟩ := periodic_seed_bounds (2*m)
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Real.sqrt (c/2),Real.sqrt B,R,Real.sqrt_pos.mpr (half_pos hc),Real.sqrt_pos.mpr hB,hR,?_⟩
  intro lam s x r hlam hs hr hrR he a ha
  obtain ⟨lo,hi⟩ := h s x r hs hr hrR he a ha
  obtain ⟨hn,hN⟩ := seedNorm_comparison (2*m) s (a+x)
  have hroot : (Real.sqrt (c/2)*r^m*Real.sqrt r)^2 = c/2*r^(2*m+1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hc).le, Real.sq_sqrt hr.le, ← pow_mul,
      Nat.mul_comm m 2, pow_succ]
    ring
  have hroot' : (Real.sqrt B * r^m)^2 = B*r^(2*m) := by
    rw [mul_pow, Real.sq_sqrt hB.le, ← pow_mul, Nat.mul_comm m 2]
  have hlo : Real.sqrt (c/2)*r^m*Real.sqrt r ≤ Real.sqrt (seedNorm (2*m) s (a+x)) := by
    apply Real.le_sqrt_of_sq_le
    rw [hroot]
    linarith only [lo,hn]
  have hhi : Real.sqrt (seedNorm (2*m) s (a+x)) ≤ Real.sqrt B*r^m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [hroot']
    exact (hN.trans hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _))
  unfold seedRadius
  constructor
  · simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hlo hlam.le)
  · simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hhi hlam.le)

/-- A positive cap radius at every point of the circle before the event. -/
theorem seed_radius_preterminal (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Ioo (-h) 0, ∀ z, 0 < seedRadius m lam s z := by
  obtain ⟨h,hh,hp⟩ := periodic_seed_nonzero (2*m)
  refine ⟨h,hh,?_⟩
  intro s hs z
  exact mul_pos hlam (Real.sqrt_pos.mpr
    ((half_pos (hp s hs z)).trans_le (seedNorm_comparison (2*m) s z).1))

/-- The earlier cap estimates can use this concrete reference scale on the
central fibre, with signed time t-T, parabolic weight sqrt(T-t), and L=T-t. -/
theorem seed_axial_scales {m : ℕ} (hm : 3 ≤ m) (T : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Nonempty (AxialScales (𝓝[<] T) (fun t => seedRadius m lam (t-T) (Real.pi/2))) := by
  obtain ⟨b,B,R,hb,hB,hR,bounds⟩ := seed_radius_bounds m
  let r := fun t : ℝ => Real.sqrt (T-t)
  have lim : Tendsto r (𝓝[<] T) (𝓝 0) := by
    have hcont : Continuous r := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    have h : Tendsto r (𝓝[<] T) (𝓝 (r T)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [r, sub_self, Real.sqrt_zero] using h
  have eventual : ∀ᶠ t in 𝓝[<] T, 0 < r t ∧ r t ≤ R ∧ (r t)^2 = T-t := by
    filter_upwards [self_mem_nhdsWithin, lim.eventually_lt_const hR] with t ht hr
    have hlt : t < T := ht
    exact ⟨Real.sqrt_pos.mpr (sub_pos.mpr hlt), hr.le, Real.sq_sqrt (sub_nonneg.mpr hlt.le)⟩
  have hz : ∀ᶠ t in 𝓝[<] T, 0 < seedRadius m lam (t-T) (Real.pi/2) ∧
      seedRadius m lam (t-T) (Real.pi/2) ≤ lam*B*(r t)^m := by
    filter_upwards [eventual, self_mem_nhdsWithin] with t ht htt
    have hlt : t < T := htt
    have h := bounds lam (t-T) 0 (r t) hlam (by linarith) ht.1 ht.2.1
      (by linarith [ht.2.2]) (Real.pi/2) (by simp)
    rw [add_zero] at h
    exact ⟨(mul_pos (mul_pos (mul_pos hlam hb) (pow_pos ht.1 _)) (Real.sqrt_pos.mpr ht.1)).trans_le h.1,h.2⟩
  exact ⟨{ weight := r, slow := fun t => T-t, order := m, radiusConstant := lam*B,
           slowConstant := 1, order_ge := hm, radiusConstant_pos := mul_pos hlam hB,
           slowConstant_pos := zero_lt_one, scale_pos := hz.mono fun _ h => h.1,
           weight_pos := eventual.mono fun _ h => h.1, weight_zero := lim,
           radius_bound := hz.mono fun _ h => h.2,
           slow_bound := eventual.mono fun t ht => by rw [one_mul, ht.2.2] }⟩

end Ricci5.CircleHeat
