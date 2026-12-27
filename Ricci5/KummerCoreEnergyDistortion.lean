import Ricci5.KummerCoreChartBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Distortion of the physical core charts, with constants independent of
their affine centre. Norms before composing with the fixed real coordinate
identification are the product norms on the two complex coordinates. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration HodgeAffine

private theorem diagonal_norm (b : ℝ) (hb : 0≤b) (v : C2) :
    ‖((v.1,(b:ℂ)*v.2) : C2)‖=max ‖v.1‖ (b*‖v.2‖) := by
  rw [Prod.norm_def,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]

private theorem dil_bounds {a : ℝ} (ha : 0≤a) (hu : a≤1) (v : C2) :
    ‖(dilationFrame a).tangent v‖≤‖v‖ ∧ a^2*‖v‖≤‖(dilationFrame a).tangent v‖ := by
  have eqn : (dilationFrame a).tangent v=(v.1,((a^2:ℝ):ℂ)*v.2) := by simp [dilationFrame,Frame.tangent_apply]
  have lo := sq_nonneg a
  have hi := pow_le_one₀ ha hu (n:=2)
  rw [eqn,diagonal_norm _ lo,Prod.norm_def]
  exact ⟨max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hi),by
    rw [mul_max_of_nonneg _ _ lo]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hi) le_rfl⟩

private theorem wide_bounds (v : C2) : ‖v‖≤‖wide.tangent v‖ ∧ ‖wide.tangent v‖≤2*‖v‖ := by
  have eqn : wide.tangent v=(v.1,((2:ℝ):ℂ)*v.2) := by simp [wide,Frame.tangent_apply]
  rw [eqn,diagonal_norm _ (by norm_num : (0:ℝ)≤2),Prod.norm_def,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  exact ⟨max_le_max le_rfl (by linarith [norm_nonneg v.2]),max_le_max (by linarith [norm_nonneg v.1]) le_rfl⟩

private theorem core_adapted {P : BackgroundScale} (ha : P.a≤1) {p : C2}
    (hp : P.a*‖p‖≤1) (v : C2) :
    P.a^4*‖(CenteredCap.adapted p).tangent v‖≤64*‖v‖ ∧
    P.a^4*‖v‖≤64*‖(CenteredCap.adapted p).tangent v‖ := by
  have aa := P.ha.le
  have bound : P.a*(1+‖p‖)≤2 := by nlinarith only [hp,ha]
  have pow4 := pow_le_pow_left₀ (mul_nonneg aa (by positivity : 0≤1+‖p‖)) bound 4
  rw [mul_pow] at pow4
  have move {u w : C2} (rel : ‖u‖≤4*(1+‖p‖)^4*‖w‖) : P.a^4*‖u‖≤64*‖w‖ := by
    have top := mul_le_mul_of_nonneg_left rel (pow_nonneg aa 4)
    have weight := mul_le_mul_of_nonneg_right pow4 (norm_nonneg w)
    nlinarith only [top,weight]
  have back := (adapted_frame_distortion p ((CenteredCap.adapted p).tangent v)).2
  rw [CenteredCap.back_tangent] at back
  exact ⟨move (adapted_frame_distortion p v).1,move back⟩

theorem core_coordinate_distortion {P : BackgroundScale} (ha : P.a≤1) (b : Tip) (s : Bool)
    {p : C2} (hp : P.a*‖p‖≤1) (z v : C2) :
    let T := patchCoordinates P (.core b s p)
    P.a^4*(1+‖T z‖)≤2+128*‖z‖ ∧
    P.a^4*‖fderiv ℂ T z v‖≤128*‖v‖ ∧ P.a^6*‖v‖≤64*‖fderiv ℂ T z v‖ := by
  let a := P.a
  let A := (CenteredCap.adapted p).tangent
  let D := (dilationFrame a).tangent
  let W := wide.tangent
  have small := pow_le_one₀ P.ha.le ha (n:=4)
  have cubed := pow_le_one₀ P.ha.le ha (n:=3)
  have positive : 0≤a^4 := pow_nonneg P.ha.le _
  have center : a^4*‖p‖≤1 := by
    have cmp := mul_le_mul_of_nonneg_right cubed P.ha.le
    have step : a^4≤a := by dsimp [a]; nlinarith only [cmp]
    exact (mul_le_mul_of_nonneg_right step (norm_nonneg p)).trans hp
  have derivU (w : C2) : a^4*‖A (W w)‖≤128*‖w‖ := by
    linarith only [(core_adapted ha hp (W w)).1,(wide_bounds w).2]
  dsimp only
  rw [(core_map_deriv P b s p z).fderiv]
  change a^4*(1+‖D (p+A (W z))‖)≤2+128*‖z‖ ∧
    a^4*‖D (A (W v))‖≤128*‖v‖ ∧ a^6*‖v‖≤64*‖D (A (W v))‖
  have upper (w : C2) : ‖D w‖≤‖w‖ := (dil_bounds P.ha.le ha w).1
  refine ⟨?_,(mul_le_mul_of_nonneg_left (upper _) positive).trans (derivU v),?_⟩
  · have top := mul_le_mul_of_nonneg_left ((upper (p+A (W z))).trans (norm_add_le _ _)) positive
    change a^4≤1 at small
    nlinarith only [top,center,derivU z,small]
  · have s₁ := mul_le_mul_of_nonneg_left (wide_bounds v).1 positive
    have s₂ := s₁.trans (core_adapted ha hp (W v)).2
    have s₃ := mul_le_mul_of_nonneg_left s₂ (sq_nonneg a)
    have s₄ := (dil_bounds P.ha.le ha (A (W v))).2
    change a^2*‖A (W v)‖≤‖D (A (W v))‖ at s₄
    nlinarith only [s₃,s₄]

theorem core_energy_distortion {P : BackgroundScale} (ha : P.a≤1) (hs : P.a^2≤P.S)
    (small : seedError P≤1/2) (b : Tip) (s : Bool) {p : C2} (hp : P.a*‖p‖≤1)
    (z v : C2) (q : affineDomain) (hit : q.val=patchCoordinates P (.core b s p) z) :
    let D := fderiv ℂ (patchCoordinates P (.core b s p)) z v
    let E := backgroundEnergy P.a P.S q D
    P.a^26*E≤11*(2+128*‖z‖)^4*128^2*‖v‖^2 ∧
    P.a^46*‖v‖^2≤40*(2+128*‖z‖)^8*64^2*E := by
  let a := P.a
  let d := fderiv ℂ (patchCoordinates P (.core b s p)) z v
  let e := backgroundEnergy a P.S q d
  let H := 1+‖q.val‖
  let B := 2+128*‖z‖
  have aa := P.ha.le
  have he : 0≤e := by
    obtain ⟨_,low⟩ := affine_metric_bounds ha hs small b s q d
    by_contra! neg
    have ne : 40*H^8*e<0 := mul_neg_of_pos_of_neg (by dsimp [H]; positivity) neg
    exact ne.not_ge ((mul_nonneg (sq_nonneg a) (sq_nonneg ‖d‖)).trans low)
  obtain ⟨C,U,L⟩ := core_coordinate_distortion ha b s hp z v
  rw [←hit] at C
  change a^4*H≤B at C
  change a^4*‖d‖≤128*‖v‖ at U
  change a^6*‖v‖≤64*‖d‖ at L
  have hpos : 0≤H := by dsimp [H]; positivity
  have apos : 0≤a := aa
  have c4 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg apos _) hpos) C 4
  have c8 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg apos _) hpos) C 8
  have u2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg apos _) (norm_nonneg d)) U 2
  have l2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg apos _) (norm_nonneg v)) L 2
  obtain ⟨up,lo⟩ := affine_metric_bounds ha hs small b s q d
  change a^2*e≤11*H^4*‖d‖^2 at up
  change a^2*‖d‖^2≤40*H^8*e at lo
  change a^26*e≤11*B^4*128^2*‖v‖^2 ∧ a^46*‖v‖^2≤40*B^8*64^2*e
  constructor
  · calc
      _ = a^24*(a^2*e) := by ring
      _ ≤ a^24*(11*H^4*‖d‖^2) := mul_le_mul_of_nonneg_left up (pow_nonneg apos _)
      _ = 11*((a^4*H)^4*(a^4*‖d‖)^2) := by ring
      _ ≤ 11*(B^4*(128*‖v‖)^2) := mul_le_mul_of_nonneg_left (mul_le_mul c4 u2 (sq_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  · calc
      _ = a^32*(a^2*(a^6*‖v‖)^2) := by ring
      _ ≤ a^32*(a^2*(64*‖d‖)^2) := by gcongr
      _ = 64^2*a^32*(a^2*‖d‖^2) := by ring
      _ ≤ 64^2*a^32*(40*H^8*e) := mul_le_mul_of_nonneg_left lo (by positivity)
      _ = (40*64^2)*(a^4*H)^8*e := by ring
      _ ≤ (40*64^2)*B^8*e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c8 (by norm_num)) he
      _ = _ := by ring

end Ricci5.Kummer.Variational
