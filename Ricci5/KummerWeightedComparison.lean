import Ricci5.KummerWeightScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform equivalence of the squared real coordinate lengths and the
physical weighted dual norm on normalized compact chart families. -/
noncomputable section
open Set Metric Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Annular Schauder

theorem quadratic_comparison_on_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (F G : X → C2 → ℝ)
    (contF : ContinuousOn (fun z : X × C2 => F z.1 z.2) (K ×ˢ sphere 0 1))
    (contG : ContinuousOn (fun z : X × C2 => G z.1 z.2) (K ×ˢ sphere 0 1))
    (pf : ∀ p∈K, ∀ w : C2, w≠0 → 0<F p w) (pg : ∀ p∈K, ∀ w : C2, w≠0 → 0<G p w)
    (homF : ∀ p c w, F p (c • w)=c^2*F p w) (homG : ∀ p c w, G p (c • w)=c^2*G p w) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ p∈K, ∀ w, l*G p w≤F p w ∧ F p w≤u*G p w := by
  rcases K.eq_empty_or_nonempty with he|hn
  · subst K; exact ⟨1,1,one_pos,one_pos,fun _ h => h.elim⟩
  let B:=K ×ˢ sphere (0:C2) 1
  let f (z : X × C2):=F z.1 z.2/G z.1 z.2
  have hb : IsCompact B := hK.prod (isCompact_sphere _ _)
  have ne : B.Nonempty := hn.prod ⟨(1,0),by simp [Prod.norm_def]⟩
  have nz {w : C2} (h : w∈sphere (0:C2) 1) : w≠0 := by rintro rfl; simp at h
  have pos (z : X × C2) (h : z∈B) : 0<f z := div_pos (pf _ h.1 _ (nz h.2)) (pg _ h.1 _ (nz h.2))
  have reg : ContinuousOn f B := contF.div contG (fun _ h => (pg _ h.1 _ (nz h.2)).ne')
  obtain ⟨lo,hlo,hmin⟩ := hb.exists_isMinOn ne reg
  obtain ⟨hi,hhi,hmax⟩ := hb.exists_isMaxOn ne reg
  refine ⟨f lo,f hi,pos _ hlo,pos _ hhi,?_⟩
  intro p hp w
  by_cases hw : w=0
  · subst w
    have hz (H : X → C2 → ℝ) (h : ∀ c : ℝ,H p (c • (0:C2))=c^2*H p 0) : H p 0=0 := by simpa using h 0
    simp [hz F (fun c => homF _ c _),hz G (fun c => homG _ c _)]
  · have hpw := norm_pos_iff.mpr hw
    let v:=‖w‖⁻¹ • w
    have hv : v∈sphere (0:C2) 1 := by simp [v,norm_smul,hpw.ne']
    have hgv := pg p hp v (nz hv)
    have h₁ := (le_div_iff₀ hgv).mp (show f lo≤F p v/G p v from (isMinOn_iff.mp hmin) (p,v) ⟨hp,hv⟩)
    have h₂ := (div_le_iff₀ hgv).mp (show F p v/G p v≤f hi from (isMaxOn_iff.mp hmax) (p,v) ⟨hp,hv⟩)
    have eqn : ‖w‖ • v=w := by simp [v,smul_smul,hpw.ne']
    rw [←eqn,homG,homF]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖w‖),mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖w‖)]

def realSquare (w : C2) := Complex.normSq w.1+4*Complex.normSq w.2

private theorem realSquare_zero {w : C2} : realSquare w=0 → w=0 := by
  intro h
  have H := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg w.1) (mul_nonneg (by norm_num) (Complex.normSq_nonneg w.2))).mp h
  exact Prod.ext (Complex.normSq_eq_zero.mp H.1) (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp H.2).resolve_left (by norm_num)))

private theorem realSquare_pos {w : C2} (hw : w≠0) : 0<realSquare w :=
  lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤4) (Complex.normSq_nonneg w.2))) (Ne.symm fun h => hw (realSquare_zero h))

theorem realSquare_smul (c : ℝ) (w : C2) : realSquare (c • w)=c^2*realSquare w := by
  simp [realSquare,Complex.real_smul,Complex.normSq_ofReal]; ring

private theorem capDual_positive {p w : C2} (hw : w≠0) : 0<capDual (EHMaximum.Q 1 p) 1 p w := by
  by_contra! h
  have H := (cap_optimal (EHMaximum.Q_pos one_pos p) one_pos le_rfl p w).mpr h
  have e (v : C2) : covPair w v=0 := Complex.normSq_eq_zero.mp
    (le_antisymm (by simpa using H v) (Complex.normSq_nonneg _))
  exact hw (Prod.ext (by simpa [covPair] using e (1,0)) (by simpa [covPair] using e (0,1)))

private theorem cap_cont : Continuous (fun z : C2 × C2 => capDual (EHMaximum.Q 1 z.1) 1 z.1 z.2) := by
  have hq : Continuous (EHMaximum.Q 1) := by unfold EHMaximum.Q; exact Real.continuous_sqrt.comp (continuous_const.add EHMaximum.fibreSquare_smooth.continuous)
  have hw : ∀ p : C2, (CapMetric.weight p.1:ℂ)≠0 := fun p => Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos _).ne'
  have c : Continuous coefficient := by unfold coefficient; exact (continuous_const.mul continuous_snd).mul (Complex.continuous_conj.comp continuous_fst)
  have qnz (p : C2) := (EHMaximum.Q_pos one_pos p).ne'
  have weight : Continuous CapMetric.weight := CapMetric.weight_smooth.continuous
  simp only [unit_dual,HodgeOverlap.affineDualSquare,EHMaximum.dualSquare,HodgeOverlap.toCoframe]
  fun_prop (disch := intro z; first | exact hw _ | exact qnz _)

theorem core_comparison (L δ : ℝ) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ p∈closedBall (0:C2) (max 1 L), ∀ x∈closedBall (0:E) 1, ∀ w : C2,
      let q:=CenteredCap.location p x
      let D:=capDual (EHMaximum.Q 1 q) 1 q w/(1+fibreSquare q)^(δ/2)
      l*D≤realSquare ((CenteredCap.adapted p).dual w) ∧ realSquare ((CenteredCap.adapted p).dual w)≤u*D := by
  let F (p : C2 × E) (w : C2) := realSquare ((CenteredCap.adapted p.1).dual w)
  let G (p : C2 × E) (w : C2) :=
    let q:=CenteredCap.location p.1 p.2
    capDual (EHMaximum.Q 1 q) 1 q w/(1+fibreSquare q)^(δ/2)
  have gain : Continuous CenteredCap.gain := CenteredCap.gain_smooth.continuous
  have tilt : Continuous CenteredCap.tilt := CenteredCap.tilt_smooth.continuous
  have g0 (p : C2) : (CenteredCap.gain p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (CenteredCap.gain_pos _).ne'
  have cF : Continuous (fun z : (C2 × E) × C2 => F z.1 z.2) := by
    simp only [F,realSquare,Frame.dual_apply,CenteredCap.adapted]
    fun_prop (disch := intro z; exact g0 _)
  have qq : Continuous (fun z : (C2 × E) × C2 => CenteredCap.location z.1.1 z.1.2) :=
    CenteredCap.location_smooth.continuous.comp continuous_fst
  have pos (p : C2) : 0<1+fibreSquare p := add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg _)
  have cG : Continuous (fun z : (C2 × E) × C2 => G z.1 z.2) :=
    (cap_cont.comp (qq.prodMk continuous_snd)).div
      ((continuous_const.add (EHMaximum.fibreSquare_smooth.continuous.comp qq)).rpow_const (fun z => Or.inl (pos _).ne'))
      (fun z => (Real.rpow_pos_of_pos (pos _) _).ne')
  have fpos (p : C2 × E) (w : C2) (hw : w≠0) : 0<F p w := by
    apply realSquare_pos
    intro he
    have ev (v : C2) : covPair w v=0 := by
      rw [←CenteredCap.tangent_back p.1 v,←Frame.pair,he]; simp [covPair]
    exact hw (Prod.ext (by simpa [covPair] using ev (1,0)) (by simpa [covPair] using ev (0,1)))
  obtain ⟨l,u,hl,hu,H⟩ := quadratic_comparison_on_compact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) F G
    cF.continuousOn cG.continuousOn (fun p _ w hw => fpos p w hw)
    (fun _ _ _ hw => div_pos (capDual_positive hw) (Real.rpow_pos_of_pos (pos _) _))
    (fun p c w => by
      change realSquare (((CenteredCap.adapted p.1).dual.restrictScalars ℝ) (c • w))=_
      rw [map_smul,realSquare_smul]; rfl)
    (fun p c w => by dsimp only [G]; rw [capDual_smul]; ring)
  exact ⟨l,u,hl,hu,fun p hp x hx => H (p,x) ⟨hp,hx⟩⟩

end Ricci5.Kummer.FibreWeight
