import Ricci5.KummerMongeEllipticity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform real ellipticity of the difference equation on compact subsets
of an active chart. The constants are independent of the two endpoints. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RadialHodge

private theorem symbol_smul (A : Form) (r : ℝ) (v : Fin 4 → ℝ) :
    symbol A (r • v)=r^2*symbol A v := by simp [symbol,Pi.smul_apply,smul_eq_mul]; ring

theorem symbol_midpoint (A B : Form) (v : Fin 4 → ℝ) :
    symbol (midpoint A B) v=(symbol A v+symbol B v)/2 := by simp [symbol,midpoint]; ring

theorem uniform_positive_symbols {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (A : X → Form) (ha : Continuous (fun x => (A x).a)) (hb : Continuous (fun x => (A x).b))
    (hc : Continuous (fun x => (A x).off.re)) (hd : Continuous (fun x => (A x).off.im))
    (pos : ∀ x, (A x).positive) :
    ∃ c C : ℝ, 0<c ∧ ∀ x y (v : Fin 4 → ℝ),
      c*‖v‖^2 ≤ symbol (midpoint (A x) (A y)) v ∧ symbol (midpoint (A x) (A y)) v≤C*‖v‖^2 := by
  let S := sphere (0:Fin 4 → ℝ) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let w : Fin 4 → ℝ := fun _ => 1
  have hw : w∈S := by simp [w,S]
  letI : Nonempty S := ⟨⟨w,hw⟩⟩
  let f (p : X × S) := symbol (A p.1) p.2.val
  have eval (i : Fin 4) : Continuous (fun p : X × S => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have cont : Continuous f := by
    have a := ha.comp (continuous_fst (X:=X) (Y:=S))
    have b := hb.comp (continuous_fst (X:=X) (Y:=S))
    have d := hc.comp (continuous_fst (X:=X) (Y:=S))
    have e := hd.comp (continuous_fst (X:=X) (Y:=S))
    unfold f symbol; fun_prop
  obtain ⟨lo,_,lower⟩ := isCompact_univ.exists_isMinOn univ_nonempty cont.continuousOn
  obtain ⟨hi,_,upper⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  have snorm (v : S) : ‖v.val‖=1 := by simpa [S,mem_sphere] using v.property
  have nz (v : S) : v.val≠0 := by intro e; simpa [e] using snorm v
  have pl : 0<f lo := by
    change 0<symbol (A lo.1) lo.2.val
    rw [←symbol_matrix]; exact (cofactorReal_posDef (pos lo.1)).dotProduct_mulVec_pos (nz lo.2)
  have bound (x : X) (v : Fin 4 → ℝ) :
      f lo*‖v‖^2≤symbol (A x) v ∧ symbol (A x) v≤f hi*‖v‖^2 := by
    by_cases e : v=0
    · simp [e,symbol]
    have hn := norm_pos_iff.mpr e
    let q : S := ⟨‖v‖⁻¹ • v,by simp [S,norm_smul,hn.ne']⟩
    have se : ‖v‖ • q.val=v := by change ‖v‖ • ‖v‖⁻¹ • v=v; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    have z : symbol (A x) v=‖v‖^2*f (x,q) := by conv_lhs => rw [←se,symbol_smul]; rfl
    rw [z]
    constructor
    · rw [mul_comm (f lo)]
      exact mul_le_mul_of_nonneg_left (lower (mem_univ (x,q))) (sq_nonneg _)
    · rw [mul_comm (f hi)]
      exact mul_le_mul_of_nonneg_left (upper (mem_univ (x,q))) (sq_nonneg _)
  refine ⟨f lo,f hi,pl,fun x y v => ?_⟩
  obtain ⟨a,b⟩ := bound x v
  obtain ⟨c,d⟩ := bound y v
  rw [symbol_midpoint]; constructor <;> linarith

theorem uniform_active_chart_ellipticity (P : BackgroundScale) {v : Resolved → ℝ} (pos : PositivePotential P v)
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (i : ChartIndex) [Nonempty i.domain] {K : Set C2} (compact : IsCompact K) (ne : K.Nonempty)
    (inside : K⊆i.domain) (active : ∀ x : K, i.param ⟨x.val,inside x.property⟩∈i.active P.S) :
    let u := chartTotal P v i
    ∃ c C : ℝ, 0<c ∧ ∀ p∈K, ∀ q∈K, ∀ ξ : Fin 4 → ℝ,
      c*‖ξ‖^2≤symbol (midpoint (leviJet (secondJet u p)) (leviJet (secondJet u q))) ξ ∧
      symbol (midpoint (leviJet (secondJet u p)) (leviJet (secondJet u q))) ξ≤C*‖ξ‖^2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : Nonempty K := ne.to_subtype
  let u := chartTotal P v i
  let A (x : K) := leviJet (secondJet u x.val)
  have sd : Continuous (fun x : K => secondJet u x.val) := by
    rw [continuous_iff_continuousAt]; intro x
    have sc : ContDiffAt ℝ 2 u x.val := chartTotal_smoothAt P sm i ⟨_,inside x.property⟩
    exact ((sc.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have entry (k l : Fin 4) : Continuous (fun x : K => jetEntry (secondJet u x.val) k l) :=
    (sd.clm_apply continuous_const).clm_apply continuous_const
  have a : Continuous (fun x => (A x).a) := ((entry 1 1).add (entry 0 0)).div_const _
  have b : Continuous (fun x => (A x).b) := ((entry 3 3).add (entry 2 2)).div_const _
  have re : Continuous (fun x => (A x).off.re) := ((entry 3 1).add (entry 0 2)).div_const _
  have im : Continuous (fun x => (A x).off.im) := ((entry 2 1).sub (entry 0 3)).div_const _
  have plus (x : K) : (A x).positive := by
    let F := i.atParam ⟨x.val,inside x.property⟩
    have e := totalPotential_coefficients P F (sm _ F)
    change (leviJet (secondJet (totalPotential P F v) F.parameter.val)).positive
    rw [←e]
    exact potential_positive_in_frame P pos F (active x) (sm _)
  obtain ⟨lo,hi,hl,h⟩ := uniform_positive_symbols A a b re im plus
  exact ⟨lo,hi,hl,fun p hp q hq ξ => h ⟨p,hp⟩ ⟨q,hq⟩ ξ⟩

end Ricci5.Kummer.Forms
