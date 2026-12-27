import Ricci5.KummerNormalizedWedge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The trace-free intersection defect on the physical transition annulus.
Its size is R^28 with a=R^8. After dividing by that factor, simultaneous
derivatives in the relative spatial and period coordinates are bounded. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped Quaternion
namespace Ricci5.Kummer.Forms.Gram
open PeriodFrame Radial

/-- Relative cap radius, squared cutoff radius, period, and flat spatial coordinate. -/
abbrev Relative := (ℝ × ℝ) × Period × ℍ

def radialPart (v : Relative) :=
  v.1.1^4/v.1.2^2 * normalizedDefect (Quaternion.normSq v.2.2/v.1.2)

def angularPart (i j : Fin 3) (p : Period) :=
  unitCoord p i*unitCoord p j-(if i=j then (1/3:ℝ) else 0)

def profile (i j : Fin 3) (w : ℝ × Relative) :=
  (1+w.1*radialPart w.2)^(-(1/3):ℝ)*radialPart w.2*angularPart i j w.2.2.1

def physicalSource (R r₀ : ℝ) (i j : Fin 3) (v : Relative) :=
  let d := density (R^8*v.1.1) (R^2*v.1.2) (R^2*Quaternion.normSq v.2.2)
  d^(-(1/3):ℝ)*(d-1)*angularPart i j (r₀ • v.2.1)

theorem radial_rescaled {R : ℝ} (hR : 0<R) (v : Relative) :
    density (R^8*v.1.1) (R^2*v.1.2) (R^2*Quaternion.normSq v.2.2)-1 = R^28*radialPart v := by
  by_cases hS : v.1.2=0
  · simp [hS,density,radialPart]
  · have hs := mul_ne_zero (pow_ne_zero 2 hR.ne') hS
    have hd := congrFun (density_rescaled (R^8*v.1.1) hs) (R^2*Quaternion.normSq v.2.2)
    rw [hd,radialPart]
    have hu : (R^2*v.1.2)⁻¹*(R^2*Quaternion.normSq v.2.2)=Quaternion.normSq v.2.2/v.1.2 := by
      field_simp
    rw [hu]
    field_simp

theorem physical_rescaled {R r₀ : ℝ} (hR : 0<R) (hr : 0<r₀) (i j : Fin 3) :
    physicalSource R r₀ i j=(R^28) • (fun v : Relative => profile i j (R^28,v)) := by
  funext v
  have hd := radial_rescaled hR v
  have he : density (R^8*v.1.1) (R^2*v.1.2) (R^2*Quaternion.normSq v.2.2)=1+R^28*radialPart v := by linarith
  have ha (k : Fin 3) : unitCoord (r₀ • v.2.1) k=unitCoord v.2.1 k := by
    simp only [unitCoord,magnitude_scale _ hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr.ne']
  simp only [physicalSource,he,Pi.smul_apply,smul_eq_mul,profile,angularPart,ha]
  ring

def parameterBox (B : ℝ) : Set Relative :=
  (Icc (1/2:ℝ) 2 ×ˢ Icc (1/2:ℝ) 2) ×ˢ
    (Icc (fun _ : Fin 3 => (-2:ℝ)) (fun _ => 2) ∩ {p | 1/2≤horizontal p}) ×ˢ closedBall 0 B

theorem box_compact (B : ℝ) : IsCompact (parameterBox B) := by
  have hh : Continuous horizontal := Real.continuous_sqrt.comp
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  exact (isCompact_Icc.prod isCompact_Icc).prod ((isCompact_Icc.inter_right
    (isClosed_le continuous_const hh)).prod (isCompact_closedBall _ _))

private theorem quat_norm_smooth : ContDiff ℝ (⊤ : ℕ∞) (Quaternion.normSq : ℍ → ℝ) := by
  have h : (Quaternion.normSq : ℍ → ℝ) = fun z => ‖z‖^2 := by
    funext z; rw [Quaternion.normSq_eq_norm_mul_self,sq]
  rw [h]; exact contDiff_norm_sq ℝ

private theorem magnitude_smooth {p : Period} (hp : 0<magnitude p) :
    ContDiffAt ℝ (⊤ : ℕ∞) magnitude p := by
  have he : magnitude = (fun x : Period => Real.sqrt (x 0^2+x 1^2+x 2^2)) := by
    funext x; rw [magnitude,horizontal_sq]
  have hh := Real.sqrt_pos.mp (show 0<Real.sqrt (p 0^2+p 1^2+p 2^2) from by simpa only [he] using hp)
  rw [he]
  exact ((((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2).add ((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2)).add
    ((contDiff_apply ℝ ℝ 2).contDiffAt.pow 2)).sqrt hh.ne'

theorem radialPart_smooth {v : Relative} (hS : v.1.2≠0) : ContDiffAt ℝ (⊤ : ℕ∞) radialPart v := by
  have ha := (contDiffAt_fst.comp v contDiffAt_fst : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Relative => z.1.1) v)
  have hs := (contDiffAt_snd.comp v contDiffAt_fst : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Relative => z.1.2) v)
  have hx := (contDiffAt_snd.comp v contDiffAt_snd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Relative => z.2.2) v)
  exact ((ha.pow 4).div (hs.pow 2) (pow_ne_zero 2 hS)).mul
    (normalizedDefect_smooth.contDiffAt.comp v ((quat_norm_smooth.contDiffAt.comp v hx).div hs hS))

theorem profile_smooth {i j : Fin 3} {w : ℝ × Relative} (hS : w.2.1.2≠0)
    (hp : 0<magnitude w.2.2.1) (hpos : 0<1+w.1*radialPart w.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (profile i j) w := by
  have hr := (radialPart_smooth hS).comp w (contDiffAt_snd (𝕜:=ℝ))
  have hbase : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × Relative => 1+z.1*radialPart z.2) w :=
    contDiffAt_const.add (contDiffAt_fst.mul hr)
  have hP := (contDiffAt_fst.comp w (contDiffAt_snd.comp w contDiffAt_snd) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × Relative => z.2.2.1) w)
  have hc (k : Fin 3) := ((contDiff_apply ℝ ℝ k).contDiffAt.div (magnitude_smooth hp) hp.ne').comp w hP
  exact ((hbase.rpow_const_of_ne hpos.ne').mul hr).mul (((hc i).mul (hc j)).sub contDiffAt_const)

/-- Uniform over the full relative box and including the limiting amplitude
zero. The period and space arguments are differentiated together. -/
theorem uniform_profile (B : ℝ) : ∃ ε : ℝ, 0<ε ∧ ∀ (n : ℕ) (i j : Fin 3), ∃ C : ℝ, 0≤C ∧
    ∀ t∈Icc 0 ε, ∀ v∈parameterBox B,
      0<1+t*radialPart v ∧ ‖iteratedFDeriv ℝ n (profile i j) (t,v)‖≤C := by
  have hs {v : Relative} (hv : v∈parameterBox B) : 0<v.1.2 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv.1.2.1
  have hp {v : Relative} (hv : v∈parameterBox B) : 0<magnitude v.2.1 := by
    have hh := (show (0:ℝ)<1/2 by norm_num).trans_le hv.2.1.2
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  have hcont : ContinuousOn (fun v => |radialPart v|) (parameterBox B) := fun v hv =>
    (radialPart_smooth (hs hv).ne').continuousAt.abs.continuousWithinAt
  obtain ⟨K,hK⟩ := (box_compact B).bddAbove_image hcont
  let A := max K 1
  have hA : 0<A := zero_lt_one.trans_le (le_max_right _ _)
  let ε := 1/(2*A)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hpos {t : ℝ} (ht : t∈Icc 0 ε) {v : Relative} (hv : v∈parameterBox B) : 0<1+t*radialPart v := by
    have hlo := (abs_le.mp ((hK (mem_image_of_mem _ hv)).trans (le_max_left K 1))).1
    have hmul := mul_le_mul_of_nonneg_left hlo ht.1
    have ht' := (le_div_iff₀ (by positivity : 0<2*A)).mp ht.2
    nlinarith
  refine ⟨ε,hε,fun n i j => ?_⟩
  let D := Icc 0 ε ×ˢ parameterBox B
  have hC : ContinuousOn (fun w => ‖iteratedFDeriv ℝ n (profile i j) w‖) D := by
    intro w hw
    have hd := profile_smooth (i:=i) (j:=j) (w:=w) (hs hw.2).ne' (hp hw.2) (hpos hw.1 hw.2)
    exact (hd.differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨C,h⟩ := (isCompact_Icc.prod (box_compact B)).bddAbove_image hC
  exact ⟨max C 0,le_max_right _ _,fun _ ht _ hv => ⟨hpos ht hv,(h (mem_image_of_mem _ ⟨ht,hv⟩)).trans (le_max_left _ _)⟩⟩


/-- In relative coordinates the expression being estimated is a component of
the normalized intersection matrix of the actual marked forms. -/
theorem physical_on_cap (M : Marking) (R r₀ : ℝ) (v : Relative) (b : Tip) (s : Bool)
    (x : CanonicalForm.C2) (hh : 0<horizontal (r₀ • v.2.1))
    (hM : M.rotation=PeriodFrame.lift (r₀ • v.2.1))
    (ha : M.scale.a=R^8*v.1.1) (hS : M.scale.S=R^2*v.1.2)
    (hx : CapMetric.radiusSq x=R^2*Quaternion.normSq v.2.2) :
    ∃ A : CanonicalForm.C2 ≃L[ℝ] CanonicalForm.C2, ∀ i j,
      tracefree (normalized (fromCap M b s x A)) i j=physicalSource R r₀ i j v := by
  obtain ⟨A,_,_,H⟩ := on_marked_cap M hh hM b s x
  exact ⟨A,fun i j => by simpa only [CapMetric.capD,ha,hS,hx,physicalSource,angularPart] using H i j⟩

private theorem fixed_amplitude_bound {f : ℝ × Relative → ℝ} {t : ℝ} {v : Relative} {n : ℕ}
    (hf : ContDiffAt ℝ n f (t,v)) :
    ‖iteratedFDeriv ℝ n (fun y => f (t,y)) v‖≤‖iteratedFDeriv ℝ n f (t,v)‖ := by
  let L := (0 : Relative →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Relative)
  let g := fun y : ℝ × Relative => f ((t,0)+y)
  have ht : (t,0)+L v=(t,v) := by simp [L]
  have hg : ContDiffAt ℝ n g (L v) := by
    exact (ht ▸ hf : ContDiffAt ℝ n f ((t,0)+L v)).comp (L v) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,hU,hopen,hv⟩ := _root_.mem_nhds_iff.mp (hg.eventually (by simp))
  have hdiff : ContDiffOn ℝ n g U := fun y hy => (show ContDiffAt ℝ n g y from hU hy).contDiffWithinAt
  have hpre := hopen.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hdiff hopen.uniqueDiffOn hpre.uniqueDiffOn hv (i:=n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hpre hv,iteratedFDerivWithin_of_isOpen n hopen hv] at he
  have hL : ‖L‖≤1 := L.opNorm_le_bound zero_le_one (fun y => by simp [L,Prod.norm_def])
  have hfun : g ∘ L=(fun y => f (t,y)) := by funext y; simp [g,L]
  rw [←hfun,he]
  refine ((iteratedFDeriv ℝ n g (L v)).norm_compContinuousLinearMap_le _).trans ?_
  have hprod : (∏ _ : Fin n, ‖L‖)≤1 := by simpa using (pow_le_one₀ (norm_nonneg L) hL : ‖L‖^n≤1)
  have hjet : iteratedFDeriv ℝ n g (L v)=iteratedFDeriv ℝ n f (t,v) := by
    dsimp only [g]
    rw [iteratedFDeriv_comp_add_left,ht]
  simpa only [hjet,mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ n g (L v)))

set_option maxHeartbeats 700000 in
/-- At every finite order, the physical normalized defect carries the same
amplitude uniformly in all relative spatial, cutoff and period variables. -/
theorem weighted_source (B : ℝ) : ∃ ε : ℝ, 0<ε ∧ ∀ (n : ℕ) (i j : Fin 3), ∃ C : ℝ, 0≤C ∧
    ∀ {R r₀ : ℝ}, 0<R → R^28≤ε → 0<r₀ → ∀ v∈parameterBox B,
      R^(5/4:ℝ)*‖iteratedFDeriv ℝ n (physicalSource R r₀ i j) v‖ ≤ C*(R^8)^(117/32:ℝ) := by
  obtain ⟨ε,hε,H⟩ := uniform_profile B
  refine ⟨ε,hε,fun n i j => ?_⟩
  obtain ⟨C,hC,h⟩ := H n i j
  refine ⟨C,hC,fun {R r₀} hR hRe hr v hv => ?_⟩
  obtain ⟨hpos,hbound⟩ := h (R^28) ⟨(pow_pos hR 28).le,hRe⟩ v hv
  have hs : 0<v.1.2 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv.1.2.1
  have hh : 0<horizontal v.2.1 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv.2.1.2
  have hp : 0<magnitude v.2.1 := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  have hd : ContDiffAt ℝ n (profile i j) (R^28,v) :=
    (profile_smooth (i:=i) (j:=j) (w:=(R^28,v)) hs.ne' hp hpos).of_le (WithTop.coe_le_coe.mpr le_top)
  have hslice : ContDiffAt ℝ n (fun y : Relative => profile i j (R^28,y)) v :=
    hd.comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hnorm := (fixed_amplitude_bound (f:=profile i j) (t:=R^28) (v:=v) hd).trans hbound
  have hweight : R^(5/4:ℝ)*R^28=(R^8)^(117/32:ℝ) := by
    rw [←Real.rpow_natCast_mul hR.le,←Real.rpow_natCast R 28,←Real.rpow_add hR]
    norm_num
  rw [physical_rescaled (R:=R) (r₀:=r₀) hR hr i j,iteratedFDeriv_const_smul_apply (a:=R^28) hslice,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hR 28),←mul_assoc,hweight,mul_comm C]
  exact mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (pow_pos hR 8).le _)

end Ricci5.Kummer.Forms.Gram
