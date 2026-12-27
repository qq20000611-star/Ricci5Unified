import Ricci5.KummerCoreArithmetic
import Ricci5.KummerWeightScaling
import Ricci5.KummerTorusWeightLimit
import Ricci5.KummerChartCompactness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical points and their actual coordinates in the three limiting
geometries. A bounded cap center may lie on the exceptional sphere. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight

def CapSite (P : BackgroundScale) (y : Resolved) (b : Tip) (s : Bool) (z : C2) : Prop :=
  ∃ f : affineDomain, chartParam b s f=y ∧ CapHodgeScale.linear P.a z=f.val ∧ P.a^2*radiusSq z<P.S

def ConeSite (y : Resolved) (b : Tip) (s : Bool) (r : ℝ) (z : C2) : Prop :=
  0<r ∧ flatNorm z=1 ∧ 1/2≤‖lead s z‖ ∧ ∃ f : affineDomain,
    chartParam b s f=y ∧ encodeFlat s (r • z)=f.val

def FlatSite (P : BackgroundScale) (y : Resolved) (t : Torus) : Prop :=
  quotientPoint t=blowdown y ∧ quotientPoint t∈regular ∧ y∈exterior P.S

def CapMarks (P : ℕ → BackgroundScale) (y : ℕ → Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (z : ℕ → C2) (p : C2), Tendsto z atTop (𝓝 p) ∧ ∀ n, CapSite (P n) (y n) b s (z n)

def ConeMarks (P : ℕ → BackgroundScale) (y : ℕ → Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (r : ℕ → ℝ) (z : ℕ → C2) (p : C2), Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 p) ∧
    flatNorm p=1 ∧ lead s p≠0 ∧ ∀ n, ConeSite (y n) b s (r n) (z n)

def FlatMarks (P : ℕ → BackgroundScale) (y : ℕ → Resolved) : Prop :=
  ∃ (t : ℕ → Torus) (p : Torus), Tendsto t atTop (𝓝 p) ∧ p∉range halfPeriod ∧ ∀ n, FlatSite (P n) (y n) (t n)

theorem constant_side (s : ℕ → Bool) : ∃ (i : Bool) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, s (φ n)=i := by
  by_cases h : ∃ᶠ n in atTop, s n=true
  · obtain ⟨φ,hm,hφ⟩:=extraction_of_frequently_atTop h
    exact ⟨true,φ,hm,hφ⟩
  · have ev : ∀ᶠ n in atTop, s n=false := (not_frequently.mp h).mono fun n hn => by cases e : s n <;> simp_all
    obtain ⟨φ,hm,hφ⟩:=extraction_of_eventually_atTop ev
    exact ⟨false,φ,hm,hφ⟩

theorem select_coordinates {K : Set C2} (hk : IsCompact K) {A : ℕ → Bool → C2 → Prop}
    (h : ∃ᶠ n in atTop, ∃ (s : Bool) (z : C2), z∈K ∧ A n s z) :
    ∃ (φ : ℕ → ℕ) (s : Bool) (z : ℕ → C2) (p : C2), StrictMono φ ∧ p∈K ∧
      Tendsto z atTop (𝓝 p) ∧ ∀ n,A (φ n) s (z n) := by
  obtain ⟨ψ,hm,H⟩:=extraction_of_frequently_atTop h
  choose side pts inside ok using H
  obtain ⟨s,ξ,hξ,fix⟩:=constant_side side
  obtain ⟨p,hp,θ,hθ,conv⟩:=hk.tendsto_subseq (fun n => inside (ξ n))
  exact ⟨ψ ∘ ξ ∘ θ,s,pts ∘ ξ ∘ θ,p,hm.comp (hξ.comp hθ),hp,conv,fun n => (fix (θ n)) ▸ ok (ξ (θ n))⟩

theorem flatNorm_continuous : Continuous flatNorm :=
  (normSq_smooth.continuous.comp continuous_fst).add (normSq_smooth.continuous.comp continuous_snd)

theorem unit_closedBall {z : C2} (hz : flatNorm z=1) : z∈closedBall 0 1 := by
  have H : ‖z.1‖^2+‖z.2‖^2=1 := by simpa [flatNorm,Complex.normSq_eq_norm_sq] using hz
  exact mem_closedBall_zero_iff.mpr (max_le (by nlinarith [sq_nonneg ‖z.2‖]) (by nlinarith [sq_nonneg ‖z.1‖]))

theorem compact_cap_centers {P : ℕ → BackgroundScale} {y : ℕ → Resolved} (b : Tip)
    (hr : ∀ᶠ n in atTop,radius b (blowdown (y n))<gateRadius)
    (hd : ∀ᶠ n in atTop,denominator b (blowdown (y n))<coreRadius^2)
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) {L : ℝ}
    (bound : ∃ᶠ n in atTop,denominator b (blowdown (y n))≤(P n).a^2*L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CapMarks (P ∘ φ) (y ∘ φ) := by
  have small : ∀ᶠ n in atTop, (P n).a^2*L<(P n).S := by
    have lim : Tendsto (fun n => ((P n).a^2/(P n).S)*L) atTop (𝓝 0) := by simpa using hS.mul_const L
    filter_upwards [lim.eventually_lt_const one_pos] with n hn
    rw [div_mul_eq_mul_div] at hn
    simpa using (div_lt_iff₀ (P n).hS).mp hn
  have h : ∃ᶠ n in atTop,∃ (s : Bool) (z : C2), z∈closedBall 0 (max 1 L) ∧ CapSite (P n) (y n) b s z := by
    apply (bound.and_eventually (hr.and (hd.and small))).mono
    rintro n ⟨bn,rn,dn,sn⟩
    obtain ⟨s,z,hy,hz,_,hL,hK⟩:=CenteredCap.core_representative (P n).ha b (y n) rn dn bn
    let f:=affineChart b s ⟨y n,hy⟩
    have eqn : chartParam b s f=y n := congrArg Subtype.val ((affineChart b s).left_inv ⟨y n,hy⟩)
    exact ⟨s,z,hK,f,eqn,hz,(mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans_lt sn⟩
  obtain ⟨φ,s,z,p,hm,_,conv,all⟩:=select_coordinates (isCompact_closedBall _ _) h
  exact ⟨φ,hm,b,s,z,p,conv,all⟩

theorem intermediate_centers {P : ℕ → BackgroundScale} {y : ℕ → Resolved} (b : Tip)
    (hr : ∀ᶠ n in atTop,radius b (blowdown (y n))<gateRadius)
    (hd : Tendsto (fun n => denominator b (blowdown (y n))) atTop (𝓝 0))
    (hinf : Tendsto (fun n => denominator b (blowdown (y n))/(P n).a^2) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConeMarks (P ∘ φ) (y ∘ φ) := by
  let den (n : ℕ):=denominator b (blowdown (y n))
  let r (n : ℕ):=Real.sqrt (den n)
  have r0 : Tendsto r atTop (𝓝 0) := by simpa [r,den,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hd
  have inv : Tendsto (fun n => (den n/(P n).a^2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hinf
  have ratio : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) := by
    have eqn n : Real.sqrt ((den n/(P n).a^2)⁻¹)=(P n).a/r n := by
      rw [inv_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (P n).ha.le]
    simpa only [comp_def,eqn,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp inv
  have pos : ∀ᶠ n in atTop, 0<den n := (hinf.eventually_gt_atTop 0).mono fun n hn =>
    (div_pos_iff_of_pos_right (sq_pos_of_pos (P n).ha)).mp hn
  have h : ∀ᶠ n in atTop,∃ (s : Bool) (z : C2), z∈closedBall 0 1 ∧ ConeSite (y n) b s (r n) z := by
    filter_upwards [hr,hd.eventually_lt_const core_sq_pos,pos] with n rn dn pn
    obtain ⟨s,z,hy,hz,unit,leadB⟩:=Annular.regular_lift b (y n) rn dn pn
    let f:=affineChart b s ⟨y n,hy⟩
    have eqn : chartParam b s f=y n := congrArg Subtype.val ((affineChart b s).left_inv ⟨y n,hy⟩)
    exact ⟨s,z,unit_closedBall unit,Real.sqrt_pos.mpr pn,unit,leadB,f,eqn,hz⟩
  obtain ⟨φ,s,z,p,hm,_,conv,H⟩:=select_coordinates (isCompact_closedBall _ _) h.frequently
  have lc : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have unit : flatNorm p=1 := tendsto_nhds_unique ((flatNorm_continuous.tendsto _).comp conv)
    (tendsto_const_nhds.congr (fun n => (H n).2.1.symm))
  have lb : 1/2≤‖lead s p‖ := ge_of_tendsto ((lc.norm.tendsto _).comp conv) (Eventually.of_forall fun n => (H n).2.2.1)
  have lp : lead s p≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) lb))
  exact ⟨φ,hm,b,s,r ∘ φ,z,p,r0.comp hm.tendsto_atTop,ratio.comp hm.tendsto_atTop,conv,unit,lp,H⟩

end Ricci5.Kummer.Concentration
