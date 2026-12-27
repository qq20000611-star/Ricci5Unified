import Ricci5.KummerRadialCurlCharts
import Ricci5.KummerRadialCurlRows
import Ricci5.KummerHodgeForcingLinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The four real radial Hodge rows on all sixteen caps, with input data
specified independently of the covector. Each of the two complex rows
has one complex moment. Vanishing of those moments dispenses with the
outer correction. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration Radial

structure ShellDatum (S : ℝ) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val
  core : ∀ x≤S, val x=0
  outside : ∀ x, 2*S≤x → val x=0

def curlMoment (P : BackgroundScale) (g : ShellDatum P.S) := ∫ x in P.S..(2*P.S), x*g.val x

def curlTarget (P : BackgroundScale) (B : ℝ) (g : ShellDatum P.S) (x : ℝ) :=
  g.val x+curlMoment P g*deriv cutoff (x/B)/(B*x)

structure SolvesRows (P : BackgroundScale) (B : ℝ) (u : OneForm) (f : ℝ → C2) : Prop where
  smooth : SmoothInCharts u
  exterior_zero : ∀ y∈exterior B, u y=0
  core_zero : ∀ (b : Tip) (s : Bool) (q : affineDomain), radiusSq q.val<P.S → u (chartParam b s q)=0
  rows : ∀ (b : Tip) (s : Bool) (p : C2), lead s p≠0 → 0<flatNorm p → flatNorm p<coreRadius^2 →
    hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift u b s) p)=f (flatNorm p)

private theorem lift_angular (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (U : SupportedFlux P.S B) (b : Tip) (s : Bool) {p : C2} (hl : lead s p≠0) (hb : flatNorm p<coreRadius^2) :
    inLift (angularCorrection P hSB hf U) b s p=angularField (angularSlope U) p := by
  let q : affineDomain := ⟨encodeFlat s p, by change radiusSq _<_; rwa [(encode_pullbacks s hl).1]⟩
  have r := angular_representative P hSB hf U (.cap b s) q (mem_univ _)
  change representative _ (.cap b s) (encodeFlat s p)=_ at r
  have eqn (v:C2) : covPair (inLift (angularCorrection P hSB hf U) b s p) v=
      covPair (angularField (angularSlope U) p) v := by
    rw [inLift,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply,r]
    simpa only [curlCoeffs,covPair,zero_mul,add_zero] using angular_pullback (angularSlope U) s hl v
  exact Prod.ext (by simpa [covPair] using eqn (1,0)) (by simpa [covPair] using eqn (0,1))

private theorem density_pos_all (P : BackgroundScale) (x : ℝ) : 0<density P.a P.S x := by
  by_cases h : 0<x
  · exact density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small h
  rw [density_one_inner P.hS ((le_of_not_gt h).trans P.hS.le)]
  norm_num

theorem solve_curl (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (g : ShellDatum P.S) :
    ∃ u : OneForm, SolvesRows P B u (fun x => ((curlTarget P B g x:ℂ),0)) := by
  let f (x:ℝ) := g.val x/(2*density P.a P.S x)
  have fd : ContDiff ℝ (⊤ : ℕ∞) f := g.smooth.div (contDiff_const.mul (density_smooth _ P.hS))
    (fun x => mul_ne_zero (by norm_num) (density_pos_all P x).ne')
  have fi (x:ℝ) (hx:x≤P.S) : f x=0 := by simp [f,g.core x hx]
  have fo (x:ℝ) (hx:2*P.S≤x) : f x=0 := by simp [f,g.outside x hx]
  have val (x:ℝ) : 2*x*density P.a P.S x*f x=x*g.val x := by
    dsimp [f]; field_simp [(density_pos_all P x).ne']
  have moment : sourceMoment P f=curlMoment P g :=
    intervalIntegral.integral_congr (fun x _ => val x)
  let U := fluxFor P hsep f fd fi fo
  have sep : P.S≤B := by linarith [P.hS]
  let u := angularCorrection P sep hf U
  refine ⟨u,angular_section_smooth P sep hf U,?_,?_,?_⟩
  · intro y hy
    let F := P.frame y
    have a : y∈F.index.active B := by cases h : F.index with | window => exact hy | cap => exact mem_univ _
    apply ContinuousLinearMap.ext
    intro v
    rw [show u y v=_ from angular_eval P sep hf U F a v,
      exterior_coeffs_all U hf F hy]
    simp [covPair]
  · intro b s q hq
    let F := (ChartIndex.cap b s).atParam q
    apply ContinuousLinearMap.ext
    intro v
    change angularCorrection P sep hf U ((ChartIndex.cap b s).param q) v=_
    erw [angular_eval P sep hf U F (mem_univ _) v]
    change covPair (curlCoeffs U (.cap b s) q.val) _=0
    simp [curlCoeffs,angularSlope,U.core _ hq.le,covPair]
  · intro b s p hl hp hb
    have cont : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
    have eg : inLift u b s =ᶠ[𝓝 p] angularField (angularSlope U) := by
      filter_upwards [cont.continuousAt.eventually_ne hl,flatNorm_smooth.continuous.continuousAt.eventually_lt
        continuousAt_const hb] with z hz h
      exact lift_angular P sep hf U b s hz h
    rw [eg.fderiv_eq (𝕜:=ℝ)]
    unfold angularSlope
    have dJ : HasDerivAt U.val _ (flatNorm p) := prescribed_derivative P hsep f fd fi fo _
    rw [flux_angular_rows (a:=P.a) (S:=P.S) (J:=U.val) hp dJ]
    rw [val,moment]
    congr 1
    unfold curlTarget
    push_cast
    have hB := (P.hS.trans_le sep).ne'
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr hB]

private theorem repr_add (u v : OneForm) (i : ChartIndex) (p : C2) :
    representative (u+v) i p=representative u i p+representative v i p := by
  classical
  by_cases h : p∈i.domain <;> simp [representative,h,chartCoeffs,FibreWeight.coefficients]

private theorem lift_add (u v : OneForm) (b : Tip) (s : Bool) :
    inLift (u+v) b s= inLift u b s+inLift v b s := by
  funext z
  change inLift (u+v) b s z=inLift u b s z+inLift v b s z
  simp only [inLift,FibreWeight.coefficients,repr_add,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
  apply Prod.ext <;> dsimp <;> ring

private theorem rows_add (A : Fin 2 → Fin 2 → ℂ) (D E : C2 →L[ℝ] C2) :
    hodgeRows A (D+E)=hodgeRows A D+hodgeRows A E := by
  have j (b : Bool) (i k : Fin 2) : wirtingerJet b i k (D+E)=wirtingerJet b i k D+wirtingerJet b i k E := by
    fin_cases k <;> simp [wirtingerJet,component,mul_add] <;> ring
  apply Prod.ext <;> simp only [hodgeRows,j,Fin.sum_univ_two,Prod.fst_add,Prod.snd_add] <;> ring

theorem SolvesRows.add {P B u v f g} (a : SolvesRows P B u f) (b : SolvesRows P B v g) :
    SolvesRows P B (u+v) (f+g) := by
  refine ⟨smoothFields.add_mem a.smooth b.smooth,?_,?_,?_⟩
  · intro y hy
    change u y+v y=0
    rw [a.exterior_zero y hy,b.exterior_zero y hy,add_zero]
  · intro l s q h
    change u _+v _=0
    rw [a.core_zero l s q h,b.core_zero l s q h,add_zero]
  · intro l s p hl hp hb
    have da := (a.smooth.lift l s hl hb).differentiableAt (by simp)
    have db := (b.smooth.lift l s hl hb).differentiableAt (by simp)
    rw [lift_add,(da.hasFDerivAt.add db.hasFDerivAt).fderiv, rows_add,a.rows l s p hl hp hb,b.rows l s p hl hp hb]
    rfl

theorem SolvesRows.cmul {P B u f} (a : SolvesRows P B u f) (c : ℂ) : SolvesRows P B (c • u) (c • f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [show representative (c • u) i=(fun x => c • representative u i x) from
      funext (complex_representative c u i)]
    let L : C2 →L[ℝ] C2 := ContinuousLinearMap.lsmul ℝ ℂ c
    exact L.contDiff.contDiffOn.comp (a.smooth i) (fun _ _ => mem_univ _)
  · intro y hy
    change c • u y=0
    rw [a.exterior_zero y hy]
    apply ContinuousLinearMap.ext; intro v; exact mul_zero c
  · intro b s q h
    change c • u _=0
    rw [a.core_zero b s q h]
    apply ContinuousLinearMap.ext; intro v; exact mul_zero c
  · intro b s p hl hp hb
    have hd := (a.smooth.lift b s hl hb).differentiableAt (by simp)
    rw [show inLift (c • u) b s=c • inLift u b s from funext (complex_lift c u b s),
      (hd.hasFDerivAt.const_smul c).fderiv,mul_rows,a.rows b s p hl hp hb]
    rfl

def fullTarget (P : BackgroundScale) (B : ℝ) (g : Fin 4 → ShellDatum P.S) (x : ℝ) : C2 :=
  ((curlTarget P B (g 0) x:ℂ)+Complex.I*(curlTarget P B (g 1) x:ℂ),
   (compensatedSource P B (g 2).val x:ℂ)+Complex.I*(compensatedSource P B (g 3).val x:ℂ))

theorem solve_four_rows (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (g : Fin 4 → ShellDatum P.S) : ∃ u : OneForm, SolvesRows P B u (fullTarget P B g) := by
  obtain ⟨u₀,h₀⟩ := solve_curl P hsep hf (g 0)
  obtain ⟨u₁,h₁⟩ := solve_curl P hsep hf (g 1)
  have gauge (d : ShellDatum P.S) : ∃ w : OneForm, SolvesRows P B w (fun x => (0,(compensatedSource P B d.val x:ℂ))) := by
    obtain ⟨w,sm,ex,co,rows⟩ := solve_prescribed P hsep hf 1 d.val d.smooth d.core d.outside
    exact ⟨w,sm,ex,co,fun b s p hl hp hb => by simpa only [one_mul] using rows b s p hl hp hb⟩
  obtain ⟨u₂,h₂⟩ := gauge (g 2)
  obtain ⟨u₃,h₃⟩ := gauge (g 3)
  have sol := (h₀.add (h₁.cmul Complex.I)).add (h₂.add (h₃.cmul Complex.I))
  refine ⟨(u₀+Complex.I • u₁)+(u₂+Complex.I • u₃),?_⟩
  convert sol using 1
  funext x
  apply Prod.ext <;> simp [fullTarget]

def shellValues {S : ℝ} (g : Fin 4 → ShellDatum S) (x : ℝ) : C2 :=
  ((g 0).val x+Complex.I*(g 1).val x,(g 2).val x+Complex.I*(g 3).val x)

theorem prescribed_on_inner_shell (P : BackgroundScale) {B x : ℝ} (hB : 0<B) (hx : x<B)
    (g : Fin 4 → ShellDatum P.S) : fullTarget P B g x=shellValues g x := by
  simp [fullTarget,shellValues,curlTarget,compensated_inside P hB hx,
    deriv_cutoff_inner ((div_lt_one hB).mpr hx)]

theorem solve_zero_moments (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (g : Fin 4 → ShellDatum P.S) (h₀ : curlMoment P (g 0)=0) (h₁ : curlMoment P (g 1)=0)
    (h₂ : sourceMoment P (g 2).val=0) (h₃ : sourceMoment P (g 3).val=0) :
    ∃ u : OneForm, SolvesRows P B u (shellValues g) := by
  have ht : fullTarget P B g=shellValues g := by
    funext x
    simp [fullTarget,shellValues,curlTarget,h₀,h₁,compensated_of_zero_moment P B h₂,
      compensated_of_zero_moment P B h₃]
  rw [←ht]
  exact solve_four_rows P hsep hf g

end Ricci5.Kummer.RadialHodge
