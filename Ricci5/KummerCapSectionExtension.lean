import Ricci5.KummerCoreArithmetic
import Ricci5.KummerRadialHodgeRange
import Ricci5.KummerConeSelection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Restriction of a compact K3 solution to a cap and zero extension
to its whole flat double cover. The two affine sides have the same
pulled-back coefficients wherever either may be chosen. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration Radial

theorem cap_exterior_of_large {B : ℝ} (b : Tip) (s : Bool) (q : affineDomain)
    (hq : 2*B<radiusSq q.val) : chartParam b s q∈exterior B := by
  intro c hc
  by_cases e : c=b
  · subst c
    exact hq.not_ge ((cap_radius_data b s q).2 ▸ hc.2)
  have br : radius b (blowdown (chartParam b s q))<gateRadius :=
    (core_data b ((line_mass s q.val).trans_lt q.property)).1
  have cr : radius c (blowdown (chartParam b s q))<1/4 := hc.1.trans_lt (by norm_num [gateRadius])
  exact disjoint_left.mp (quotient_balls_disjoint e) ((mem_tipBall_iff c _).mpr cr)
    ((mem_tipBall_iff b _).mpr (br.trans_le gate_le_quarter))

def capExtension (u : OneForm) (b : Tip) (z : C2) : C2 :=
  if z≠0 ∧ flatNorm z<coreRadius^2 then
    if z.1=0 then inLift u b true z else inLift u b false z
  else 0

theorem capExtension_eq (u : OneForm) (b : Tip) (s : Bool) {p : C2}
    (hl : lead s p≠0) (hb : flatNorm p<coreRadius^2) : capExtension u b p=inLift u b s p := by
  have nz : p≠0 := fun e => hl (by cases s <;> simp [e,lead])
  simp only [capExtension,if_pos (And.intro nz hb)]
  cases s
  · exact if_neg hl
  by_cases h:p.1=0
  · rw [if_pos h]
  rw [if_neg h]
  exact (lift_independent u b h hl (by change radiusSq _<_; rwa [(encode_pullbacks true hl).1])).symm

private theorem local_eq_lift (u : OneForm) (b : Tip) (s : Bool) {p : C2}
    (hl : lead s p≠0) (hb : flatNorm p<coreRadius^2) :
    capExtension u b =ᶠ[𝓝 p] inLift u b s := by
  have cont : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  filter_upwards [cont.continuousAt.eventually_ne hl,flatNorm_continuous.continuousAt.eventually_lt
    continuousAt_const hb] with q hq hq'
  exact capExtension_eq u b s hq hq'

theorem SolvesRows.extension_zero {P B u f} (H : SolvesRows P B u f) (b : Tip) {z : C2}
    (h : flatNorm z<P.S ∨ 2*B<flatNorm z) : capExtension u b z=0 := by
  by_cases a : z≠0 ∧ flatNorm z<coreRadius^2
  · let s := sideOf (⟨z,a.1⟩ : PuncturedLift)
    have hl : lead s z≠0 := sideOf_valid _
    rw [capExtension_eq u b s hl a.2]
    let q : affineDomain := ⟨encodeFlat s z, (encode_pullbacks s hl).1.trans_lt a.2⟩
    have rad : radiusSq q.val=flatNorm z := (encode_pullbacks s hl).1
    have zero : u (chartParam b s q)=0 := h.elim
      (fun lt => H.core_zero b s q (rad.trans_lt lt))
      (fun lt => H.exterior_zero _ (cap_exterior_of_large b s q (lt.trans_eq rad.symm)))
    have ev (v:C2) := lift_eval u b s (f:=q) (p:=z) rfl v
    apply Prod.ext
    · simpa [zero,covPair] using! ev (1,0)
    · simpa [zero,covPair] using! ev (0,1)
  exact if_neg a

private theorem fits_radius {B : ℝ} (hf : 2*B<(coreRadius/2)^2) : 2*B<coreRadius^2 :=
  hf.trans (by core_bound)

theorem SolvesRows.compact_extension {P B u f} (H : SolvesRows P B u f)
    (hf : 2*B<(coreRadius/2)^2) (b : Tip) :
    ContDiff ℝ 1 (capExtension u b) ∧ HasCompactSupport (capExtension u b) ∧
    capExtension u b =ᶠ[𝓝 0] 0 := by
  have near : capExtension u b =ᶠ[𝓝 0] 0 := by
    have lt : flatNorm (0:C2)<P.S := by simpa [flatNorm] using P.hS
    exact (flatNorm_continuous.continuousAt.eventually_lt continuousAt_const lt).mono
      (fun x hx => H.extension_zero b (Or.inl hx))
  refine ⟨contDiff_iff_contDiffAt.mpr (fun p => ?_),?_,near⟩
  · by_cases h:p=0
    · subst p; exact contDiffAt_const.congr_of_eventuallyEq near
    by_cases a : flatNorm p<coreRadius^2
    · let s := sideOf (⟨p,h⟩ : PuncturedLift)
      have hl : lead s p≠0 := sideOf_valid _
      exact ((H.smooth.lift b s hl a).of_le (by simp)).congr_of_eventuallyEq (local_eq_lift u b s hl a)
    have big := (fits_radius hf).trans_le (le_of_not_gt a)
    apply contDiffAt_const.congr_of_eventuallyEq
    exact (continuousAt_const.eventually_lt flatNorm_continuous.continuousAt big).mono
      (fun x hx => H.extension_zero b (Or.inr hx))
  · apply HasCompactSupport.intro (isCompact_closedBall (0:C2) 1)
    intro p hp
    by_cases a : flatNorm p<coreRadius^2
    · exfalso
      apply hp
      have bound : ‖p.1‖^2+‖p.2‖^2<1 := by
        simpa only [flatNorm,Complex.normSq_eq_norm_sq] using a.trans (core_sq_le.trans_lt (by norm_num) : coreRadius^2<1)
      exact mem_closedBall_zero_iff.mpr (max_le (by nlinarith [sq_nonneg ‖p.2‖]) (by nlinarith [sq_nonneg ‖p.1‖]))
    exact if_neg (fun h => a h.2)

theorem SolvesRows.extension_rows (P : BackgroundScale) {B u} (g : Fin 4 → ShellDatum P.S)
    (H : SolvesRows P B u (shellValues g)) (hsep : 2*P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (b : Tip) {p : C2} (hp : p≠0) :
    hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (capExtension u b) p)=shellValues g (flatNorm p) := by
  by_cases a : flatNorm p<coreRadius^2
  · let s := sideOf (⟨p,hp⟩ : PuncturedLift)
    have hl : lead s p≠0 := sideOf_valid _
    rw [(local_eq_lift u b s hl a).fderiv_eq (𝕜:=ℝ)]
    exact H.rows b s p hl (flatNorm_positive hp) a
  have big := (fits_radius hf).trans_le (le_of_not_gt a)
  have eqn : capExtension u b =ᶠ[𝓝 p] (fun _ => 0) :=
    (continuousAt_const.eventually_lt flatNorm_continuous.continuousAt big).mono
      (fun x hx => H.extension_zero b (Or.inr hx))
  have z (i : Fin 4) := (g i).outside (flatNorm p) (by linarith [P.hS])
  simp [eqn.fderiv_eq (𝕜:=ℝ),shellValues,z,hodgeRows,wirtingerJet,component]

end Ricci5.Kummer.RadialHodge
