import Ricci5.KummerOrbitFrameRates

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


abbrev ChangeData := ℍ × LinkCoeff × ℝ × ℝ × ℝ

def frameChange (s : Tip → Bool) (b : Tip) (j : Fin 3) (q q₀ : Labels) : ChangeData :=
  let x := frameProfile s q b
  let y := frameProfile s q₀ b
  (star x.1,linkCoeff (star x.1 * component j * x.1),
   x.2.1/y.2.1,y.2.1/x.2.1,y.2.2/x.2.2)

theorem frameChange_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g : E → Labels} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    {s : Tip → Bool} (a : f x ∈ admissibleFrame s) (d : g x ∈ admissibleFrame s)
    (b : Tip) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => frameChange s b j (f t) (g t)) x := by
  have sf := contDiffAt_pi.mp ((frame_regular a).comp x hf) b
  have sg := contDiffAt_pi.mp ((frame_regular d).comp x hg) b
  have st := quatStar.contDiff.contDiffAt.comp x sf.fst
  have h := (st.mul (contDiffAt_const (c:=component j))).mul sf.fst
  obtain ⟨i,l,k⟩ := quaternion_parts h
  have ap := ratio_pos (a b).1
  have dp := ratio_pos (d b).1
  exact st.prodMk ((i.prodMk (l.prodMk k)).prodMk
    ((sf.snd.fst.div sg.snd.fst dp.1.ne').prodMk
      ((sg.snd.fst.div sf.snd.fst ap.1.ne').prodMk (sg.snd.snd.div sf.snd.snd ap.2.ne'))))

theorem frameChange_eq {R : ℝ} (rp : 0 < R) {p u w : Labels} {s : Tip → Bool}
    {M N : IndependentMarking}
    (a : M.Realizes (relativePeriod (R^8) p u) s)
    (d : N.Realizes (relativePeriod (R^8) p w) s) (b : Tip) (j : Fin 3) :
    let x := N.tip b
    let y := M.tip b
    frameChange s b j (p+w) (p+u) =
      (star x.rotation,linkCoeff (star x.rotation * component j * x.rotation),
      x.scale.a/y.scale.a,y.scale.a/x.scale.a,y.scale.S/x.scale.S) := by
  have hp := (M.tip b).scale.ha
  have hq := (N.tip b).scale.ha
  have hs := (N.tip b).scale.hS
  simp only [frameChange,←(frame_realization rp a).2,←(frame_realization rp d).2,
    observedFrame,Prod.mk.injEq,true_and]
  exact ⟨by field_simp,by field_simp,by field_simp⟩

theorem frame_param_cont {R : ℝ} (rp : 0 < R) {p u : Labels} {s : Tip → Bool}
    {M : Labels → IndependentMarking}
    (real : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) (b : Tip) :
    ContinuousAt (fun w => ((M w).tip b).scale.a) u ∧
    ContinuousAt (fun w => ((M w).tip b).scale.S) u := by
  have sm := contDiffAt_pi.mp (frame_regular (frame_realization rp real.self_of_nhds).1) b
  have t := sm.continuousAt.comp (f:=fun w => p+w) (continuous_const.add continuous_id).continuousAt
  constructor
  · exact (continuousAt_const.mul t.snd.fst).congr
      (show (fun w => R^8 * capRatio ((p+w) b)) =ᶠ[𝓝 u] _ from
        real.mono fun w hw => ((M w).ratios rp hw b).1.symm)
  · exact (continuousAt_const.mul t.snd.snd).congr
      (show (fun w => R^2 * shellRatio ((p+w) b)) =ᶠ[𝓝 u] _ from
        real.mono fun w hw => ((M w).ratios rp hw b).2.symm)


abbrev RateIndex := (Tip → Bool) × Tip × Fin 3

theorem frame_model_rate {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : ℝ} (hd : 0 < d) (C : ℝ) {K : Set (E × C2)} (cp : IsCompact K)
    (F : ChangeData × E → H) (sm : ContDiff ℝ ∞ F)
    {U : Set (H × C2)} (cu : IsCompact U) (B : H × C2 → ℝ) (sb : ∀ x ∈ U, ContDiffAt ℝ ∞ B x)
    (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : Tip → Bool) (b : Tip) (j : Fin 3) (p u v : Labels),
      p+u ∈ frameInterior C d s → ‖v‖ ≤ 1 →
      ∀ (e : E) (o : C2) {θ : ℝ}, θ ∈ Ioc (0:ℝ) (1/64) →
      ∀ x, (e,zoom o θ θ x) ∈ K →
      (F (frameChange s b j (p+u) (p+u),e),zoom o θ θ x) ∈ U →
      ∀ X : Labels → C2 → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u,
        X w y = B (F (frameChange s b j (p+w) (p+u),e),zoom o θ θ y)) →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (paramRate X u v) x‖ ≤ G := by
  let K' (i : RateIndex) := {x : (Labels × E) × C2 | x.1.1 ∈ frameInterior C d i.1 ∧ (x.1.2,x.2) ∈ K}
  have cp' (i) : IsCompact (K' i) := by
    let g := fun x : Labels × E × C2 => ((x.1,x.2.1),x.2.2)
    have e : K' i = g '' (frameInterior C d i.1 ×ˢ K) := by
      ext ⟨⟨q,e⟩,x⟩
      exact ⟨fun h => ⟨(q,e,x),h,rfl⟩,by rintro ⟨z,h,eq⟩;rw [←eq];exact h⟩
    rw [e]
    exact ((frameInterior_compact C d i.1).prod cp).image (by unfold g; fun_prop)
  let A (i : RateIndex) := fun x : Labels × (Labels × E) × C2 =>
    (F (frameChange i.1 i.2.1 i.2.2 x.1 x.2.1.1,x.2.1.2),x.2.2)
  have h (i : RateIndex) (x) (hx : x ∈ frameInterior C d i.1 ×ˢ K' i) :
      ContDiffAt ℝ ∞ (A i) x := by
    have z := frameChange_regular (x:=x) (f:=Prod.fst) (g:=fun t => t.2.1.1) contDiffAt_fst
      contDiffAt_snd.fst.fst (frameInterior_admissible hd hx.1)
      (frameInterior_admissible hd hx.2.1) i.2.1 i.2.2
    exact (sm.contDiffAt.comp x (z.prodMk contDiffAt_snd.fst.snd)).prodMk contDiffAt_snd.snd
  have aux (i : RateIndex) := compact_rate_model (E:=Labels × E) (H:=H × C2)
    (frameInterior_compact C d i.1) (cp' i) (A i) (h i) cu B sb n
  obtain ⟨G,gp,bd⟩ := finite_uniform_rate aux
  refine ⟨G,gp,?_⟩
  intro s b j p u v hq hv e o θ ht x hx hm X eq l hs hl
  obtain ⟨_,le,est⟩ := bd (s,b,j)
  exact (est p u v hq hv (p+u,e) o ht x ⟨hq,hx⟩ hm X eq l hs hl).trans le

end Ricci5.Kummer.Forms.IndependentMarking
