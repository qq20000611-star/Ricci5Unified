import Ricci5.KummerOrbitWeightedVariation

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

theorem compact_vector_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Labels × E)} (cp : IsCompact K) {F : Labels × E → Period}
    (sm : ∀ z ∈ K, ContDiffAt ℝ ∞ F z) (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p u v : Labels) (o : E) (A : C2 →L[ℝ] E),
      ‖v‖ ≤ 1 → (∀ w, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1) →
      ∀ x, (p+u,o+A x) ∈ K → ∀ (X : Labels → C2 → Period),
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = F (p+w,o+A y)) →
      ContDiffAt ℝ ∞ (paramRate X u v) x ∧ ∀ l, Short l → l.length ≤ n → ‖jetList l (paramRate X u v) x‖ ≤ G := by
  have ds : ∀ z ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ F) z :=
    fun z hz => (sm z hz).fderiv_right (by simp)
  obtain ⟨G,gp,bd⟩ := compact_affine_jets cp n ds
  refine ⟨G,gp,?_⟩
  intro p u v o A hv ha x hx X eq
  let L := (0 : C2 →L[ℝ] Labels).prod A
  let g := fun y => (p+u,o)+L y
  have ge (y) : g y = (p+u,o+A y) := by simp [g,L]
  have m : g x ∈ K := (ge x).symm ▸ hx
  have sg : ContDiff ℝ ∞ g := contDiff_const.add L.contDiff
  let T := ContinuousLinearMap.apply ℝ Period (v,(0:E))
  have e : paramRate X u v =ᶠ[𝓝 x] T ∘ (fderiv ℝ F ∘ g) := by
    have ev := ((sm _ m).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [eq,sg.continuous.continuousAt.eventually ev] with y hy hm
    rw [ge] at hm
    have d := (hm.differentiableAt (by simp)).hasFDerivAt.comp u
      (((hasFDerivAt_id (𝕜:=ℝ) u).const_add p).prodMk (hasFDerivAt_const (o+A y) u))
    rw [paramRate,Function.comp_apply,Function.comp_apply,ge]
    exact DFunLike.congr_fun (d.congr_of_eventuallyEq hy).fderiv v
  refine ⟨(T.contDiff.contDiffAt.comp x ((ds _ m).comp x sg.contDiffAt)).congr_of_eventuallyEq e,?_⟩
  intro l hs hl
  rw [(jet_germ l e).self_of_nhds,jet_linear l T ((ds _ m).comp x sg.contDiffAt)]
  have hL (w) (hw : ‖w‖ ≤ 1) : ‖L w‖ ≤ 1 := by
    simp [L,Prod.norm_def,ha w hw]
  have a : ‖(v,(0:E))‖ ≤ 1 := by simp [Prod.norm_def,hv]
  exact ((jetList l (fderiv ℝ F ∘ g) x).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) a).trans (bd _ L hL x m l hs hl))



open PoleFrame

abbrev ShellInput := Labels × (ℝ × ℝ) × C2

def shellGramRow (b : Tip) (i : Fin 3) (x : ShellInput) : Period :=
  gramInner ((x.2.1.1,x.1),(x.1 b,x.2.1.2 * radiusSq x.2.2)) i

theorem shellGramRow_smooth (b : Tip) (i : Fin 3) (x : ShellInput)
    (a : Regular (x.2.1.1,x.1)) (h : 0 < magnitude (x.1 b)) :
    ContDiffAt ℝ ∞ (shellGramRow b i) x := by
  have ev : ContDiff ℝ ∞ (fun y : ShellInput => y.1 b) :=
    (contDiff_apply ℝ Period b).comp contDiff_fst
  by_cases hz : x.2.2.2 = 0
  · have st : Continuous (fun y : ShellInput => y.2.1.2 * radiusSq y.2.2) :=
      continuous_snd.fst.snd.mul (radiusSq_continuous.comp continuous_snd.snd)
    have rt : Continuous (fun y : ShellInput => shellRatio (y.1 b)) :=
      ((mag_cont.comp ev.continuous).div_const Real.pi).sqrt.sqrt.sqrt
    have lt : x.2.1.2 * radiusSq x.2.2 < shellRatio (x.1 b) := by
      simpa [radiusSq,hz] using (ratio_pos h).2
    apply (contDiffAt_const (c:=(0:Period))).congr_of_eventuallyEq
    filter_upwards [st.continuousAt.eventually_lt rt.continuousAt lt,
      (mag_cont.comp ev.continuous).continuousAt.eventually (lt_mem_nhds h)] with y hy hp
    simp [shellGramRow,gramInner,shellMatrix_off (w:=y.1 b) (z:=y.2.1.2 * radiusSq y.2.2)
      hp (Or.inl hy)]
    rfl
  let g : ShellInput → GramInput := fun y =>
    ((y.2.1.1,y.1),(y.1 b,y.2.1.2 * radiusSq y.2.2))
  have sg : ContDiffAt ℝ ∞ g x :=
    (contDiffAt_snd.fst.fst.prodMk contDiffAt_fst).prodMk
      (ev.contDiffAt.prodMk (contDiffAt_snd.fst.snd.mul
        ((radiusSq_smoothAt hz).comp x contDiffAt_snd.snd)))
  exact (contDiffAt_pi.mp ((gram_profiles_smooth (x:=g x) a h).2.comp x sg)) i


def shellGramSet (b : Tip) (c C r : ℝ) : Set ShellInput :=
  (closedBall (0:Labels) C ∩ (fun q : Labels => q b) ⁻¹' annulus c C) ×ˢ
    ((Icc (-r) r ×ˢ Icc 0 (shellCeiling C)) ×ˢ closedBall (0:C2) 2)

theorem shellGramSet_compact (b : Tip) (c C r : ℝ) : IsCompact (shellGramSet b c C r) :=
  ((isCompact_closedBall _ _).inter_right
    ((compact_annulus _ _).isClosed.preimage (continuous_apply b))).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))

theorem shellGramRow_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ b i,
      ∀ (p u v : Labels) (o : (ℝ × ℝ) × C2) (A : C2 →L[ℝ] (ℝ × ℝ) × C2),
      ‖v‖ ≤ 1 → (∀ w, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1) →
      ∀ x, (p+u,o+A x) ∈ shellGramSet b c C r → ∀ (X : Labels → C2 → Period),
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = shellGramRow b i (p+w,o+A y)) →
      ContDiffAt ℝ ∞ (paramRate X u v) x ∧ ∀ l, Short l → l.length ≤ n → ‖jetList l (paramRate X u v) x‖ ≤ G := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  refine ⟨r,rp,?_⟩
  intro n
  have h (j : Tip × Fin 3) := compact_vector_rate (shellGramSet_compact j.1 c C r)
    (F:=shellGramRow j.1 j.2) (fun x hx => shellGramRow_smooth _ _ _
      (reg _ (abs_le.mpr hx.2.1.1) _ (mem_closedBall_zero_iff.mp hx.1.1))
      (hc.trans_le (show magnitude (x.1 j.1) ∈ Icc c C from hx.1.2).1)) n
  obtain ⟨G,gp,est⟩ := finite_uniform_rate h
  refine ⟨G,gp,?_⟩
  intro b i p u v o A hv ha x hx X eq
  obtain ⟨B,ble,bd⟩ := est (b,i)
  obtain ⟨sm,z⟩ := bd p u v o A hv ha x hx X eq
  exact ⟨sm,fun l hs hl => (z l hs hl).trans ble⟩

end Ricci5.Kummer.Forms.IndependentMarking
