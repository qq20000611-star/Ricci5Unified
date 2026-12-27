import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShellWeight
import Ricci5.KummerCapWeightLimit
import Ricci5.KummerConeHodgeKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weight transfer and vanishing on the punctured Euclidean double
cover, with the lift of the same geometric one-form in either cap chart. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Annular

private theorem encode_change {z : C2} (h₀ : z.1≠0) (h₁ : z.2≠0) :
    affineChange (encodeFlat true z)=encodeFlat false z := by
  apply Prod.ext <;> simp [affineChange,encodeFlat,lead,other]; field_simp

theorem lift_independent (u : OneForm) (b : Tip) {p : C2} (h₀ : p.1≠0) (h₁ : p.2≠0)
    (hi : encodeFlat true p∈affineDomain) : inLift u b true p=inLift u b false p := by
  let f : affineDomain := ⟨_,hi⟩
  have hp : (encodeFlat true p).1≠0 := div_ne_zero h₀ h₁
  have h := cap_representative_change u b f hp
  change representative u (.cap b true) (encodeFlat true p)=
    (HodgeOverlap.transition (encodeFlat true p)).dual (representative u (.cap b false) (affineChange (encodeFlat true p))) at h
  rw [encode_change h₀ h₁] at h
  have germ : affineChange ∘ encodeFlat true =ᶠ[𝓝 p] encodeFlat false := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds h₀,
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds h₁] with z hz hz'
    exact encode_change hz hz'
  have de := germ.fderiv_eq (𝕜:=ℂ)
  have enc : DifferentiableAt ℂ (encodeFlat true) p := by
    change DifferentiableAt ℂ (fun z : C2 => (z.1/z.2,z.2^2)) p
    fun_prop (disch := exact h₁)
  rw [fderiv_comp _ (HodgeOverlap.change_hasDeriv hp).differentiableAt enc,
    ←HodgeOverlap.tangent_eq hp] at de
  have pair (v : C2) : covPair (inLift u b true p) v=covPair (inLift u b false p) v := by
    simp only [inLift,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply,h,Frame.pair]
    exact congrArg (covPair (representative u (.cap b false) (encodeFlat false p)))
      (congrArg (fun T : C2 →L[ℂ] C2 => T v) de)
  exact Prod.ext (by simpa [covPair] using pair (1,0)) (by simpa [covPair] using pair (0,1))

theorem shell_limit_weight {P : ℕ → BackgroundScale} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ n,0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0)) {δ M : ℝ}
    {u : ℕ → OneForm} (hb : ∀ n, Bounded (P n) δ M (u n)) {b : ℕ → Tip} {side : Bool}
    {z v : C2} (hl : lead side z≠0)
    (hv : Tendsto (fun n => coneNormal (r n) δ (u n) (b n) side z) atTop (𝓝 v)) :
    flatNorm v≤M*(flatNorm z)^δ := by
  have hz : 0<flatNorm z := by
    apply flatNorm_positive
    intro he; subst z; cases side <;> exact hl rfl
  let t (n : ℕ):=((P n).a/r n)^4
  let s (n : ℕ):=(r n)^2/(P n).S
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using ha.pow 4
  have ht' (n) : 0≤t n := by dsimp [t]; positivity
  have hs (n) : 0≤s n := div_nonneg (sq_nonneg _) (P n).hS.le
  have rad : Tendsto (fun n => (r n)^2*flatNorm z) atTop (𝓝 0) := by simpa using (hr.pow 2).mul_const (flatNorm z)
  have bound : ∀ᶠ n in atTop, normalizedConeDual (t n) (s n) z (coneNormal (r n) δ (u n) (b n) side z)≤
      M*(t n+(flatNorm z)^2)^(δ/2) := by
    filter_upwards [rad.eventually_lt_const core_sq_pos] with n hn
    obtain ⟨f,hf,_⟩:=kummer_energy (P n) (b n) side (hpos n) hl hn
    have hl' : lead side (r n • z)≠0 := by
      have e : lead side (r n • z)=r n • lead side z := by cases side <;> rfl
      rw [e]; exact smul_ne_zero (hpos n).ne' hl
    have eqn:=shell_mass (P n) δ (u n) (b n) side (hpos n) z f hf.symm hl' hz
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (ht' n) (sq_pos_of_pos hz)) _)).mp
      (eqn.le.trans (hb n _))
  have arg : Tendsto (fun n => t n+(flatNorm z)^2) atTop (𝓝 ((flatNorm z)^2)) := by simpa using ht.add_const ((flatNorm z)^2)
  have lim := (arg.rpow_const (Or.inl (sq_pos_of_pos hz).ne') (p:=δ/2)).const_mul M
  have pass:=le_of_tendsto_of_tendsto (dual_profile_limit ht ht' hs hz hv) lim bound
  simpa only [←Real.rpow_natCast_mul hz.le, Nat.cast_ofNat, show (2:ℝ)*(δ/2)=δ by ring] using pass

/-- Take the real part in the unscaled Euclidean coordinates on the cover. -/
def coneComponent (w : C2) : Fin 4 → ℝ := ![w.1.re,-w.1.im,w.2.re,-w.2.im]

theorem components_square (w : C2) : (∑ j, (coneComponent w j)^2)=flatNorm w := by
  simp [coneComponent,flatNorm,Complex.normSq_apply,Fin.sum_univ_four]; ring

theorem cone_real_eval (z v : C2) :
    (covPair z v).re=∑ j, coneComponent z j*(complexCoordinates.symm v) j := by
  simp [covPair,coneComponent,complexCoordinates,Hopf.pair,Complex.mul_re,Fin.sum_univ_four]; ring

theorem flat_mass (x : Hopf.Source) : flatNorm (complexCoordinates x)=Hopf.mass x := by
  change flatNorm (Hopf.first x,Hopf.second x)=Hopf.mass x
  simp [flatNorm,Hopf.first,Hopf.second,Hopf.mass,Complex.normSq_apply]; ring

theorem shell_limit_zero {P : ℕ → BackgroundScale} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hpos : ∀ n,0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0)) {δ M : ℝ}
    (hδ : -2<δ) (hδ' : δ<0) {u : ℕ → OneForm} (hb : ∀ n, Bounded (P n) δ M (u n))
    {b : ℕ → Tip} {w : C2 → C2}
    (hv : ∀ s z, lead s z≠0 → Tendsto (fun n => coneNormal (r n) δ (u n) (b n) s z) atTop (𝓝 (w z)))
    (hc : ∀ j x, x≠0 → ContDiffAt ℝ 2 (fun y => coneComponent (w (complexCoordinates y)) j) x)
    (he : ∀ x : Hopf.Source, x≠0 → FlatCone.rows
      (fun i j => LocalMetric.partialDeriv (fun y => coneComponent (w (complexCoordinates y)) j) i x)=0) :
    ∀ z : C2, z≠0 → w z=0 := by
  let f (j : Fin 4) (x : Hopf.Source):=coneComponent (w (complexCoordinates x)) j
  have hM : 0≤M := by
    let y:=chartParam (b 0) true ⟨(0,0),by change radiusSq (0,0)<coreRadius^2; unfold radiusSq; core_bound⟩
    exact (mass_nonneg (P 0) δ (u 0) y).trans (hb 0 y)
  have growth (j : Fin 4) (x : Hopf.Source) (hx : x≠0) : |f j x|≤Real.sqrt M*Hopf.mass x^(δ/2) := by
    have hm:=FlatCone.mass_pos hx
    let z:=complexCoordinates x
    have nz : z≠0 := by
      intro h
      have hz : flatNorm z=0 := by simp [h,flatNorm]
      exact hm.ne' ((flat_mass x).symm.trans hz)
    obtain ⟨s,hs⟩ : ∃ s : Bool, lead s z≠0 := by
      by_cases hz : z.1=0
      · exact ⟨true,fun h => nz (Prod.ext hz h)⟩
      · exact ⟨false,hz⟩
    have bound:=shell_limit_weight hr hpos ha hb hs (hv s z hs)
    change flatNorm (w z)≤M*(flatNorm (complexCoordinates x))^δ at bound
    rw [flat_mass] at bound
    have cj : (f j x)^2≤flatNorm (w z) := (Finset.single_le_sum (f:=fun k => (coneComponent (w z) k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (components_square _)
    have pw : (Hopf.mass x^(δ/2))^2=Hopf.mass x^δ := by
      rw [←Real.rpow_mul_natCast hm.le]; congr 1; push_cast; ring
    have sq : |f j x|^2≤(Real.sqrt M*Hopf.mass x^(δ/2))^2 := by
      rw [sq_abs,mul_pow,Real.sq_sqrt hM,pw]; exact cj.trans bound
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hm.le _))).mp sq
  have vanish:=FlatCone.weighted_cone_kernel_zero hδ hδ' hc he (fun j => ⟨Real.sqrt M,growth j⟩)
  intro z hz
  let x:=complexCoordinates.symm z
  have hx : x≠0 := by
    intro e; apply hz
    have h:=congrArg (fun y => complexCoordinates y) e
    have zero : complexCoordinates 0=(0:C2) := rfl
    simpa [x,zero] using h
  have c (j : Fin 4) : coneComponent (w z) j=0 := by
    simpa [x] using vanish j x hx
  have small : flatNorm (w z)=0 := by rw [←components_square]; simp [c]
  by_contra h
  exact (flatNorm_positive h).ne' small

end Ricci5.Kummer.FibreWeight
