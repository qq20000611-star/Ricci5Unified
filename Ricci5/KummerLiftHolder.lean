import Ricci5.KummerLocalHolderFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover Hölder control of cap components from a punctured flat
lift. The inverse branch passes through the prescribed lift, so no
condition on the opposite sheet is needed. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine

private theorem encode_inverse_branch {i : Bool} {z : C2} (hl : lead i z ≠ 0) :
    ∃ F : C2 → C2, F (encodeFlat i z) = z ∧ ContDiffAt ℂ ⊤ F (encodeFlat i z) ∧
      encodeFlat i ∘ F =ᶠ[𝓝 (encodeFlat i z)] id := by
  have onto := encode_surjective i hl
  have inj := (LinearMap.injective_iff_surjective
    (f:=(fderiv ℂ (encodeFlat i) z).toLinearMap)).mpr onto
  let A := (LinearEquiv.ofBijective (fderiv ℂ (encodeFlat i) z).toLinearMap
    ⟨inj,onto⟩).toContinuousLinearEquiv
  have sm := encode_analytic i hl
  have der : HasFDerivAt (encodeFlat i) (A : C2 →L[ℂ] C2) z :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  exact ⟨sm.localInverse der (by simp),sm.localInverse_apply_image der (by simp),
    sm.to_localInverse der (by simp),(sm.hasStrictFDerivAt' der (by simp)).eventually_right_inverse⟩

private theorem lift_inverse_eval (u : OneForm) (b : Tip) {i : Bool} {F : C2 → C2} {x : C2}
    (dom : x ∈ affineDomain) (hl : lead i (F x) ≠ 0) (sm : DifferentiableAt ℂ F x)
    (inv : encodeFlat i ∘ F =ᶠ[𝓝 x] id) (v : C2) :
    covPair (inLift u b i (F x)) (fderiv ℂ F x v) = covPair (representative u (.cap b i) x) v := by
  let q : affineDomain := ⟨x,dom⟩
  have hit : encodeFlat i (F x) = q.val := inv.self_of_nhds
  have d := inv.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp x ((encode_analytic i hl).differentiableAt (by simp)) sm,fderiv_id] at d
  have dv : fderiv ℂ (encodeFlat i) (F x) (fderiv ℂ F x v) = v :=
    congrArg (fun L : C2 →L[ℂ] C2 => L v) d
  rw [lift_eval u b i hit,dv]
  change _ = covPair (representative u (.cap b i) q.val) v
  rw [representative_at u (.cap b i) q,chart_eval]
  rfl

/-- The same inverse branch and neighbourhood work for a whole
family with a common Hölder bound in the lifted coordinates. -/
theorem lift_family_holder_recover {u : ℕ → OneForm} {b : Tip} {i : Bool} {z : C2} {α : ℝ}
    (ha : 0 ≤ α) (hb : α ≤ 1) (hl : lead i z ≠ 0) (dom : encodeFlat i z ∈ affineDomain)
    (h : UniformHolderNear α (fun n => inLift (u n) b i) z) :
    UniformHolderNear α (fun n => representative (u n) (.cap b i)) (encodeFlat i z) := by
  obtain ⟨F,hit,sm,inv⟩ := encode_inverse_branch hl
  have hF : ContDiffAt ℝ 1 F (encodeFlat i z) := (sm.restrict_scalars ℝ).of_le (by simp)
  rw [← hit] at h
  have lifted := h.precomp ha hF
  let ev (v : C2) (n : ℕ) (x : C2) := covPair (inLift (u n) b i (F x)) (fderiv ℂ F x v)
  have pair (v : C2) : UniformHolderNear α (ev v) (encodeFlat i z) := by
    have t : ContDiffAt ℝ 1 (fun x => fderiv ℂ F x v) (encodeFlat i z) :=
      (((sm.fderiv_right (m:=⊤) (by simp)).clm_apply (contDiffAt_const (c:=v))).restrict_scalars ℝ).of_le
        (by simp)
    exact (lifted.prod (UniformHolderNear.of_c1 ha hb t)).postcomp
      (φ:=fun p : C2 × C2 => covPair p.1 p.2) (by unfold covPair; fun_prop)
  have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  have nz : ∀ᶠ x in 𝓝 (encodeFlat i z), lead i (F x) ≠ 0 :=
    (lc.continuousAt.comp sm.continuousAt).eventually_ne (by simp [hit,hl])
  apply ((pair (1,0)).prod (pair (0,1))).congr
  filter_upwards [affineDomain_open.mem_nhds dom,nz,sm.eventually (by simp),
    eventually_eventually_nhds.mpr inv] with x hx hn hxF he n
  have diff : DifferentiableAt ℂ F x := hxF.differentiableAt (by simp)
  have e (v : C2) : ev v n x = covPair (representative (u n) (.cap b i) x) v :=
    lift_inverse_eval (u n) b hx hn diff he v
  change representative (u n) (.cap b i) x = (ev (1,0) n x,ev (0,1) n x)
  rw [e,e]
  simp [covPair]

theorem lift_holder_recover {u : OneForm} {b : Tip} {i : Bool} {z : C2} {α : ℝ}
    (ha : 0 < α) (hb : α < 1) (hl : lead i z ≠ 0) (dom : encodeFlat i z ∈ affineDomain)
    (h : UniformHolderNear α (fun _ => inLift u b i) z) :
    UniformHolderNear α (fun _ => representative u (.cap b i)) (encodeFlat i z) :=
  lift_family_holder_recover (u:=fun _ => u) ha.le hb.le hl dom h

end Ricci5.Kummer.RealGeometry.Localize
