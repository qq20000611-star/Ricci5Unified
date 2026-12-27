import Ricci5.EguchiHansonHodgeOverlap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single subsequence for the two affine charts of the complete cap.
The transition need hold only eventually at each fixed overlap point.
The limiting Hodge equation on the other chart follows from the nonlinear
overlap identity and continuity across its missing complex line. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.HodgeOverlap
open CanonicalForm ChartCompactness EHMaximum

/-- The coefficients are coefficients of ds and dk. -/
def Agree (u : Bool → C2 → C2) : Prop := ∀ p : C2, p.1≠0 → u true p=pull (u false) p

private theorem north_dense : Dense {p : C2 | p.1≠0} := by
  have h := (dense_compl_singleton (0:ℂ)).prod (dense_univ : Dense (univ : Set ℂ))
  simpa only [prod_univ,Set.preimage,mem_compl_iff,mem_singleton_iff] using h

theorem residual_continuous {a : ℝ} (ha : 0<a) {w : C2 → C2}
    (hd : Continuous (fderiv ℝ w)) : Continuous (residual a ha w) := by
  have hH : Continuous (fun p : C2 => fun i b => (inverse a ha i b).val p) :=
    continuous_pi fun i => continuous_pi fun b => (Wirtinger.smooth (inverse a ha i b)).continuous
  let H := fun p : C2 => fun i b => (inverse a ha i b).val p
  change Continuous ((fun z : (Fin 2 → Fin 2 → ℂ) × (C2 →L[ℝ] C2) => hodgeRows z.1 z.2) ∘
    (fun p => (H p,fderiv ℝ w p)))
  exact Continuous.comp hodgeRows_continuous (Continuous.prodMk hH hd)

theorem both_rows_zero {a : ℝ} (ha : 0<a) {u : Bool → C2 → C2} (hag : Agree u)
    (hu : Differentiable ℝ (u false)) (hd : Continuous (fderiv ℝ (u true)))
    (hn : ∀ p, residual a ha (u false) p=0) : ∀ i p, residual a ha (u i) p=0 := by
  intro i
  cases i
  · exact hn
  · let O : Set C2 := {p | p.1≠0}
    have ho : IsOpen O := isOpen_ne_fun continuous_fst continuous_const
    have he : EqOn (residual a ha (u true)) (fun _ => 0) O := by
      intro p hp
      have hloc : u true =ᶠ[𝓝 p] pull (u false) := by
        filter_upwards [ho.mem_nhds hp] with q hq
        exact hag q hq
      have h := residual_change ha hp (hu (affineChange p))
      rw [hn] at h
      change hodgeRows _ (fderiv ℝ (u true) p)=0
      rw [hloc.fderiv_eq (𝕜:=ℝ)]
      simpa only [residual,Prod.zero_eq_mk,neg_zero] using h
    exact fun p => he.closure (residual_continuous ha hd) continuous_const (north_dense p)

private theorem extract_pair (u : Bool → ℕ → C(C2,C2)) (D : Bool → ℕ → C(C2,C2 →L[ℝ] C2))
    (hd : ∀ i n x, HasFDerivAt (u i n) (D i n x) x)
    {α : ℝ} (hα : 0<α) (bu : ∀ i, LocalHolderBounds (u i) α) (bD : ∀ i, LocalHolderBounds (D i) α) :
    ∃ (v : Bool → C(C2,C2)) (d : Bool → C(C2,C2 →L[ℝ] C2)) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (u i ∘ φ) atTop (𝓝 (v i)) ∧ Tendsto (D i ∘ φ) atTop (𝓝 (d i)) ∧
        ∀ x, HasFDerivAt (v i) (d i x) x := by
  obtain ⟨v₀,d₀,φ,hφ,hv₀,hd₀,he₀⟩ := extract_first_derivatives (u false) (D false) (hd false)
    ((bu false).equicont hα) ((bD false).equicont hα) (bu false).pointBound (bD false).pointBound
  obtain ⟨v₁,d₁,ψ,hψ,hv₁,hd₁,he₁⟩ := extract_first_derivatives (u true ∘ φ) (D true ∘ φ)
    (fun n => hd true (φ n)) (((bu true).equicont hα).comp φ) (((bD true).equicont hα).comp φ)
    (fun x => ((bu true).pointBound x).imp fun M hm n => hm (φ n))
    (fun x => ((bD true).pointBound x).imp fun M hm n => hm (φ n))
  refine ⟨(fun i => if i then v₁ else v₀),(fun i => if i then d₁ else d₀),φ ∘ ψ,hφ.comp hψ,?_⟩
  intro i
  cases i
  · exact ⟨hv₀.comp hψ.tendsto_atTop,hd₀.comp hψ.tendsto_atTop,he₀⟩
  · exact ⟨hv₁,hd₁,he₁⟩

/-- A nonzero compatible C¹ solution on the complete two-chart model. The
bounds are local in each chart. The matrices and vanishing residuals need
to be checked on one chart only. -/
theorem extract_two_chart (a : ℝ) (ha : 0<a) (u : Bool → ℕ → C(C2,C2)) (D : Bool → ℕ → C(C2,C2 →L[ℝ] C2))
    (hd : ∀ i n x, HasFDerivAt (u i n) (D i n x) x)
    {α : ℝ} (hα : 0<α) (bu : ∀ i, LocalHolderBounds (u i) α) (bD : ∀ i, LocalHolderBounds (D i) α)
    (hag : ∀ p : C2, p.1≠0 → ∀ᶠ n in atTop, u true n p=pull (u false n) p)
    {A : ℕ → C2 → Fin 2 → Fin 2 → ℂ}
    (hA : ∀ p, Tendsto (fun n => A n p) atTop (𝓝 (fun i b => (inverse a ha i b).val p)))
    (hr : ∀ p, Tendsto (fun n => hodgeRows (A n p) (D false n p)) atTop (𝓝 0))
    (side : Bool) {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p))
    {c : ℝ} (hc : 0<c) (hn : ∀ᶠ n in atTop, c≤‖u side n (x n)‖) :
    ∃ (v : Bool → C(C2,C2)) (d : Bool → C(C2,C2 →L[ℝ] C2)) (φ : ℕ → ℕ), StrictMono φ ∧
      v side p≠0 ∧ Agree (fun i => v i) ∧ ∀ i, Tendsto (u i ∘ φ) atTop (𝓝 (v i)) ∧
        Tendsto (D i ∘ φ) atTop (𝓝 (d i)) ∧ ∀ z, HasFDerivAt (v i) (d i z) z ∧ residual a ha (v i) z=0 := by
  obtain ⟨v,d,φ,hφ,h⟩ := extract_pair u D hd hα bu bD
  have ht := hφ.tendsto_atTop
  have values (i : Bool) (z : C2) : Tendsto (fun n => u i (φ n) z) atTop (𝓝 (v i z)) :=
    (continuous_eval_const z).continuousAt.tendsto.comp (h i).1
  have agree : Agree (fun i => v i) := by
    intro q hq
    have hloc := ((transition q).dual.continuous.continuousAt.tendsto).comp (values false (affineChange q))
    have heq : (fun n => pull (u false (φ n)) q) =ᶠ[atTop] (fun n => u true (φ n) q) := by
      filter_upwards [ht.eventually (hag q hq)] with n hn'
      exact hn'.symm
    exact tendsto_nhds_unique (values true q) (hloc.congr' heq)
  have hder (i : Bool) : fderiv ℝ (v i)=d i := fderiv_eq (h i).2.2
  have first (z : C2) : residual a ha (v false) z=0 := by
    have H := hodgeRows_limit ((hA z).comp ht)
      ((continuous_eval_const z).continuousAt.tendsto.comp (h false).2.1) ((hr z).comp ht)
    simpa only [residual,hder] using H
  have both := both_rows_zero ha agree (fun z => ((h false).2.2 z).differentiableAt)
    (by rw [hder]; exact (d true).continuous) first
  have nz := marked_nonzero (u:=u side ∘ φ) (x:=x ∘ φ) (s:=fun _ => (1:ℝ)) (s₀:=1) (h side).1
    (hx.comp ht) tendsto_const_nhds hc (by simpa only [one_mul,Function.comp_apply] using ht.eventually hn)
  exact ⟨v,d,φ,hφ,nz,agree,fun i => ⟨(h i).1,(h i).2.1,fun z => ⟨(h i).2.2 z,both i z⟩⟩⟩

end Ricci5.Kummer.HodgeOverlap
