import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-! Compactness on a fixed limit chart. A single subsequence works on
all compact subsets, for both the covector and its first derivative.
The norm at a moving, normalized basepoint survives on that subsequence. -/
noncomputable section
open Filter Set Topology Function
namespace Ricci5.Kummer.ChartCompactness

/-- With cap size a tending to zero and a ≤ r ≤ R, one subsequence has
exactly the alternatives used in the blow-up argument: exterior, cap, or
intermediate cone. The finite ratio in the cap alternative is at least one. -/
theorem scale_subsequence {a r : ℕ → ℝ} {R : ℝ} (ha : ∀ n, 0<a n) (har : ∀ n, a n≤r n)
    (hR : ∀ n, r n≤R) (h₀ : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ ρ : ℝ, 0<ρ ∧ Tendsto (r ∘ φ) atTop (𝓝 ρ) ∧
        Tendsto (fun n => a (φ n)/r (φ n)) atTop (𝓝 0)) ∨
       (Tendsto (r ∘ φ) atTop (𝓝 0) ∧
        ((∃ L : ℝ, 1≤L ∧ Tendsto (fun n => r (φ n)/a (φ n)) atTop (𝓝 L)) ∨
          Tendsto (fun n => r (φ n)/a (φ n)) atTop atTop))) := by
  have rpos (n : ℕ) := (ha n).trans_le (har n)
  let z (n : ℕ) := (r n,a n/r n)
  have hz (n : ℕ) : z n∈(Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 1) :=
    ⟨⟨(rpos n).le,hR n⟩,⟨(div_pos (ha n) (rpos n)).le,(div_le_one (rpos n)).mpr (har n)⟩⟩
  obtain ⟨p,hp,φ,hm,ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz
  have hr : Tendsto (r ∘ φ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp ht
  have hq : Tendsto (fun n => a (φ n)/r (φ n)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp ht
  refine ⟨φ,hm,?_⟩
  rcases eq_or_lt_of_le hp.1.1 with h|h
  · right
    refine ⟨h.symm ▸ hr,?_⟩
    rcases eq_or_lt_of_le hp.2.1 with he|he
    · right
      have hq' : Tendsto (fun n => a (φ n)/r (φ n)) atTop (𝓝[>] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨he.symm ▸ hq,Eventually.of_forall (fun n => div_pos (ha _) (rpos _))⟩
      simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hq'
    · left
      refine ⟨p.2⁻¹,(one_le_inv₀ he).mpr hp.2.2,?_⟩
      simpa only [inv_div] using hq.inv₀ he.ne'
  · left
    refine ⟨p.1,h,hr,?_⟩
    simpa only [Pi.div_def,Function.comp_def,zero_div] using (h₀.comp hm.tendsto_atTop).div hr h.ne'

section Holder
variable {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]

/-- Bounds on the tail of a sequence in each fixed chart neighborhood.
The starting index, radius, and constants may all depend on the point. -/
structure LocalHolderBounds (u : ℕ → C(X,V)) (α : ℝ) : Prop where
  bounded : ∀ x, ∃ (R : ℝ) (N : ℕ), ∀ n≥N, ‖u n x‖≤R
  holder : ∀ x, ∃ (r K : ℝ) (N : ℕ), 0<r ∧ ∀ n≥N, ∀ y, dist y x<r →
    dist (u n x) (u n y)≤K*(dist y x)^α

theorem LocalHolderBounds.pointBound {u : ℕ → C(X,V)} {α : ℝ} (h : LocalHolderBounds u α)
    (x : X) : ∃ R : ℝ, ∀ n, ‖u n x‖≤R := by
  obtain ⟨R,N,hn⟩ := h.bounded x
  refine ⟨max R (∑ j ∈ Finset.range N, ‖u j x‖),fun n => ?_⟩
  by_cases he : N≤n
  · exact (hn n he).trans (le_max_left _ _)
  · exact (Finset.single_le_sum (f:=fun j => ‖u j x‖) (fun j _ => norm_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge he))).trans (le_max_right _ _)

theorem LocalHolderBounds.equicont {u : ℕ → C(X,V)} {α : ℝ} (h : LocalHolderBounds u α) (ha : 0<α) :
    Equicontinuous (fun n x => u n x) := by
  intro x
  obtain ⟨r,K,N,hr,hK⟩ := h.holder x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hc : Continuous (fun y : X => K*(dist y x)^α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_id.dist continuous_const))
  have h₁ : ∀ᶠ y in 𝓝 x, K*(dist y x)^α<ε := hc.continuousAt.eventually_lt continuousAt_const
    (by simpa [Real.zero_rpow ha.ne'] using hε)
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, dist (u i x) (u i y)<ε := by
    apply eventually_all.mpr
    intro i
    apply (continuousAt_const.dist (u i).continuous.continuousAt).eventually_lt continuousAt_const
    simpa using hε
  filter_upwards [h₁,h₂,Metric.ball_mem_nhds x hr] with y hy hlow hdist n
  by_cases he : N≤n
  · exact (hK n he y hdist).trans_lt hy
  · exact hlow ⟨n,lt_of_not_ge he⟩

end Holder

section Charts
variable {X V : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
  [NormedAddCommGroup V] [ProperSpace V]

theorem extract (f : ℕ → C(X,V)) (he : Equicontinuous (fun n x => f n x))
    (hb : ∀ x, ∃ R : ℝ, ∀ n, ‖f n x‖≤R) :
    ∃ (g : C(X,V)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  letI : T2Space (UniformOnFun X V {K : Set X | IsCompact K}) := by
    apply UniformOnFun.t2Space_of_covering
    exact eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  let S := Set.range f
  let pick (s : S) : ℕ := s.property.choose
  have eqn (s : S) : f (pick s)=s.val := s.property.choose_spec
  have H : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F:=fun z : C(X,V) => z.toFun) (𝔖:={K : Set X | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      have e : (fun z : C(X,V) => z.toFun) ∘ ((↑) : S → C(X,V))=
          (fun n x => f n x) ∘ pick := funext fun s => by simp [eqn]
      rw [e]
      exact (he.comp pick).equicontinuousOn _
    · intro _ _ x _
      obtain ⟨R,hR⟩ := hb x
      refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_⟩
      rintro _ ⟨n,rfl⟩
      exact mem_closedBall_zero_iff.mpr (hR n)
  obtain ⟨g,_,φ,hφ,hg⟩ := H.tendsto_subseq (fun n => subset_closure (mem_range_self (f:=f) n))
  exact ⟨g,φ,hφ,hg⟩

omit [SigmaCompactSpace X] [ProperSpace V] in
/-- Compact-open convergence allows the marked point to move. -/
theorem marked_nonzero {u : ℕ → C(X,V)} {v : C(X,V)} {x : ℕ → X} {p : X}
    {s : ℕ → ℝ} {s₀ c : ℝ} (hu : Tendsto u atTop (𝓝 v)) (hx : Tendsto x atTop (𝓝 p))
    (hs : Tendsto s atTop (𝓝 s₀)) (hc : 0<c) (hn : ∀ᶠ n in atTop, c≤s n*‖u n (x n)‖) :
    v p≠0 := by
  have e : Tendsto (fun n => u n (x n)) atTop (𝓝 (v p)) :=
    continuous_eval.continuousAt.tendsto.comp (hu.prodMk_nhds hx)
  have h := ge_of_tendsto (hs.mul e.norm) hn
  rintro hv
  exact hc.not_ge (by simpa [hv] using h)

end Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Local uniform convergence on the entire real chart for both the
coefficients and their first derivatives, with identification of the derivative. -/
theorem extract_first_derivatives (u : ℕ → C(E,V)) (D : ℕ → C(E,E →L[ℝ] V))
    (hd : ∀ n x, HasFDerivAt (u n) (D n x) x)
    (eu : Equicontinuous (fun n x => u n x)) (eD : Equicontinuous (fun n x => D n x))
    (bu : ∀ x, ∃ R : ℝ, ∀ n, ‖u n x‖≤R) (bD : ∀ x, ∃ R : ℝ, ∀ n, ‖D n x‖≤R) :
    ∃ (v : C(E,V)) (d : C(E,E →L[ℝ] V)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 v) ∧ Tendsto (D ∘ φ) atTop (𝓝 d) ∧ ∀ x, HasFDerivAt v (d x) x := by
  obtain ⟨v,φ,hφ,hv⟩ := extract u eu bu
  obtain ⟨d,ψ,hψ,hd'⟩ := extract (D ∘ φ) (eD.comp φ) (fun x =>
    (bD x).imp fun R hR n => hR (φ n))
  refine ⟨v,d,φ ∘ ψ,hφ.comp hψ,hv.comp hψ.tendsto_atTop,hd',?_⟩
  have hU := hv.comp hψ.tendsto_atTop
  have hD := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hd'
  intro x
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (tendstoLocallyUniformlyOn_univ.mpr hD)
    (fun n z _ => hd (φ (ψ n)) z)
    (fun z _ => (continuous_eval_const z).continuousAt.tendsto.comp hU) (mem_univ x)

end Ricci5.Kummer.ChartCompactness
