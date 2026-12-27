import Ricci5.KummerBallSubsequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A prescribed pointwise limit identifies the limits of all jets in
the interior. Uniform convergence on a smaller closed ball then holds
along the original filter, including along the full sequence. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.ChartCompactness

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω K : Set X}

theorem OpenC2Limit.of_eqOn {u : ℕ → X → V} {v w : X → V}
    (h : OpenC2Limit Ω u w) (ho : IsOpen Ω) (eq : EqOn v w Ω) : OpenC2Limit Ω u v := by
  have e (x : Ω) : v =ᶠ[𝓝 (x : X)] w := eq.eventuallyEq_of_mem (ho.mem_nhds x.property)
  refine ⟨fun x hx => (h.reg x hx).congr_of_eventuallyEq (e ⟨x,hx⟩),?_,?_,?_⟩
  · rw [show (fun x : Ω => v x) = fun x : Ω => w x from funext fun x => (e x).self_of_nhds]
    exact h.value
  · rw [show (fun x : Ω => fderiv ℝ v x) = fun x : Ω => fderiv ℝ w x from
      funext fun x => (e x).fderiv_eq]
    exact h.first
  · rw [show (fun x : Ω => fderiv ℝ (fderiv ℝ v) x) = fun x : Ω => fderiv ℝ (fderiv ℝ w) x from
      funext fun x => (e x).fderiv.fderiv_eq]
    exact h.second

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
theorem ConvergesAround.uniformOn [LocallyCompactSpace X] {u : ℕ → X → V} {v : X → V}
    (h : ConvergesAround (fun n (x : Ω) => u n x) (fun x => v x))
    (ho : IsOpen Ω) (hK : IsCompact K) (sub : K ⊆ Ω) : TendstoUniformlyOn u v atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr h.locallyUniform) K sub hK

end Ricci5.Kummer.ChartCompactness

namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness

variable {o : E} {R r α B : ℝ} {u : ℕ → E → E} {v : E → E} {l : Filter ℕ}

/-- If an eventual test failed, restrict the filter to the failing
indices and use local compactness there. All members of the sequence
used for extraction have to fail the test, including the early ones. -/
theorem OnBall.eventually_of_open_c2_limit (hl : l ≤ atTop) (hR : 0 < R) (ha : 0 < α)
    (h : ∀ n, OnBall (u n) o R α B)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) l (𝓝 (v x)))
    (P : (E → E) → Prop)
    (pass : ∀ z : ℕ → E → E, OpenC2Limit (ball o R) z v → ∀ᶠ n in atTop, P (z n)) :
    ∀ᶠ n in l, P (u n) := by
  classical
  by_contra hn
  have freq := not_eventually.mp hn
  let k := l ⊓ 𝓟 {n | ¬ P (u n)}
  have : k.NeBot := frequently_iff_neBot.mp freq
  have bad : ∀ᶠ n in k, ¬ P (u n) :=
    (show ∀ᶠ n in 𝓟 {n | ¬ P (u n)}, ¬ P (u n) from eventually_principal.mpr fun _ hn => hn).filter_mono
      inf_le_right
  obtain ⟨j,hj⟩ := bad.exists
  let w (n : ℕ) := if ¬ P (u n) then u n else u j
  have fail (n : ℕ) : ¬ P (w n) := by unfold w; split <;> assumption
  have b (n : ℕ) : OnBall (w n) o R α B := by unfold w; split <;> apply h
  have point (x) (hx : x ∈ ball o R) : Tendsto (fun n => w n x) k (𝓝 (v x)) := by
    apply ((lim x hx).mono_left (show k ≤ l from inf_le_left)).congr'
    filter_upwards [bad] with n bn
    simp only [w,ite_eq_left bn]
  obtain ⟨φ,_,hp⟩ := OnBall.pointwise_subseq (l:=k) (inf_le_left.trans hl) ha b point
  obtain ⟨ψ,f,hm,hc,_⟩ := OnBall.extract (u:=w ∘ φ) hR ha (fun n => b (φ n))
  have eq : EqOn v f (ball o R) := fun x hx =>
    tendsto_nhds_unique ((hp x hx).comp hm.tendsto_atTop) (hc.value.pointwise ⟨x,hx⟩)
  obtain ⟨n,hn'⟩ := (pass _ (hc.of_eqOn isOpen_ball eq)).exists
  exact fail (φ (ψ n)) hn'

theorem OnBall.tendsto_c2_filter (hl : l ≤ atTop) (ha : 0 < α)
    (h : ∀ n, OnBall (u n) o R α B)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) l (𝓝 (v x))) (hr : r < R) :
    TendstoUniformlyOn u v l (closedBall o r) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) l (closedBall o r) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (u n))) (fderiv ℝ (fderiv ℝ v)) l
      (closedBall o r) := by
  rcases lt_or_ge r 0 with neg | nn
  · simp [closedBall_eq_empty.mpr neg,TendstoUniformlyOn]
  have K := isCompact_closedBall o r
  have sub : closedBall o r ⊆ ball o R := closedBall_subset_ball hr
  have pass := OnBall.eventually_of_open_c2_limit hl (nn.trans_lt hr) ha h lim
  refine ⟨?_,?_,?_⟩
  · intro ε he
    apply pass (fun w => ∀ x ∈ closedBall o r, (v x,w x) ∈ ε)
    intro z hc
    exact hc.value.uniformOn isOpen_ball K sub ε he
  · intro ε he
    apply pass (fun w => ∀ x ∈ closedBall o r, (fderiv ℝ v x,fderiv ℝ w x) ∈ ε)
    intro z hc
    exact hc.first.uniformOn (u:=fun n => fderiv ℝ (z n)) isOpen_ball K sub ε he
  · intro ε he
    apply pass (fun w => ∀ x ∈ closedBall o r,
      (fderiv ℝ (fderiv ℝ v) x,fderiv ℝ (fderiv ℝ w) x) ∈ ε)
    intro z hc
    exact hc.second.uniformOn (u:=fun n => fderiv ℝ (fderiv ℝ (z n))) isOpen_ball K sub ε he

theorem OnBall.tendsto_c2 (ha : 0 < α) (h : ∀ n, OnBall (u n) o R α B)
    (lim : ∀ x ∈ ball o R, Tendsto (fun n => u n x) atTop (𝓝 (v x))) (hr : r < R) :
    TendstoUniformlyOn u v atTop (closedBall o r) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop (closedBall o r) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (u n))) (fderiv ℝ (fderiv ℝ v)) atTop
      (closedBall o r) :=
  OnBall.tendsto_c2_filter le_rfl ha h lim hr

end Ricci5.Kummer.Schauder.SecondOrder
