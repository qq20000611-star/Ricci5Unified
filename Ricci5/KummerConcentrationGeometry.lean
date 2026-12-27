import Ricci5.KummerCoreArithmetic
import Ricci5.KummerMarkedSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exhaustion of the possible positions of a moving point as the Kummer cap
collapses. A lift to the compact torus suffices even for points on a bolt. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight

theorem exterior_of_regular_limit {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {p : FlatQuotient}
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0)) (hp : p∈regular)
    (h : Tendsto (fun n => blowdown (y n)) atTop (𝓝 p)) : ∀ᶠ n in atTop, y n∈exterior (P n).S := by
  have sizes : Tendsto (fun n => 2*(P n).S) atTop (𝓝 0) := by simpa using hS.const_mul 2
  have small (b : Tip) : ∀ᶠ n in atTop, 2*(P n).S<denominator b (blowdown (y n)) := by
    have nn : 0≤denominator b p := by induction p using Quotient.inductionOn with | _ t => exact denomAt_nonneg _
    exact sizes.eventually_lt ((continuous_denominator b).continuousAt.tendsto.comp h)
      (lt_of_le_of_ne nn (Ne.symm ((regular_iff _).mp hp b)))
  filter_upwards [eventually_all.mpr small] with n hn
  exact fun b hb => (not_le_of_gt (hn b)) hb.2

/-- The choices of tip and affine side are constant on the selected subsequence. -/
theorem classify_sites {P : ℕ → BackgroundScale} (y : ℕ → Resolved)
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hsep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (FlatMarks (P ∘ φ) (y ∘ φ) ∨ CapMarks (P ∘ φ) (y ∘ φ) ∨ ConeMarks (P ∘ φ) (y ∘ φ)) := by
  classical
  choose t lift using fun n => Quotient.exists_rep (blowdown (y n))
  obtain ⟨p,_,ψ,hψ,hp⟩:=isCompact_univ.tendsto_subseq (fun n => mem_univ (t n))
  have qcont : Continuous quotientPoint := continuous_quotient_mk'
  have hq : Tendsto (fun n => blowdown (y (ψ n))) atTop (𝓝 (quotientPoint p)) :=
    ((qcont.tendsto p).comp hp).congr (fun n => lift (ψ n))
  by_cases reg : p∈range halfPeriod
  · obtain ⟨b,rfl⟩:=reg
    have hr : ∀ᶠ n in atTop, radius b (blowdown (y (ψ n)))<gateRadius := by
      apply (((continuous_radius b).tendsto _).comp hq).eventually_lt_const
      rw [show quotientPoint (halfPeriod b)=tipPoint b from rfl,radius_tip]
      core_bound
    have hd : Tendsto (fun n => denominator b (blowdown (y (ψ n)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,show denominator b (quotientPoint (halfPeriod b))=0 from (denominator_zero_iff _ _).mpr rfl]
        using ((continuous_denominator b).tendsto _).comp hq
    by_cases hc : ∃ L : ℝ, ∃ᶠ n in atTop, denominator b (blowdown (y (ψ n)))≤(P (ψ n)).a^2*L
    · obtain ⟨L,hL⟩:=hc
      obtain ⟨φ,hm,H⟩:=compact_cap_centers (P:=P ∘ ψ) (y:=y ∘ ψ) b hr
        (hd.eventually_lt_const (by core_bound)) (hsep.comp hψ.tendsto_atTop) hL
      exact ⟨ψ ∘ φ,hψ.comp hm,Or.inr (Or.inl H)⟩
    · have hinf : Tendsto (fun n => denominator b (blowdown (y (ψ n)))/(P (ψ n)).a^2) atTop atTop := by
        apply tendsto_atTop.2
        intro L
        filter_upwards [not_frequently.mp (fun h => hc ⟨L,h⟩)] with n hn
        exact (le_div_iff₀ (sq_pos_of_pos (P (ψ n)).ha)).mpr (by simpa [mul_comm] using (lt_of_not_ge hn).le)
      obtain ⟨φ,hm,H⟩:=intermediate_centers (P:=P ∘ ψ) (y:=y ∘ ψ) b hr hd hinf
      exact ⟨ψ ∘ φ,hψ.comp hm,Or.inr (Or.inr H)⟩
  · have hreg:=regular_of_not_half reg
    have ev:=exterior_of_regular_limit (P:=P ∘ ψ) (y:=y ∘ ψ) (hS.comp hψ.tendsto_atTop) hreg hq
    obtain ⟨φ,hm,hy⟩:=extraction_of_eventually_atTop ev
    refine ⟨ψ ∘ φ,hψ.comp hm,Or.inl ⟨t ∘ ψ ∘ φ,p,hp.comp hm.tendsto_atTop,reg,?_⟩⟩
    intro n
    have e : quotientPoint (t (ψ (φ n)))=blowdown (y (ψ (φ n))) := lift _
    exact ⟨e,e.symm ▸ exterior_regular (P _).hS (hy n),hy n⟩

end Ricci5.Kummer.Concentration
