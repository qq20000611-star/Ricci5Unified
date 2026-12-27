import Ricci5.KummerOuterResponse

/-! # An exterior limit strictly before the last time determines the terminal coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

open A6.Time
variable {A : E ≃L[ℝ] E} {S : Set E} {l : ℝ}

def Early (B : Cover) (T : ℝ) (F G : Field) :=
  ∀ᶠ u in 𝓝[<] T, ∃ M, Border B u M F ∧ ForcedOn B u F G

def TipLimit (A : E ≃L[ℝ] E) (a T c M : ℝ) (F : Field) :=
  ∀ᶠ x in 𝓝 (event A a), off x ≠ 0 → ∀ᶠ t in 𝓝[<] T,
    |F (t,x)| ≤ M * (Real.sqrt (T-t) + ‖x-event A a‖)^(c+1) / ‖off x‖

theorem Early.exact (q : Early B T F (pulse l r G)) (w : Wave S G)
    (p : (B.Λ : Set E) ⊆ S) (e : Ramp 0 T l r)
    (u : z.1 ∈ Ico 0 T) (d : 0 < B.radius.ρ z.2) : F z = ramped l r G z := by
  obtain ⟨t,⟨M,h,k⟩,_,v⟩ := (q.and ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (max_lt u.2 e.hi)))))).exists
  have a : max z.1 r < t := v
  exact response h w p ⟨e.lo,e.gap,(lt_of_le_of_lt (le_max_right _ _) a)⟩ k
    ⟨u.1,le_trans (le_max_left _ _) a.le⟩ d

theorem TipLimit.recover (h : Aligned A) (q : Early B T F (pulse l r G)) (w : Wave S G)
    (p : (B.Λ : Set E) ⊆ S) (e : Ramp 0 T l r) (d : TipLimit A a T c M F) :
    TerminalBound A a c M (fun x => G (T,x)) := by
  have k : ∀ᶠ x in 𝓝 (event A a), ‖normalPart x‖ < B.ι := by
    have j : Continuous (fun x => ‖off x‖) := by fun_prop
    simp_rw [← off_norm]
    exact j.continuousAt.eventually (gt_mem_nhds (by simpa [aligned_event h] using B.injective))
  filter_upwards [d,k] with x t g
  intro b
  have f : 0 < B.radius.ρ x := by rw [B.chart x g.le,← off_norm]; exact norm_pos_iff.mpr b
  have a₀ : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have j := (w.smooth.continuous.continuousAt.tendsto.comp (a₀.prodMk_nhds
    (tendsto_const_nhds (x:=x)))).abs
  have v := (((((a₀.const_sub T).sqrt.add_const ‖x-event A a‖).rpow_const (p:=c+1)
    (Or.inl (by simpa [sub_eq_zero] using (show x ≠ event A a by rintro rfl; exact b (aligned_event h a))))).const_mul M).div_const ‖off x‖)
  simp only [sub_self,Real.sqrt_zero,zero_add] at v
  apply le_of_tendsto_of_tendsto j v
  filter_upwards [t b,Ioo_mem_nhdsLT e.hi] with u y m
  have v₀ : (u,x).1 ∈ Ico 0 T := ⟨(e.lo.trans (e.gap.trans m.1)).le,m.2⟩
  rw [q.exact w p e v₀ f,ramped,e.last m.1.le,one_mul] at y
  exact y

end Ricci5.Outer
