import Ricci5.KummerMainCompact

/-! # Compact graph criterion and the full terminal jet space -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Limits
variable {p : Params} {b : Pattern} {ι : Type*} {L : Filter ι} {M : ℝ}

theorem criterion {A : Type*} [TopologicalSpace A] {D : Set A} {f : ι → A} {y : A}
    (c : IsCompact D) (m : ∀ᶠ n in L, f n ∈ D)
    (g : ∀ K : Filter ι, K ≤ L → K.NeBot → ∀ x, Tendsto f K (𝓝 x) → x = y) :
    Tendsto f L (𝓝 y) := by
  apply c.tendsto_nhds_of_unique_mapClusterPt m
  intro x _ h
  exact g (comap f (𝓝 x) ⊓ L) inf_le_right (neBot_inf_comap_iff_map'.mpr h)
    x (tendsto_iff_comap.mpr inf_le_left)

theorem cube_mem (e : X p b) {M : ℝ} (k : ‖e‖ ≤ M) : e.raw ∈ Setup.cube M := by
  intro i _ u _
  apply abs_le.mp
  by_cases m : u ∈ p.strip
  · exact (e.global.sup i u m).trans k
  rw [e.off i u m,abs_zero]
  exact (norm_nonneg _).trans k

theorem initial [L.NeBot] {V : ι → Jet} {U : Jet} (t : Tendsto V L (𝓝 U))
    (a : ∀ᶠ n in L, Initial p b (V n)) : Initial p b U :=
  (modes_closed p b).mem_of_tendsto
    (tendsto_pi_nhds.mpr fun x => point t .v (p.t₀,x)) a

theorem recover [L.NeBot] {v : ι → X p b} {U : Jet}
    (t : Tendsto (fun n => (v n).raw) L (𝓝 U)) (h : ∀ᶠ n in L, ‖v n‖ ≤ M) :
    ∃ w : X p b, w.raw = U ∧ ‖w‖ ≤ M+M := by
  obtain ⟨n,hn⟩ := h.exists
  have m := (norm_nonneg _).trans hn
  have z : ∀ᶠ n in L, GlobalU p (v n).raw M := h.mono fun n e =>
    Full.mono (v n).global zero_lt_one e
  have gl : GlobalU p U M := full t z
  have cl := classical_limit t m (z.mono fun n g => ⟨g,(v n).deriv⟩)
  have k : periodic p (U .v) := fun y i x =>
    tendsto_nhds_unique_of_eventuallyEq (point t _ (y,x+2*Real.pi)) (point t _ (y,x))
      (Eventually.of_forall fun n => (v n).circ y i x)
  have e : b.Sym p (U .v) := fun j u i =>
    tendsto_nhds_unique_of_eventuallyEq (point t _ (flip u)) (point t _ u)
      (Eventually.of_forall fun n => (v n).sym j u i)
  have nr : BothU p b U p.w M := fun c a _ i =>
    full t (h.mono fun n g => ((v n).near.mono g) c a i)
  have r : Regular p b U p.w := ⟨⟨cl,k,gl.cont m cl _⟩,e,⟨M,m,gl⟩,M,m,nr⟩
  refine ⟨r.pack,?_,r.norm_le gl m nr m⟩
  funext i u
  by_cases j : u ∈ p.strip
  · exact (r.read i j).symm
  rw [r.pack.off i u j]
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (point t i u)
    (Eventually.of_forall fun n => ((v n).off i u j).symm)

theorem from_open {f g : Fn} (cf : ContinuousOn f p.strip) (cg : ContinuousOn g p.strip)
    (e : ∀ u ∈ p.strip, u.1 < p.T → f u = g u) : EqOn f g p.strip := by
  rintro ⟨t,x⟩ h
  rcases (show t ≤ p.T from h.2).eq_or_lt with rfl|a
  · have v : Tendsto (fun y : ℝ => (y,x)) (𝓝[<] p.T) (𝓝[p.strip] (p.T,x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
      filter_upwards [Ico_mem_nhdsLT p.span] with y i using ⟨i.1,i.2.le⟩
    refine tendsto_nhds_unique_of_eventuallyEq ((cf _ h).tendsto.comp v) ((cg _ h).tendsto.comp v) ?_
    filter_upwards [Ico_mem_nhdsLT p.span] with y i using e (y,x) ⟨i.1,i.2.le⟩ i.2
  exact e _ h a

end Limits

end Ricci5.Kummer.Main
