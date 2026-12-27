import Ricci5.KummerMainJetLimit

/-! # Compactness and convexity in the topology of the physical jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Limits
variable {ι : Type*} {L : Filter ι} [L.NeBot] {V : ι → Jet} {U W : Jet}

theorem Entry.limit (t : Tendsto V L (𝓝 U)) (h : ∀ᶠ n in L, s.Entry l (V n)) : s.Entry l U := by
  refine ⟨?_,classical_limit t (s.budget_nn l) (h.mono fun _ b => ⟨b.global,b.deriv⟩),
    ?_,?_,full t (h.mono fun _ b => b.global),fun u k => full t (h.mono fun _ b => b.boxes u k)⟩
  · intro u hu i
    exact tendsto_nhds_unique_of_eventuallyEq (point t i u) tendsto_const_nhds
      (h.mono fun _ b => b.off u hu i)
  · intro v hv x
    exact tendsto_nhds_unique_of_eventuallyEq (point t _ (v,x+2*Real.pi)) (point t _ (v,x))
      (h.mono fun _ b => b.circ v hv x)
  · intro u hu
    exact tendsto_nhds_unique_of_eventuallyEq (point t _ (flip u)) (point t _ u)
      (h.mono fun _ b => b.even u hu)

theorem Entry.line (f : s.Entry l U) (g : s.Entry l W) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (q : a+b=1) : s.Entry l (a • U + b • W) := by
  have w : |a| * s.budget l + |b| * s.budget l = s.budget l := by
    rw [abs_of_nonneg ha,abs_of_nonneg hb,← add_mul,q,one_mul]
  refine ⟨fun u h i => ?_, (f.deriv.smul a).add (g.deriv.smul b),
    (f.circ.smul a).add (g.circ.smul b),fun u h => ?_,?_,fun u h => ?_⟩
  · simp [f.off u h,g.off u h]
  · simp only [Pi.add_apply,Pi.smul_apply,f.even u h,g.even u h]
  · exact ((Full.smul f.global a).add (Full.smul g.global b)).mono zero_lt_one w.le
  · exact (((f.boxes u h).smul a).add ((g.boxes u h).smul b)).mono (pos h) w.le

theorem closed (s : Setup) (l : ℝ) : IsClosed (s.ball l) := by
  apply isClosed_of_closure_subset
  intro E h i
  have : (𝓝[s.ball l] E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have t : Tendsto (fun V : Triple => V i) (𝓝[s.ball l] E) (𝓝 (E i)) :=
    ((continuous_apply i).tendsto _).mono_left nhdsWithin_le_nhds
  exact Entry.limit t (eventually_mem_nhdsWithin.mono fun _ b => b i)

theorem convex (s : Setup) (l : ℝ) : Convex ℝ (s.ball l) :=
  fun _ f _ g _ _ ha hb q i => (f i).line (g i) ha hb q

def cube (M : ℝ) : Set Jet :=
  univ.pi (fun _ => univ.pi (fun _ => Icc (-M) M))

theorem compact_cube (M : ℝ) : IsCompact (cube M) :=
  isCompact_univ_pi (fun _ => isCompact_univ_pi fun _ => isCompact_Icc)

theorem compact (s : Setup) (l : ℝ) : IsCompact (s.ball l) :=
  (isCompact_univ_pi (fun _ : Fin 3 => compact_cube (s.budget l))).of_isClosed_subset
    (s.closed l) fun _ b i _ j _ u _ => abs_le.mp ((b i).all j u)

end Setup

end Ricci5.Kummer.Main
