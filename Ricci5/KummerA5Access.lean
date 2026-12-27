import Ricci5.KummerA5Represent

/-! # Point evaluations, estimates by norm and uniqueness of representatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {f : Fn} {U : Jet} {G L : ℝ}

def Y.src (v : Y p b) := v.raw ()

theorem Y.global (v : Y p b) : GlobalF p v.src ‖v‖ := v.out
theorem Y.near (v : Y p b) : BothF p b v.src p.γ ‖v‖ := v.inn
theorem Y.circ (v : Y p b) : periodic p v.src := v.laws.2.1
theorem Y.sym (v : Y p b) : b.Sym p v.src := v.laws.2.2
theorem Y.off (v : Y p b) : outside p v.src := v.laws.1

theorem Y.datum (v : Y p b) : Datum p b v.src :=
  ⟨v.circ,v.sym,⟨_,norm_nonneg _,v.global⟩,⟨_,norm_nonneg _,v.near⟩⟩

theorem Y.ext {u v : Y p b} (e : EqOn u.src v.src p.strip) : u = v := by
  ext i x; cases i
  by_cases m : x ∈ p.strip
  · exact e m
  exact (u.off x m).trans (v.off x m).symm

theorem Datum.read (a : Datum p b f) : EqOn f a.pack.src p.strip := cut_eq _ _
theorem Datum.norm_le (a : Datum p b f) (g : GlobalF p f G) (d : 0 ≤ G)
    (l : BothF p b f p.γ L) (m : 0 ≤ L) : ‖a.pack‖ ≤ G+L :=
  a.pack.norm_le d (Source.congr g a.read) m (l.congr a.read)

theorem X.global (v : X p b) : GlobalU p v.raw ‖v‖ := v.out
theorem X.near (v : X p b) : BothU p b v.raw p.w ‖v‖ := v.inn
theorem X.deriv (v : X p b) : Classical p v.raw := v.laws.2.1
theorem X.circ (v : X p b) : periodic p (v.raw .v) := v.laws.2.2.1
theorem X.sym (v : X p b) : b.Sym p (v.raw .v) := v.laws.2.2.2
theorem X.off (v : X p b) : ∀ i, outside p (v.raw i) := v.laws.1

theorem X.regular (v : X p b) : Regular p b v.raw p.w :=
  ⟨⟨v.deriv,v.circ,v.global.cont (norm_nonneg _) v.deriv _⟩,v.sym,
    ⟨_,norm_nonneg _,v.global⟩,⟨_,norm_nonneg _,v.near⟩⟩

theorem X.ext {u v : X p b} (e : ∀ i, EqOn (u.raw i) (v.raw i) p.strip) : u = v := by
  ext i x
  by_cases m : x ∈ p.strip
  · exact e _ m
  exact (u.off i x m).trans (v.off i x m).symm

theorem Regular.read (a : Regular p b U p.w) (i) : EqOn (U i) (a.pack.raw i) p.strip :=
  clip_eq _ _ _
theorem Regular.norm_le (a : Regular p b U p.w) (g : GlobalU p U G) (d : 0 ≤ G)
    (l : BothU p b U p.w L) (m : 0 ≤ L) : ‖a.pack‖ ≤ G+L :=
  a.pack.norm_le d (Full.congr g a.read) m (l.congr a.read)

theorem Space.pointwise {ι : Type} {S : Spec ι} {u : ℕ → Space S} {v : Space S}
    (h : Tendsto u atTop (𝓝 v)) : Converges (fun n => (u n).raw) v.raw :=
  fun i x => ((Space.eval S i x).continuous.tendsto _).comp h

end Ricci5.Kummer.Terminal
