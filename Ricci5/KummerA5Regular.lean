import Ricci5.KummerA5Seed

/-! # Propagation of regularity and the full seed estimate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {q r M N : ℝ} {U V : Jet} {f g : Fn}

theorem Pattern.Sym.add (h : b.Sym p f) (k : b.Sym p g) : b.Sym p (f+g) :=
  fun w x a => congrArg₂ (·+·) (h w x a) (k w x a)
theorem Pattern.Sym.smul (h : b.Sym p f) (r : ℝ) : b.Sym p (r • f) :=
  fun w x a => congrArg (r * ·) (h w x a)
theorem BothU.add (a : BothU p b U q M) (d : BothU p b V q N) :
    BothU p b (U+V) q (M+N) := fun _ e _ h => (a _ e h).add (d _ e h)
theorem BothU.smul (a : BothU p b U q M) (r : ℝ) :
    BothU p b (r • U) q (|r| * M) := fun _ e _ h => (a _ e h).smul _

theorem Regular.add (a : Regular p b U q) (d : Regular p b V q) : Regular p b (U+V) q := by
  obtain ⟨G,i,g⟩ := a.global
  obtain ⟨H,j,h⟩ := d.global
  obtain ⟨L,x,l⟩ := a.localU
  obtain ⟨K,y,k⟩ := d.localU
  exact ⟨a.forward.add d.forward,a.sym.add d.sym,⟨_,add_nonneg i j,Full.add g h⟩,
    ⟨_,add_nonneg x y,l.add k⟩⟩

theorem Regular.smul (a : Regular p b U q) (r : ℝ) : Regular p b (r • U) q := by
  obtain ⟨G,i,g⟩ := a.global
  obtain ⟨L,x,l⟩ := a.localU
  exact ⟨a.forward.smul r,a.sym.smul r,⟨_,mul_nonneg (abs_nonneg _) i,Full.smul g r⟩,
    ⟨_,mul_nonneg (abs_nonneg _) x,l.smul r⟩⟩

theorem Full.lower {D : Set Point} {α t : ℝ} (a : Full D U α q r M)
    (d : 0 < r) (l : r ≤ 1) (n : 0 ≤ M) (g : t ≤ q) : Full D U α t r M := by
  have e (x y : ℝ) (h : x ≤ y) : M*r^y ≤ M*r^x :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge d l h) n
  have b := e (t-2-α) (q-2-α) (by linarith)
  exact ⟨fun i => (a.sup i).mono (e _ _ (by linarith)),a.hess.mono b,a.rate.mono b,a.tick.mono b⟩

theorem Regular.lower (a : Regular p b U q) (l : r ≤ q) : Regular p b U r := by
  obtain ⟨M,d,y⟩ := a.localU
  exact ⟨a.forward,a.sym,a.global,M,d,fun c e _ h =>
    (y c e h).lower h.pos (h.small.le.trans p.radius.2) d l⟩

theorem seed_regular (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) :
    Regular p b (seed p b amp i) p.n := by
  apply Regular.smul
  exact ⟨fourier_forward _ _ _,fourier_sym _ _ _,fourier_global _ _ _,
    collect_both fun c a => (seed_smooth p b i).local_order (seed_vanish p a i)
      (by have := p.n_ge; omega)⟩

theorem seed_plus (amp : ℝ) (i : Fin 2) (u : X p b) :
    Regular p b (seed p b amp i+u.raw) p.n :=
  (seed_regular _ _ _ _).add (u.regular.lower p.n_lt.le)

end Ricci5.Kummer.Terminal
