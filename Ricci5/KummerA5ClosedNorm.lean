import Ricci5.KummerA5Admissible
import Ricci5.KummerA5Complete

/-! # All scaled Hölder inequalities are closed under the same pointwise limit -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {D : Set Point} {F : ℕ → Fn} {A : ℕ → ℝ} {f : Fn}
  {r α q B : ℝ} {p : Params} {b : Pattern} {u : ℕ → Jet} {v : Jet}

def PointLimit (F : ℕ → Fn) (f : Fn) := ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))

theorem closed_sup (e : PointLimit F f) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Bdd D (F n) (A n)) : Bdd D f B :=
  fun x k => le_of_tendsto_of_tendsto (e x).abs d (h.mono fun _ t => t _ k)

theorem closed_osc (e : PointLimit F f) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Osc D (F n) α (A n)) : Osc D f α B :=
  fun _ x _ y _ i j => le_of_tendsto_of_tendsto ((e _).sub (e _)).abs (d.mul_const _)
    (h.mono fun _ t => t x y i j)

theorem closed_tick (e : PointLimit F f) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Tick D (F n) α (A n)) : Tick D f α B :=
  fun _ x _ y _ i j k => le_of_tendsto_of_tendsto ((e _).sub (e _)).abs (d.mul_const _)
    (h.mono fun _ t => t x y i j k)

theorem closed_source (e : PointLimit F f) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Source D (F n) α q r (A n)) : Source D f α q r B :=
  ⟨closed_sup e (d.mul_const _) (h.mono fun _ t => t.sup),
    closed_osc e (d.mul_const _) (h.mono fun _ t => t.osc)⟩

theorem closed_full (e : Converges u v) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, Full D (u n) α q r (A n)) : Full D v α q r B :=
  ⟨fun i => closed_sup (F:=fun n => u n i) (e i) (d.mul_const _) (h.mono fun _ t => t.sup i),
    closed_osc (F:=fun n => u n .zz) (e .zz) (d.mul_const _) (h.mono fun _ t => t.hess),
    closed_osc (F:=fun n => u n .t) (e .t) (d.mul_const _) (h.mono fun _ t => t.rate),
    closed_tick (F:=fun n => u n .z) (e .z) (d.mul_const _) (h.mono fun _ t => t.tick)⟩

theorem closed_localF (e : PointLimit F f) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, BothF p b (F n) q (A n)) : BothF p b f q B :=
  fun c w _ a => closed_source e d (h.mono fun _ t => t c w a)

theorem closed_localU (e : Converges u v) (d : Tendsto A atTop (𝓝 B))
    (h : ∀ᶠ n in atTop, BothU p b (u n) q (A n)) : BothU p b v q B :=
  fun c w _ a => closed_full e d (h.mono fun _ t => t c w a)

def outside (p : Params) (f : Fn) := ∀ x ∉ p.strip, f x = 0

theorem closed_outside (e : PointLimit F f) (d : ∀ n, outside p (F n)) : outside p f :=
  fun x a => tendsto_nhds_unique (e x)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (d n x a).symm))

theorem closed_periodic (e : PointLimit F f) (d : ∀ n, periodic p (F n)) : periodic p f :=
  fun t a x => tendsto_nhds_unique (e (t,x+2*Real.pi))
    ((e (t,x)).congr' (Eventually.of_forall fun n => (d n t a x).symm))

theorem closed_sym (e : PointLimit F f) (d : ∀ n, b.Sym p (F n)) : b.Sym p f :=
  fun w x a => tendsto_nhds_unique (e (flip x))
    ((e x).congr' (Eventually.of_forall fun n => (d n w x a).symm))

end Ricci5.Kummer.Terminal
