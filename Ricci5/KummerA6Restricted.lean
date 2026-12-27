import Ricci5.KummerA6Stability

/-! # Stability requires path values only on the chosen closed interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

variable {ι : Type*} {L : Filter ι} {G : ι → ℝ → ℝ → E} {s t : ι → ℝ}

theorem stage_within (n : ℕ) (k : Sub a b x y)
    (p : ∀ u v : ℝ, Sub a b u v → Tendsto (fun i => G i u v) L (𝓝 (A u v))) :
    Tendsto (fun i => sums (G i) n x y) L (𝓝 (sums A n x y)) := by
  induction n generalizing x y with
  | zero => exact p _ _ k
  | succ n ih => exact (ih k.leading).add (ih k.trailing)

theorem endpoints_within (n : ℕ) (k : Sub a b x y)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b))
    (w : ∀ᶠ i in L, Sub a b (s i) (t i))
    (e : Tendsto s L (𝓝 x)) (d : Tendsto t L (𝓝 y)) :
    Tendsto (fun i => sums A n (s i) (t i)) L (𝓝 (sums A n x y)) := by
  induction n generalizing s t x y with
  | zero =>
    have p := (c (x,y) ⟨k.first,k.last⟩).tendsto
    exact p.comp (tendsto_nhdsWithin_iff.mpr
      ⟨e.prodMk_nhds d,w.mono fun _ v => ⟨v.first,v.last⟩⟩)
  | succ n ih =>
    have v : Tendsto (fun i => mid (s i) (t i)) L (𝓝 (mid x y)) := (e.add d).div_const 2
    exact (ih k.leading (w.mono fun _ r => r.leading) e v).add
      (ih k.trailing (w.mono fun _ r => r.trailing) v d)

variable [CompleteSpace E]

theorem Control.pointwise (h : Control A a b C q) (k : Sub a b x y)
    (u : ∀ᶠ i in L, Control (G i) a b C q)
    (g : ∀ x y, Sub a b x y → Tendsto (fun i => G i x y) L (𝓝 (A x y))) :
    Tendsto (fun i => value (G i) x y) L (𝓝 (value A x y)) :=
  h.stable (s:=fun _ => x) (t:=fun _ => y) k (u.mono fun _ e => ⟨e,k⟩)
    fun n => stage_within n k g

theorem Control.within (h : Control A a b C q) (k : Sub a b x y)
    (c : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc a b))
    (u : ∀ᶠ i in L, Sub a b (s i) (t i)) (e : Tendsto s L (𝓝 x)) (d : Tendsto t L (𝓝 y)) :
    Tendsto (fun i => value A (s i) (t i)) L (𝓝 (value A x y)) :=
  h.stable (G:=fun _ => A) k (u.mono fun _ j => ⟨h,j⟩)
    fun n => endpoints_within n k c u e d

end Sewing

end Ricci5.A6
