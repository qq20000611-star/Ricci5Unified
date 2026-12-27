import Ricci5.KummerCoveringEvolve

/-! # Convergence to a stationary normalized bill -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : D} {Q : D → Input C2} {M : D → Form Room} {J : D → Sheet C2}
    {W : D → Spin × C2 → ℝ} {U : D → Stroke} {X : D → C2}

set_option synthInstance.maxSize 6000
abbrev Extent (D : Type*) := D × Stroke × C2 × Form Room

theorem price_continuous
    (w₀ : Sheet.Moving J a u.value x)
    (s₀ : (J a).Sound u.value x)
    (f₀ : ContDiffAt ℝ ∞ (Function.uncurry W) (a,u.value,x)) :
    ContinuousAt (fun q : Extent D => price (J q.1) (W q.1) q.2.1 q.2.2.1 q.2.2.2)
      (a,u,x,0) := by
  let p : Extent D := (a,u,x,0)
  let b : Extent D × Spin × C2 → D × Spin × C2 := fun y => (y.1.1,y.2)
  have c : ContDiffAt ℝ ∞ b (p,u.value,x) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  refine (price_smooth (J:=fun q : Extent D => J q.1) (W:=fun q => W q.1)
    (U:=fun q => q.2.1) (X:=fun q => q.2.2.1) (M:=fun q => q.2.2.2) (a:=p)
    ?_ s₀ (f₀.comp (p,u.value,x) (f:=b) c) rfl contDiffAt_snd.fst contDiffAt_snd.snd.fst
    contDiffAt_snd.snd.snd).continuousAt
  exact ⟨w₀.metric.comp (p,u.value,x) (f:=b) c,w₀.lift.comp (p,u.value,x) (f:=b) c⟩

variable {I : Type*} {f : Filter I} {θ : I → D}
    {U' : I → Stroke} {X' : I → C2} {M' : I → Form Room}

omit [NormedSpace ℝ D] in
theorem tendsto_apply {R : D → Stroke → C2 → Form Room → ℝ}
    (w₀ : ContinuousAt (fun q : Extent D => R q.1 q.2.1 q.2.2.1 q.2.2.2) (a,u,x,0))
    (h : Tendsto θ f (𝓝 a))
    (k : Tendsto U' f (𝓝 u)) (j : Tendsto X' f (𝓝 x)) (i : Tendsto M' f (𝓝 0)) :
    Tendsto (fun n => R (θ n) (U' n) (X' n) (M' n)) f (𝓝 (R a u x 0)) :=
  w₀.tendsto.comp (h.prodMk_nhds (k.prodMk_nhds (j.prodMk_nhds i)))

theorem price_tendsto (w₀ : Sheet.Moving J a u.value x) (s₀ : (J a).Sound u.value x)
    (f₀ : ContDiffAt ℝ ∞ (Function.uncurry W) (a,u.value,x)) (h : Tendsto θ f (𝓝 a))
    (k : Tendsto U' f (𝓝 u)) (j : Tendsto X' f (𝓝 x)) (i : Tendsto M' f (𝓝 0)) :
    Tendsto (fun n => price (J (θ n)) (W (θ n)) (U' n) (X' n) (M' n)) f
      (𝓝 (price (J a) (W a) u x 0)) :=
  tendsto_apply (R:=fun v => price (J v) (W v)) (a:=a) (u:=u) (x:=x)
    (price_continuous (W:=W) (J:=J) (u:=u) (x:=x) w₀ s₀ f₀) h k j i

theorem price_fixed (s₀ : H.Sound u.value x) (f₀ : ContDiffAt ℝ ∞ F (u.value,x))
    (k : Tendsto U' f (𝓝 u)) (j : Tendsto X' f (𝓝 x)) (i : Tendsto M' f (𝓝 0)) :
    Tendsto (fun n => price H F (U' n) (X' n) (M' n)) f (𝓝 (price H F u x 0)) :=
  price_tendsto (u:=u) (x:=x) (J:=fun _ : ℝ => H) (U':=U') (X':=X') (M':=M')
    (θ:=fun _ => 0) (W:=fun _ : ℝ => F) (s₀.regular.moving (0:ℝ)) s₀
    (f₀.comp (0,u.value,x) (f:=Prod.snd) contDiffAt_snd) tendsto_const_nhds k j i

end Ricci5.Covering
