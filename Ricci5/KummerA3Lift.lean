import Ricci5.KummerA3Probe
import Ricci5.FlatHeatExhaustion
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Smallness of the flat residual on an annular parabolic box -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
namespace Flat
open Hopf FlatCone FlatHeat
variable {D : ℕ → Type*} {p : Probe D} {d : ∀ n, D n} {φ : ℕ → ℕ}
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {c σ R C B : ℝ}

theorem projected_le {l : E →L[ℝ] ℝ} (hl : ‖l‖ ≤ 1) (v : E) : l v ≤ ‖v‖ :=
  (le_abs_self _).trans (by simpa using l.le_of_opNorm_le hl v)

/-- The coefficient error and the bound for second derivatives appear
    separately. The latter is only local and may depend on the box. -/
theorem error {l : E →L[ℝ] ℝ} (hl : ‖l‖ ≤ 1) {P H : W →L[ℝ] E}
    {δ L Y : ℝ} {w : W} (hd : 0 ≤ δ) (e : ‖H-P‖ ≤ δ)
    (k : ‖w‖ ≤ L) (rhs : ‖P w‖ ≤ L * Y) :
    l (H w) ≤ δ * L + L * Y := by
  refine (projected_le hl _).trans ?_
  calc
    ‖H w‖ = ‖(H-P) w + P w‖ := by simp
    _ ≤ ‖(H-P) w‖ + ‖P w‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (((H-P).le_of_opNorm_le e w).trans
      (mul_le_mul_of_nonneg_left k hd)) rhs

structure Lift (p : Probe D) (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (σ : ℝ) where
  field : ∀ n, D n → Point → E
  points : ℕ → Source
  jet : ∀ n, D n → Point → W
  op : ℕ → Point → W →L[ℝ] E
  model : W →L[ℝ] E
  c : ℝ
  C : ℝ
  m : ℝ
  A : ℝ
  diffusion : 0 < c
  bound : 0 ≤ C
  away : 0 < m
  scale : 0 < A
  reads : ∀ᶠ n in atTop, ∀ v, p.value n v ≤ A * ‖field n v (0,0,points n)‖

namespace Lift
variable (a : Lift p E W σ)

/-- Time can be clipped to the initial face. At the evaluation face
    derivatives are read in a C¹ time extension. -/
def Box (n : ℕ) (s Z r B K δ L : ℝ) : Prop :=
  ∀ v : D n, ContinuousOn (a.field n v) (box s 0 Z r B) ∧
    (∀ t ∈ Ioc s 0, ∀ z ∈ Ioo (-Z) Z, ∀ x, mass x ∈ Ioo r B →
      ‖a.model - a.op n (t,z,x)‖ ≤ δ ∧ ‖a.jet n v (t,z,x)‖ ≤ L ∧
      ‖a.op n (t,z,x) (a.jet n v (t,z,x))‖ ≤ L * p.Y n v ∧
      ∀ l : E →L[ℝ] ℝ, RegularAt (l ∘ a.field n v) t z x ∧
        operator a.c (l ∘ a.field n v) t z x = l (a.model (a.jet n v (t,z,x)))) ∧
    (∀ t ∈ Icc s 0, ∀ z ∈ Icc (-Z) Z, ∀ x, mass x ∈ Icc r B →
      ‖a.field n v (t,z,x)‖ ≤ a.C * mass x ^ (-σ/2)) ∧
    ∀ t ∈ Icc s 0, ∀ z ∈ Icc (-Z) Z, ∀ x, mass x = B →
      ‖a.field n v (t,z,x)‖ ≤ K + δ

def Control (B K : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ r, 0 < r → r ≤ B → ∀ Z, 0 < Z →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∃ s ∈ Icc (-h) 0, a.Box n s Z r B K δ L ∧
        (s = -h ∨ ∀ v, ∀ z ∈ Icc (-Z) Z, ∀ x,
          mass x ∈ Icc r B → a.field n v (s,z,x) = 0)

variable {a}
theorem windows {K : ℝ} (v : a.Control B K) (h : Null p d) (l : ℕ → E →L[ℝ] ℝ)
    (hl : ∀ n, ‖l n‖ ≤ 1) :
    AnnularWindows (fun n => l n ∘ a.field n (d n)) a.c (-σ/2) a.C B K := by
  intro H hH ε he r hr hrB Z hz
  obtain ⟨L,hL,box⟩ := v H hH r hr hrB Z hz
  let δ := ε / (2*L + 1)
  have hp : 0 < 2*L+1 := by positivity
  have pd : 0 < δ := by unfold δ; positivity
  have eq : δ*(2*L+1) = ε := div_mul_cancel₀ _ hp.ne'
  have le : δ ≤ ε := by nlinarith
  filter_upwards [box δ pd,h.small.eventually (gt_mem_nhds pd)] with n hn hY
  obtain ⟨s,hs,hb,ht⟩ := hn
  obtain ⟨cont,op,bd,side⟩ := hb (d n)
  refine ⟨s,hs,(l n).continuous.comp_continuousOn cont,?_,?_,?_,?_⟩
  · intro t t' z z' x x'
    obtain ⟨e,k,rhs,g⟩ := op t t' z z' x x'
    refine ⟨(g _).1,?_⟩
    rw [(g _).2]
    exact (error (hl n) pd.le e k rhs).trans_lt
      (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hY) hL])
  · exact fun t ht z hz x hx => (projected_le (hl n) _).trans (bd t ht z hz x hx)
  · exact ht.imp_right fun H z hz x hx => by simp [H _ z hz x hx]
  · exact fun t ht z hz x hx => (projected_le (hl n) _).trans
      ((side t ht z hz x hx).trans (by linarith))

end Lift

end Flat
end Ricci5.Kummer.MovingCap
