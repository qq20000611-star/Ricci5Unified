import Ricci5.KummerPencilRead

/-! # Smooth dependence of the period evaluation and all jet slots -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

theorem partial_regular {G : E → D → W} {q : E × D}
    (h : ContDiffAt ℝ ∞ (Function.uncurry G) q) :
    ContDiffAt ℝ ∞ (fun r : E × D => fderiv ℝ (G r.1) r.2) q := by
  apply ContDiffAt.fderiv (f:=fun r : E × D => G r.1) (g:=Prod.snd) _ contDiffAt_snd
    (n:=∞) (by simp)
  exact h.comp (q,q.2) (g:=Function.uncurry G) (f:=fun u => (u.1.1,u.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

variable {a : E} {G : E → Spin × X → W} {U : E → Stroke} {P : E → X}
structure SmoothSlots (G : E → Spin × X → W) (U : E → Stroke) (P : E → X) (a : E) : Prop where
  val : ContDiffAt ℝ ∞ (fun z => value (G z) (U z) (P z)) a
  d : ContDiffAt ℝ ∞ (fun z => first (G z) (U z) (P z)) a
  dd : ContDiffAt ℝ ∞ (fun z => second (G z) (U z) (P z)) a
  dt : ContDiffAt ℝ ∞ (fun z => ticks (G z) (U z) (P z)) a

theorem slots (g : ContDiffAt ℝ ∞ (Function.uncurry G) (a,(U a).value,P a))
    (h : ContDiffAt ℝ ∞ U a) (k : ContDiffAt ℝ ∞ P a) :
    SmoothSlots G U P a := by
  have c : ContDiffAt ℝ ∞ (fun z : E × Space X => ((U z.1).curve z.2.1,z.2.2))
      (a,0,P a) := by
    have e : ContDiffAt ℝ ∞ (fun z : E × Space X => U z.1) (a,0,P a) :=
      h.comp _ contDiffAt_fst
    unfold Stroke.curve Stroke.value Stroke.slope Stroke.bend
    fun_prop
  have b : ContDiffAt ℝ ∞ (Function.uncurry fun z => along (G z) (U z)) (a,0,P a) := by
    have e : ContDiffAt ℝ ∞ (Function.uncurry G) (a,(U a).curve 0,P a) := by simpa
    exact e.comp (a,0,P a) (f:=fun z : E × Space X => (z.1,(U z.1).curve z.2.1,z.2.2))
      (contDiffAt_fst.prodMk c)
  have d := partial_regular (G:=fun z => along (G z) (U z)) b
  have f := partial_regular (G:=fun z => fderiv ℝ (along (G z) (U z))) d
  have j := contDiffAt_id (𝕜:=ℝ) (x:=a) (n:=∞)
  have y := j.prodMk ((contDiffAt_const (c:=(0:ℝ))).prodMk k)
  have l := j.prodMk (h.fst.prodMk k)
  exact ⟨g.comp a (f:=fun z => (z,(U z).value,P z)) l,
    d.comp a (f:=fun z => (z,0,P z)) y,f.comp a (f:=fun z => (z,0,P z)) y,
    ((partial_regular g).comp a (f:=fun z => (z,(U z).value,P z)) l).clm_apply
    (h.snd.snd.snd.prodMk contDiffAt_const)⟩

end Ricci5.Pencil
