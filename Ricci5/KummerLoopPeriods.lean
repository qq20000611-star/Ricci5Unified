import Ricci5.KummerLoopComposition
import Ricci5.KummerMainHybrid

/-! # Coupling a possibly multivalued parabolic solution with the period equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Loop

open Coupling
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] {K : Set X}

open Kummer Kummer.Main Kummer.Terminal Main.Setup
variable {s : Setup} {A δ l C : ℝ}

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] in
theorem periods {W : s.states K l A → Triple} (h : Continuous W) :
    Detects (fun x y : s.states K l A => W x = y.val.2) := by
  have d : Detects (fun x y : s.states K l A => ∀ i j u, W x i j u = y.val.2 i j u) := by
    apply Detects.all
    intro i
    apply Detects.all
    intro j
    apply Detects.all
    intro u
    apply graph
    · fun_prop
    · fun_prop
    intro y z w a b _ _ _ e
    exact congrArg (fun t : X × Triple => t.2 i j u) e
  intro x m
  obtain ⟨r,v,t⟩ := d x (fun q => m (funext fun i => funext fun j => funext (q i j)))
  exact ⟨r,v,fun y z e => t y z fun i j u => congrArg (fun H : Triple => H i j u) e⟩

theorem combined (h : s.Admits A δ) (a : 0 ≤ A)
    (kc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    {P : s.states K l A → X → Prop} (d : Detects (fun x y : s.states K l A => P x y.val.1))
    (solve : ∀ x, ∃ y ∈ K, P x y)
    {F : s.states K l A → Fin 3 → Fn}
    (u : ∀ j, s.SourceData l δ 0 (F j))
    (cf : ∀ i, Drift.OnOpen s.slab (fun j => F j i)) :
    ∃ x : s.states K l A, P x x.val.1 ∧ s.PhaseEquation l x.val.2 x.val.2 0 (F x) := by
  let E : s.states K l A → s.sector (A*l^2) := fun j => ⟨j.val.2,j.property.2⟩
  have c : Continuous E := continuous_subtype_val.snd.subtype_mk _
  obtain ⟨W,w,e⟩ := phase_map (B:=fun _ => 0) h u (fun _ _ _ => continuous_const) cf E c
  have n : (s.states K l A).Nonempty :=
    ne.prod ⟨0,s.sector_zero (mul_nonneg a (sq_nonneg l))⟩
  obtain ⟨x,p,i⟩ := (d.and (periods w.subtype_val)).fixed
    (kc.prod (s.sector_compact _)) (cv.prod (s.sector_convex _)) n (by
      intro j
      obtain ⟨y,m,b⟩ := solve j
      exact ⟨⟨(y,W j),m,(W j).property⟩,b,rfl⟩)
  have b := e x
  rw [i] at b
  exact ⟨x,p,b⟩

end Ricci5.Loop
