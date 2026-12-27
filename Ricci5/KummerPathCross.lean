import Ricci5.KummerPathTubes
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.PathLift
open Path.Homotopic.Quotient
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y}

open Metric
local notation "C2" => ℂ × ℂ
theorem cross (o : Y) [PathConnectedSpace Y] {G : Set ℂ} (ho : IsOpen G) (hc : IsConnected G)
    {f : C2 → Y} (hw : ContinuousOn f ((G ×ˢ univ) ∪ (univ ×ˢ G))) :
    ∃ s : C2 → Sheet o, Lifts f s ((G ×ˢ univ) ∪ (univ ×ˢ G)) := by
  obtain ⟨z,hz⟩ := hc.nonempty
  choose r rp sub using fun x : G => Metric.isOpen_iff.mp ho x.val x.property
  let p : G := ⟨z,hz⟩
  let D (i : G) := ball i.val (r i)
  have own (i) : i.val ∈ D i := mem_ball_self (rp i)
  have op (i) : IsOpen (D i) := isOpen_ball
  have cv (i) : Convex ℝ (D i) := convex_ball _ _
  apply glue (ho.prod isOpen_univ) (isOpen_univ.prod ho)
  · rw [show (G ×ˢ (univ : Set ℂ)) ∩ (univ ×ˢ G) = G ×ˢ G by ext; simp]
    exact hc.isPreconnected.prod hc.isPreconnected
  · let π₁ (i : G ×ˢ (univ : Set ℂ)) : G := ⟨i.val.1,i.property.1⟩
    apply tubes o hw (isOpen_univ.prod (op p)) (convex_univ.prod (cv p))
      (fun _ h => Or.inr ⟨h.1,sub p h.2⟩)
      (fun i => D (π₁ i) ×ˢ univ) (fun i => (op _).prod isOpen_univ)
      (fun i => (cv _).prod convex_univ) (fun i _ h => Or.inl ⟨sub (π₁ i) h.1,h.2⟩)
      (fun i _ h => ⟨sub (π₁ i) h.1,h.2⟩) (fun i => ⟨own (π₁ i),mem_univ _⟩)
    rintro i j ⟨x,hi,hj⟩
    exact ⟨(x.1,z),⟨⟨hi.1,mem_univ _⟩,⟨hj.1,mem_univ _⟩⟩,mem_univ _,own p⟩
  · let π₂ (i : (univ : Set ℂ) ×ˢ G) : G := ⟨i.val.2,i.property.2⟩
    apply tubes o hw ((op p).prod isOpen_univ) ((cv p).prod convex_univ)
      (fun _ h => Or.inl ⟨sub p h.1,h.2⟩)
      (fun i => univ ×ˢ D (π₂ i)) (fun i => isOpen_univ.prod (op _))
      (fun i => convex_univ.prod (cv _)) (fun i _ h => Or.inr ⟨h.1,sub (π₂ i) h.2⟩)
      (fun i _ h => ⟨h.1,sub (π₂ i) h.2⟩) (fun i => ⟨mem_univ _,own (π₂ i)⟩)
    rintro i j ⟨x,hi,hj⟩
    exact ⟨(z,x.2),⟨⟨mem_univ _,hi.2⟩,⟨mem_univ _,hj.2⟩⟩,own p,mem_univ _⟩


end Ricci5.Kummer.PathLift
