import Ricci5.KummerRenderCoefficients

/-! # Eliminating formal compatibility and differentiated inverse assumptions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

variable {B D : Inverse X} {L : Y → Lin (Space X) (Space X)}

theorem evolution
    (t : z.1 ∈ Ioo 0 T)
    (k : Axial a) (e : Axes ξ)
    (v : ∀ i, ∀ᶠ y in 𝓝 z, Material a (R i) y)
    (s : ∀ᶠ y in 𝓝 z, ∀ i x y', (R i y).dd x y' = (R i y).dd y' x)
    (f : Material a F z)
    (g : ∀ᶠ y in 𝓝 z, Material a G y)
    (p : ∀ᶠ y in 𝓝 z, (spatial (F y)).Metric (D y))
    (r : ∀ᶠ y in 𝓝 z, (spatial (G y)).Metric (B y))
    (h : ∀ i j, Second T α (element a G i j) z)
    (d : ∀ i, HasDerivAt (fun t => u (slide i t z)) (L z (a.e i)) 0)
    (l : Bochner.Description T α (law a B R ξ) (velocity a (pulse T R ξ) u F D B)
      (vector a R) ξ (entries a B) z)
    (o : let P := pulse T R ξ z
         ∀ x y, P.spatial.operator a 1 (spatial (F z)) (D z) (spatial (G z)) (B z) (G z).t
          (P.spatial.twist P.temporal P.motion P.motionD) P.motion P.motionD (u z) (L z) x y = 0) :
    Bochner.Evolution T (law a B R ξ) (velocity a (pulse T R ξ) u F D B)
      (vector a R) ξ (entries a B) z := by
  let A := pulse T R ξ
  have t₀ : z ∈ slab T := Ioo_subset_Icc_self t
  have u₁ : ∀ᶠ y in 𝓝 z, Physical A F D y :=
    (p.and s).mono (fun _ b => physical b.1 b.2)
  have u₂ : ∀ᶠ y in 𝓝 z, Physical A G B y :=
    (r.and s).mono (fun _ b => physical b.1 b.2)
  have c := symbol_law e k T B R z
  have n := fits e t k v (fun i j => Eventually.of_forall fun y => rfl)
    l.frame.vector u₂.self_of_nhds c
  refine of_operator (u:=u z) (du:=L z) l n s.self_of_nhds r.self_of_nhds p.self_of_nhds
    (of_duality (B:=B) k.basis g t h l.second u₂.self_of_nhds c
      (r.mono (fun _ i => ⟨i,fun _ _ => rfl⟩))) (fun _ _ => rfl) (fun _ => rfl) ?_ o
  intro i j
  have m := path (R:=R) e k t₀ (fun i => (v i).self_of_nhds) l.frame.phase
  have a₀ := m.clean f g.self_of_nhds u₁ u₂ i
  exact ds_eq (f:=fun y => u y - (A y).clean a (spatial (F y)) (D y) (actual A B y))
    (a.l j) (Eventually.of_forall fun _ => rfl)
    ((l.frame.drift j).near.self_of_nhdsWithin t₀) ((d i).sub a₀)

end Ricci5.Render
