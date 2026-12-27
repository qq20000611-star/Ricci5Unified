import Ricci5.KummerProductAtlasActField

/-! # Naturality of heat under the finite symmetry group -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

open AtlasHeat Parametrix

variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

variable {F : Tensor} {g : G}

theorem action_transform (h : Admissible T α U) (k : Fraction α) (b : act g U = U)
    (s : RegularField T α W) (m : z.2 ∈ a.chart.target) (l : z ∈ slab T) :
    action U (act g W) a T z.1 z.2 =
    sign g (action U W (a.moved g) T z.1 (turn g z.2)) := by
  let r := slide g z.2
  have n : (r.map z.1).2 ∈ (a.moved g).chart.target := (Site.at_target g m).1
  obtain ⟨e,p,_⟩ := h.point a z m l
  obtain ⟨e',p',_⟩ := h.point (a.moved g) (r.map z.1) n l
  have j := act_transport U g m
  rw [b] at j
  exact (act_transport W g m).heat_eq (G:=layer (a.take U)) (H:=layer ((a.moved g).take U))
    (B:=raise (a.take U)) (D:=raise ((a.moved g).take U)) h.time (t:=z.1) l
    (fun c => (s.act k h.time g a z m l c).smooth.self_of_nhdsWithin l)
    (fun c => (s _ _ n l c).smooth.self_of_nhdsWithin l)
    (j.jet e e') (layer_metric e p) (layer_metric e' p')

theorem Evolves.act (w : Evolves T U F W) (h : Admissible T α U) (k : Fraction α)
    (b : ProductAtlas.act g U = U) (s : RegularField T α W) :
    Evolves T U (ProductAtlas.act g F) (ProductAtlas.act g W) := by
  intro a t x m n
  have j := Site.matched g n
  rw [act_at g n,action_transform (a:=a) (z:=(t,a.chart x)) h k b s
    (a.chart.map_source n) m,←j.2,w _ t _ m j.1]

end Ricci5.ProductAtlas
