import Ricci5.KummerA4Listing

/-! # Exactly four m simple crossings per period, with no further zeros on the lift -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

def positions (A : ℝ) (e : Errors p (.pair z hz)) (t : ℝ) : Finset ℝ :=
  (indices p z).image (fun j => rootAt A e j.1 j.2 t)

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem mem_positions :
    x ∈ positions A e t ↔ ∃ c, (Pattern.pair z hz).atEvent c ∧
      ∃ y ∈ rootsH p.a p.n, x = rootAt A e c y t := by
  simp only [positions,indices,Finset.mem_image,Finset.mem_product,Prod.exists,mem_events hz]
  grind

structure Census (A : ℝ) (e : Errors p (.pair z hz)) (t : ℝ) : Prop where
  count : (positions A e t).card = 4 * p.m
  inside : ∀ x ∈ positions A e t, x ∈ Ioo (-Real.pi) Real.pi
  arc_iff : ∀ x ∈ arc, corrected A e 0 .v (t,x) = 0 ↔ x ∈ positions A e t
  lift_iff : ∀ x, corrected A e 0 .v (t,x) = 0 ↔
    ∃ y ∈ positions A e t, ∃ n : ℤ, y + n • (2*Real.pi) = x

theorem census (h : d.Ready t) (a : 0 < A) (w : ‖e‖ ≤ d.ε*A)
    (l : ∀ c, (Pattern.pair z hz).atEvent c → Listed d t A e c) : Census A e t := by
  have f : ∀ x ∈ positions A e t, x ∈ Ioo (-Real.pi) Real.pi ∧
      corrected A e 0 .v (t,x) = 0 := by
    intro x i
    obtain ⟨c,b,y,j,rfl⟩ := mem_positions.mp i
    have k := (l c b).found y j
    exact ⟨d.to_arc b k.1,k.2⟩
  have g : ∀ x ∈ arc, corrected A e 0 .v (t,x) = 0 ↔ x ∈ positions A e t := by
    intro x y
    refine ⟨fun u => ?_,fun v => (f _ v).2⟩
    by_contra n
    apply (h.positive a w y _).ne' u
    intro c b
    by_contra! j
    exact n (mem_positions.mpr ⟨c,b,(l c b).all x j.le u⟩)
  refine ⟨?_,fun _ y => (f _ y).1,g,?_⟩
  · rw [positions,Finset.card_image_of_injOn,index_card p hz]
    rintro ⟨c,x⟩ i ⟨s,y⟩ j k
    obtain ⟨a₁,b₁⟩ := Finset.mem_product.mp i
    obtain ⟨a₂,b₂⟩ := Finset.mem_product.mp j
    have l₁ := (mem_events hz).mp a₁
    have l₂ := (mem_events hz).mp a₂
    change rootAt A e c x t = rootAt A e s y t at k
    have m := ((l c l₁).found x b₁).1
    rw [k] at m
    have : c = s := d.same l₁ l₂ m ((l s l₂).found y b₂).1
    subst s
    exact Prod.ext rfl ((l c l₁).distinct b₁ b₂ k)
  intro x
  have u := (corrected_regular A e 0).forward.circ t h.mem
  constructor
  · obtain ⟨y,i,n,rfl⟩ := circle_repr x
    intro j
    exact ⟨y,(g y i).mp (((u.zsmul n) y).symm.trans j),n,rfl⟩
  rintro ⟨y,v,n,rfl⟩
  exact ((u.zsmul n) y).trans (f y v).2

theorem Data.census (d : Data p hz) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p (.pair z hz),
      ‖e‖ ≤ d.ε*A → Census A e t := by
  filter_upwards [d.ready,d.listed] with t h l A a e w
  exact Mirror.census h a w fun c b => l c ((mem_events hz).mpr b) A a e w

end Mirror

end Ricci5.Kummer.Terminal
