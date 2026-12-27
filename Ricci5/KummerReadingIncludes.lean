import Ricci5.KummerReadingVertex

/-! # A coverage requirement on exterior coordinates in the weighted family -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

structure OuterPoint (a : Stage L) (t : ℝ) (x : E) : Prop where
  regular : 0 < ρ x
  time : t ∈ Icc 0 a.T
  far : Mark.scale (a.path t (project x).2) ≤ ρ x

def Includes (A : Scope a K) (c : ℝ) :=
  ∀ t x, OuterPoint a t x → ∃ k, (A.read k).initial = early (span L x) t ∧
    A.length k = span L x ∧ ∀ U j, (A.read k).view U j =
      measure (weight L c t x) (start a.T (span L x) t) (span L x) x (component U j)

theorem measured (g : Includes A c) (h : A.bound U 1) (e : RegularField a.T L.p.α U)
    (d : A.data W ε) (m : OuterPoint a t x) (j : J) :
    Measured L.p.α (weight L c t x) a.T (span L x) x t (component U j) (component W j) ε := by
  obtain ⟨k,b,r,q⟩ := g t x m
  have l := A.smooth U e k j
  have u := h k j
  have v := (d.2 k j).1
  simp only [Reader.use,b,Stage.Scope.rescaled,r,q] at l u v
  exact ⟨l,u,v⟩

theorem outer (w : Series X p n) (h : 0 < ρ x) (m : t ∈ Ico 0 (duration L)) :
    ∀ᶠ i in p, OuterPoint (w.index i) t x := by
  filter_upwards [w.open_time m,w.aperture _ h] with i q k using ⟨h,q,(k _ _).le⟩

theorem reads (w : Series X p n) (g : ∀ a, Includes (X a) c)
    (h : 0 < ρ x) (m : t ∈ Ico 0 (duration L)) (j : J) :
    ∀ᶠ i in p, Measured L.p.α (weight L c t x) (w.index i).T (span L x) x t
      (w.exterior j i) (component (w.F i) j) (w.error i) := by
  filter_upwards [outer w h m] with i l
  exact measured (g _) (w.estimate i) (w.reply i).regular (w.data i) l j

end Ricci5.Reading
