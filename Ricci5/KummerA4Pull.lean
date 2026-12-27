import Ricci5.KummerA4Chain

/-! # Pulling the scalar-principal system back along the anchored motion -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

namespace Motion

variable {ι : Type} (φ : Motion)

def pull (B : Fn) (U : Jet) : Jet
  | .v => fun u => U .v (φ.map u)
  | .z => fun u => U .z (φ.map u)*φ.D u
  | .zz => fun u => U .zz (φ.map u)*φ.D u^2 + U .z (φ.map u)*φ.DD u
  | .t => fun u => U .t (φ.map u) + U .z (φ.map u)*φ.velocity B u

def top (A : Fn) : Fn := fun u => A (φ.map u)/φ.D u^2
def drift (A B : Fn) : Fn := fun u =>
  (B (φ.map u)+φ.velocity B u)/φ.D u - A (φ.map u)*φ.DD u/φ.D u^3

def system (P : Coefficients ι) : Coefficients ι where
  A := φ.top P.A
  B := φ.drift P.A P.B
  C := fun i j => P.C i j ∘ φ.map

theorem classical (a : Path p B φ.z φ.b) (l : Cutoff φ.z r φ.χ)
    {U : Jet} (g : Classical p U) (v : ContinuousOn (U .z) p.strip) :
    Classical p (φ.pull B U) := by
  constructor
  · intro t i x
    exact (g.space t i (φ.pos (t,x))).comp x (φ.spatial l t x)
  · intro t i x
    have h := ((g.second t i (φ.pos (t,x))).comp x (φ.spatial l t x)).mul (φ.second l t x)
    exact h.congr_deriv (by simp only [pull,map,Function.comp_apply,sq,mul_assoc])
  intro x t i
  exact along_curve g v i (φ.temporal a x t i)

theorem transform [Fintype ι] {P : Coefficients ι} {W : Vector ι} {F : ι → Fn}
    (v : P.equation W F p.strip) (a : ∀ u ∈ p.strip, 0 < φ.D u) :
    (φ.system P).equation (fun i => φ.pull P.B (W i)) (fun i => F i ∘ φ.map) p.strip := by
  intro i u h
  have j := v i (φ.map u) h
  have k := (a u h).ne'
  simp only [system,pull,top,drift,Function.comp_apply]
  rw [j]
  field_simp; ring

theorem original (a : Cutoff φ.z r φ.χ) (i : u.2 ∈ Mirror.away φ.z r) :
    φ.map u = u := by
  simp [map,pos,a.off _ i]

theorem exact_right (a : φ.χ =ᶠ[𝓝 u.2] fun _ => 1) :
    φ.map u = (u.1,φ.b u.1+(u.2-φ.z)) ∧
    φ.top A u = A (φ.map u) ∧ φ.drift A B u = shifted B φ.z φ.b u := by
  obtain ⟨i,j,k,l⟩ := φ.translated (B:=B) a
  have m : φ.map u = (u.1,φ.b u.1+(u.2-φ.z)) := by rw [map,i]; congr 1; ring
  exact ⟨m,by simp [top,j],by simp [drift,j,k,l,m,shifted,sub_eq_add_neg]⟩

theorem exact_left (a : φ.χ =ᶠ[𝓝 u.2] fun _ => -1)
    (o : oddOn p B) (v : u ∈ p.strip) :
    φ.map u = (u.1,-φ.b u.1+(u.2-(-φ.z))) ∧
    φ.top A u = A (φ.map u) ∧ φ.drift A B u = shifted B (-φ.z) (fun t => -φ.b t) u := by
  obtain ⟨i,j,k,l⟩ := φ.translated (B:=B) a
  have m : φ.map u = (u.1,-φ.b u.1+(u.2-(-φ.z))) := by rw [map,i]; congr 1; ring
  have g : B (u.1,-φ.b u.1) = -B (u.1,φ.b u.1) := o (u.1,φ.b u.1) v
  exact ⟨m,by simp [top,j],by simp [drift,j,k,l,m,shifted,g]⟩

end Motion

end Anchor

end Ricci5.Kummer.Terminal
