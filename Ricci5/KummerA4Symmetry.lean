import Ricci5.KummerA4Aligned

/-! # Periodicity, signs and positivity of all the pulled coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

variable {ι : Type} {P : Coefficients ι} {φ : Motion} {q : Params}

theorem Short.compatible (d : Short p q) {w : Pattern} (a : P.Compatible p w) :
    P.Compatible q w :=
  ⟨fun u i => a.positive u (d.strip i),fun t i => a.circA t (d.times i),
    fun t i => a.circB t (d.times i),fun x y t i => a.circC x y t (d.times i),
    fun f u i => a.symA f u (d.strip i),fun f u i => a.oddB f u (d.strip i),
    fun x y f u i => a.symC x y f u (d.strip i)⟩

theorem Aligned.half (a : Aligned p A B G M r φ) (v : u ∈ p.strip) :
    1/2 ≤ φ.D u := by linarith [(abs_le.mp (a.jac u v)).1]

theorem Aligned.orient (a : Aligned p A B G M r φ) (u) (v : u ∈ p.strip) :
    0 < φ.D u := lt_of_lt_of_le (by norm_num) (a.half v)

theorem Aligned.diffeo (a : Aligned p A B G M r φ) (i : t ∈ p.I) : φ.Diffeo t :=
  Motion.diffeo a.cut fun _ => a.orient _ i

theorem Cutoff.parity (a : Cutoff φ.z r φ.χ) (u : Point) :
    φ.map (flip u) = flip (φ.map u) ∧ φ.D (flip u) = φ.D u ∧
      φ.DD (flip u) = -φ.DD u ∧ φ.velocity B (flip u) = -φ.velocity B u := by
  simp only [flip,Motion.map,Motion.odd a,Motion.D,a.even_deriv,Motion.DD,a.odd_second,
    Motion.velocity,a.odd,neg_mul,and_self]

theorem Cutoff.comp_periodic (a : Cutoff φ.z r φ.χ) {f : Fn} (h : Terminal.periodic p f) :
    Terminal.periodic p (f ∘ φ.map) := by
  intro t i x
  simp only [Function.comp_apply,Motion.map,Motion.equivariant a,h t i (φ.pos (t,x))]

theorem Aligned.compatible (a : Aligned p P.A P.B G M r φ) {hz : z ∈ Ioo 0 Real.pi}
    (f : P.Compatible p (.pair z hz)) : (φ.system P).Compatible p (.pair z hz) := by
  have v := a.cut
  have k := per_deriv v.periodic
  have g := per_deriv k
  refine ⟨fun u i => div_pos (f.positive (φ.map u) i) (sq_pos_of_pos (a.orient u i)),?_,?_,
    fun i j => v.comp_periodic (f.circC i j),?_,?_,?_⟩
  · intro t i x
    simp only [Motion.system,Motion.top,Motion.map,Motion.equivariant v,f.circA t i (φ.pos (t,x)),
      Motion.D,k x]
  · intro t i x
    simp only [Motion.system,Motion.drift,Motion.map,Motion.equivariant v,f.circA t i (φ.pos (t,x)),
      f.circB t i (φ.pos (t,x)),Motion.velocity,v.periodic x,Motion.D,k x,Motion.DD,g x]
  · intro b u i
    obtain ⟨h,j,_,_⟩ := v.parity (φ:=φ) (B:=P.B) u
    simp only [Motion.system,Motion.top,h,j,f.symA b (φ.map u) i]
  · intro b u i
    obtain ⟨h,j,m,n⟩ := v.parity (φ:=φ) (B:=P.B) u
    simp only [Motion.system,Motion.drift,h,j,m,n,f.symA b (φ.map u) i,f.oddB b (φ.map u) i]
    ring
  intro i j b u h
  simp only [Motion.system,Function.comp_apply,(v.parity (φ:=φ) (B:=P.B) u).1]
  exact f.symC i j b (φ.map u) h

end Anchor

end Ricci5.Kummer.Terminal
