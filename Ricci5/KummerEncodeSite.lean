import Ricci5.KummerComplexAtlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A small regular lift determines the tip and the affine coordinates
in every chart containing the lifted surface point. -/
noncomputable section
open Set
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

theorem encode_site {b c : Tip} {i k : Bool} {p : C2} {f : affineDomain}
    (hp : lead i p ≠ 0) (hd : encodeFlat i p ∈ affineDomain)
    (eq : quotientPoint (halfPeriod b + periods p) = blowdown (chartParam c k f)) :
    c = b ∧ lead k p ≠ 0 ∧ encodeFlat k p = f.val := by
  let q : affineDomain := ⟨encodeFlat i p,hd⟩
  have reg : blowdown (chartParam b i q) ∈ regular :=
    (regular_iff_normal_ne_zero b i q).mpr (pow_ne_zero 2 hp)
  have same : chartParam b i q = chartParam c k f :=
    eq_of_regular_blowdown reg ((flatParam_encode b i p hp).trans eq)
  have hi := param_mem b i q
  rw [same] at hi reg
  have hk := param_mem c k f
  have cb : c = b := by
    by_contra ne
    exact disjoint_left.mp (quotient_balls_disjoint ne)
      ((mem_tipBall_iff c _).mpr (hk.1.trans_le gate_le_quarter))
      ((mem_tipBall_iff b _).mpr (hi.1.trans_le gate_le_quarter))
  subst c
  refine ⟨rfl,?_⟩
  have transition := (cap_coordinates_change b i k _ hi hk).1
  rw [coordinates_param,← same,coordinates_param] at transition
  change f.val = capChange i k (encodeFlat i p) at transition
  by_cases side : i = k
  · subst k
    exact ⟨hp,by simpa [capChange] using transition.symm⟩
  rw [capChange,ite_eq_right side] at transition
  have swap : other i p = lead k p ∧ other k p = lead i p := by
    cases i <;> cases k <;> first | exact ⟨rfl,rfl⟩ | exact (side rfl).elim
  have nz : lead k p ≠ 0 := by
    intro hz
    apply (regular_iff_normal_ne_zero b k f).mp reg
    rw [transition]
    simp [affineChange,encodeFlat,swap.1,hz]
  refine ⟨nz,?_⟩
  rw [transition]
  apply Prod.ext <;> simp [affineChange,encodeFlat,swap.1,swap.2]
  field_simp

end Ricci5.Kummer.RealGeometry
