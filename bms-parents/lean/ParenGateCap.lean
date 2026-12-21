import ParenBreachSource
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem GateInput.capped (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (u : Watched P f) (fp : f G.root≤p)
    (cut : ∀ ⦃l⦄, Wall P G.root l → l<x → l≤p) :
    Capped P G.root G.top p := by
  intro y r py yn sr hit
  have ax := w.anchor
  have t : 0<G.top := w.stage.live
  have a := w.stage.live.pos
  have fy := Nat.lt_of_le_of_lt fp py
  have e := (u.watch a (Nat.le_trans (Nat.le_of_lt ax) w.le)).stem fy yn (by omega) hit
  have eq := e.2 t sr
  obtain ⟨l,z,yl⟩ := u.zone a fy yn (by omega) hit
  have xl : x≤l := Nat.le_of_not_gt fun h => Nat.not_lt_of_ge yl (Nat.lt_of_le_of_lt (cut z.right h) py)
  have why (i : Nat) (hi : G.root<i) (h : i≤x)
      (e : P.p i G.top=P.p G.root G.top) :
      (i=f G.root ∧ P.Lead G.top G.root i) ∨ (i=l ∧ P.control i=G.top) :=
    (z.avoid hi (Nat.le_trans h xl) t (by omega)
      (by have := P.lt a G.top;omega)).2
  rcases Nat.eq_or_lt_of_le w.endV with endV|endV
  · rcases v.seam w (w.nc.trans endV.symm) with bad|⟨i,hi,fi,ix,he⟩
    · rcases why _ ax (Nat.le_refl _) bad.same with e|e
      · exact bad.bad e.2
      exact Nat.ne_of_gt bad.high e.2
    rcases why _ hi (Nat.le_of_lt ix) he with e|e <;> omega
  have hv := w.stage.lt
  have z := why _ hv (Nat.le_of_lt endV) (w.copyHigh endV (Nat.le_refl _))
  have ne : G.root+d*G.w≠f G.root := by
    intro h
    have := u.soon a hv w.le (by omega) w.toCopy
    omega
  rcases z with g|g <;> omega

theorem GateInput.outside (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (u : Watched P f) (fx : f G.root<x) : Capped P G.root G.top (P.prevWall G.root x) :=
  v.capped w u
    (prevWall_ge (u.endAt w.stage.live.pos (Nat.le_trans (Nat.le_of_lt w.anchor) w.le)) fx)
    (fun _ => prevWall_ge)

theorem GateInput.finalCap (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (u : Watched P f) (fx : f G.root≤x) : Capped P G.root G.top x :=
  v.capped w u fx (fun _ _ h => Nat.le_of_lt h)

end BM.Table
