import ParenLayoutFront
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

variable {L M : Nat → Nat → Prop}

theorem Parallel.withinBlock (w : Parallel P Q x q L) (old : MarkedState P f c' N)
    (mq : Q.Marked) (ix : i<x) (qx : q≤x) (start : Start f i)
    (fx : f i=x) (d : Bed P i x) (b : Bed Q i q) (u : Layout Q (i-1) f c') :
    InBounds Q N := by
  have hi := d.pos
  have n := Nat.le_of_lt (Nat.lt_of_lt_of_le ix d.le)
  have cut : ClearAt f x := by
    intro j hj jx
    by_cases g : j≤i
    · exact Nat.le_trans (old.tended.mono hj g n) (Nat.le_of_eq fx)
    have e := old.tended.uniform hi n (by omega : i≤j) (by omega)
    omega
  have t := u.append b (fun _ h l => old.palette.start hi n start (d.used ix) h l)
  apply w.reuse old mq cut t (PrefixPlaces.still qx)
  intro j hj jq
  unfold setBlock
  split
  · rfl
  rename_i h
  by_cases e : j=i
  · rw [e];rfl
  change c' i=c' j
  exact old.palette.block hi (by omega : i<j) (by have := d.le;omega) (by omega)

theorem Tended.covers (v : Tended P f) (hi : 0<i) (n : i≤P.n) (eq : f i=x) :
    ∃ a, a≤i ∧ Start f a ∧ f a=x ∧ Bed P a x := by
  obtain ⟨a,k,h,z,d⟩ := v.locate hi n
  have g := v.uniform d.pos (by omega) k h
  rw [g] at eq
  exact ⟨a,k,z,eq,by rw [←eq];exact d⟩

theorem Pruning.innerRoot (w : Pruning P x Y Z C G d d f)
    (z : Bed P i x) (ia : i≤G.root) : i<G.root := by
  have l := z.line (Nat.lt_of_le_of_lt ia w.stage.lt) w.endV
  rw [w.copied w.row] at l
  exact Nat.lt_of_le_of_lt l (P.lt w.stage.live.pos 1)

theorem GateSource.visible (w : GateSource P x Y C G d) (hs : G.top=1)
    (l : Slot P Q (G.root-1) h (G.root-1+d*G.w) (G.root-1)) :
    Pre (P.rowFront x G d) Q := by
  have c := (w.rowSeries hs).cut
  have n := c.size
  rw [w.len] at n
  have e := w.stage.live.pos
  have t := w.endV
  have k := l.keep (x-(G.root-1+d*G.w))
  rw [Nat.add_sub_of_le (by omega : G.root-1+d*G.w≤x),
    show G.root-1+(x-(G.root-1+d*G.w))=(P.rowFront x G d).n by omega] at k
  have z := c.flip.trans k
  have a := z.exact_prefix rfl
  rw [a];exact Q.take_pre _

end BM.Table
