import ParenProvision
/-!
Extend a shifted anchor by the rest of a table. The
low rows return to the old occurrence, the higher rows
are inherited exactly.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Slide.headAt (e : Slide X Y u d m) (hp : X.Marked)
    (mp : (Y.take (u+d)).Marked) : Y.Marked :=
  e.rebase.marked hp mp

theorem Slide.compose (e : Slide X Y u d m) (a : Slide Y Z (u+d) k m) :
    Slide X Z u (d+k) m := by
  refine ⟨e.pos,e.le,by rw [a.len,e.len,Nat.add_assoc],?_,?_,?_,?_⟩
  · intro i r h;rw [a.old (by omega : i<u+d ∨ i=u+d ∧ r<m),e.old h]
  · intro r hr;rw [←Nat.add_assoc,a.high hr,e.high hr]
  · intro r hr
    rw [←Nat.add_assoc]
    exact (a.low hr).trans ((e.low hr).same fun i _ hi =>
      a.old (by omega : i<u+d ∨ i=u+d ∧ r<m))
  intro i hi ix r
  rw [←Nat.add_assoc,a.copy (by omega : u+d<i+d) (by rw [e.len];omega),
    e.copy hi ix,move_move]

theorem Slide.zero (X : Table h) (hu : 0<u) (hx : u≤X.n) (m : Nat) : Slide X X u 0 m :=
  ⟨hu,hx,rfl,fun _ => rfl,fun _ => rfl,fun _ => .refl _,fun _ _ _ => by rw [move_zero,Nat.add_zero]⟩

theorem Slide.append (e : Slide (X.take u) P u d m) (ux : u≤X.n) :
    Slide X (P.join X u (move u d)) u d m := by
  have eq : (X.take u).n=u := Nat.min_eq_left ux
  have n := e.len
  rw [eq] at n
  have p := e.emb.join ux
  have a : retarget u P.n (move u d)=move u d := by
    funext i
    rcases Nat.lt_or_ge u i with l|l
    · rw [retarget_new l,move_ge (Nat.le_of_lt l)];omega
    exact retarget_old l _ _
  rw [a] at p
  have bg := P.join_pre X u (move u d)
  refine ⟨e.pos,ux,by rw [join_n];omega,?_,?_,?_,?_⟩
  · intro i r h;rw [←bg.eq (by omega : i≤P.n),e.old h,X.take_p (by omega : i≤u)]
  · intro r hr;rw [←bg.eq (by omega : u+d≤P.n),e.high hr,X.take_p (Nat.le_refl _)]
  · intro r hr;exact (e.low hr).pre bg (Nat.le_of_eq n.symm)
  intro i hi ix r
  by_cases hr : r=0
  · rw [hr,base,base,move_ge (by omega : u≤i-1)];omega
  have y := p.exact hi ix r (by omega)
  rw [move_ge (Nat.le_of_lt hi)] at y;exact y

theorem Slide.from_head (un : u≤X.n) (pos : 0<u) (n : P.n=u+d)
    (past : ∀ ⦃x r⦄, x<u ∨ x=u ∧ r<m → P.p x r=X.p x r)
    (high : ∀ ⦃r⦄, m≤r → P.p (u+d) r=X.p u r)
    (low : ∀ ⦃r⦄, r<m → Chain P r (u+d) u) :
    Slide (X.take u) P u d m := by
  have e : (X.take u).n=u := Nat.min_eq_left un
  refine ⟨pos,Nat.le_of_eq e.symm,by rw [e,n],?_,?_,fun h => low h,?_⟩
  · intro i r h;rw [X.take_p (by omega : i≤u),past h]
  · intro r h;rw [X.take_p (Nat.le_refl _),high h]
  intro i hi hu;omega

end BM.Table
