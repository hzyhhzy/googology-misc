import ParenContextLower
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem firstWitness {F : Nat → Prop} (w : ∃ x, F x) :
    ∃ x, F x ∧ ∀ y, y<x → ¬F y := by
  obtain ⟨x,h⟩ := w
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ y, y<x ∧ F y
    · obtain ⟨y,l,b⟩ := e;exact ih y l b
    exact ⟨x,h,fun y l t => e ⟨y,l,t⟩⟩

theorem UsesAfter.receipt (v : UsesAfter X u i p) (mx : X.Marked) (wall : Wall X i p) :
    ∃ a z, u<a ∧ a≤i ∧ Receipt X a 1 p z ∧ p+z≤X.n := by
  have ip := wall.base
  obtain ⟨x,⟨hx,hn,l,e⟩,first⟩ := firstWitness (v.first mx ip wall)
  refine ⟨X.p x 1,x-p,l,e,⟨by omega,by omega,by omega,by omega,?_,by intros;omega,
    by rw [Nat.add_sub_of_le (by omega : p≤x)]⟩,by omega⟩
  intro j r hj h hr hp
  obtain ⟨k,c,t,b,d⟩ := (mx.first (by omega : j≤X.n) hr).crossed
    (by omega : X.p j r<p+1) (by omega)
  have g := c.le
  have y := d.le
  have w := wall.edge (by omega : p<k) (by omega) (by omega)
  have a : X.p k 1≤u := Nat.le_of_not_gt (fun h =>
    first k (by omega) ⟨by omega,by omega,h,w⟩)
  exact .inl (by omega)

theorem Wall.receipt (v : Wall X a p) (mx : X.Marked) (ap : 0<a) (rm : 0<r)
    (used : ∃ j s, p<j ∧ j≤X.n ∧ r≤s ∧ X.p j s=a) :
    ∃ z, Receipt X a r p z ∧ p+z≤X.n := by
  obtain ⟨x,⟨s,hx,hn,rs,hit⟩,first⟩ := firstWitness used
  have aq := v.base
  have c := mx.mono hn (.one X s x) rs
  rw [hit] at c
  obtain ⟨j,b,hj,y⟩ := c.direct (by omega)
  have j0 := b.le
  have j1 : p<j := by
    by_cases u : j≤p
    · exact False.elim (v.stop hx hn hj u (mx.mono hn b rm))
    omega
  have e : j=x := Nat.le_antisymm j0 (Nat.le_of_not_gt (fun l =>
    first j l ⟨r,j1,by omega,Nat.le_refl _,y⟩))
  refine ⟨x-p,⟨ap,aq,rm,by omega,?_,?_,by
    rw [Nat.add_sub_of_le (by omega : p≤x),←e,y]⟩,by omega⟩
  · intro i t hi h hr hp
    rcases Nat.eq_or_lt_of_le (v.limit mx hi (by omega) hr hp) with l|l
    · exact .inr ⟨l,.inr (Nat.le_of_not_gt fun h' => first i (by omega)
        ⟨t,hi,by omega,by omega,l⟩)⟩
    exact .inl l
  intro t hr _ b
  exact v.limit mx (by omega) (by omega) hr b

theorem Wall.noUse (v : Wall X i p) (ui : u≤i) (no : ¬UsesAfter X u i p) :
    Wall X u p :=
  ⟨Nat.le_trans ui v.base,v.le,fun {x} hi hn he => Nat.le_of_not_gt
    (fun l => no ⟨x,1,hi,hn,Nat.le_refl _,l,v.edge hi hn he⟩)⟩

variable [R : Rank h]

theorem Piece.longBound (w : Piece P m t u i P.n d y z s) (v : Context P X m t u i)
    (use : UsesAfter X u i P.n ∨ ¬Capped X u m P.n) :
    X.stitch (P.prolong m t u d z s (P.capAt i m u)) P.n ≼ʳ X := by
  by_cases b : UsesAfter X u i P.n
  · obtain ⟨a,n,ua,ai,p,k⟩ := b.receipt v.mx v.det.wall
    exact w.contextLower v p k (Nat.le_of_lt ua) ai (fun _ => rfl)
      (by omega) (Nat.le_trans (Nat.le_of_lt v.high) v.height)
  have wall := v.det.wall.noUse (Nat.le_of_lt v.ui) b
  have e : ∃ j s, P.n<j ∧ j≤X.n ∧ m+1≤s ∧ X.p j s=u := by
    apply Classical.byContradiction;intro f
    exact use.resolve_left b (fun {j s} hj hn hs g => f ⟨j,s,hj,hn,hs,g⟩)
  obtain ⟨n,p,k⟩ := wall.receipt v.mx v.up (Nat.succ_pos _) e
  have hh : m+1≤h := by
    apply Nat.le_of_not_gt;intro he
    have hit := p.use
    rw [X.above he] at hit;have := v.up;omega
  exact w.contextLower v p k (Nat.le_refl _) (Nat.le_of_lt v.ui) (by omega) (by omega) hh

end BM.Table
