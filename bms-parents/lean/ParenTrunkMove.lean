import ParenStand
/-!
Moving the active part to the right of a larger background
preserves its two possible controllers and the head test.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Trunk

theorem cuts (w : Trunk X n u m) : u≤X.root ∧ (u=X.root → m≤X.top) := by
  have := w.lt;have := w.kind;omega

theorem moved (w : Trunk X n u m) (e : Rebase X Y (n-1) p f)
    (my : Y.Marked) : Trunk Y (p+1) (f u) m := by
  have l := w.lt
  have y := w.start
  have o := e.old (by omega : u≤n-1)
  have h0 := e.length
  have j : n-1<X.n := by omega
  have h1 : f n=p+1 := by rw [e.place (by omega : n-1<n) y];omega
  refine ⟨my,e.pos w.pos (by omega),w.high,by omega,by omega,?_,?_,?_,?_⟩
  · rw [←h1,e.exact (by omega : n-1<n) y 1 (by omega),w.head]
  · intro i hi iy
    let x := n-1+(i-p)
    have b : n<x := by unfold x;omega
    have c : x≤X.n := by unfold x;omega
    have ix : f x=i := by rw [e.place (by omega) c];unfold x;omega
    rw [←ix,e.exact (by omega : n-1<x) c 1 (by omega),←h1]
    exact e.weak (w.inner b c) (Nat.le_trans (X.le x 1) c)
  · intro i r hi iy hr l0
    let x := n-1+(i-p)
    have b : n≤x := by unfold x;omega
    have c : x≤X.n := by unfold x;omega
    have ix : f x=i := by rw [e.place (by omega) c];unfold x;omega
    rw [←ix,e.exact (by omega : n-1<x) c _ hr] at l0 ⊢
    have a : X.p x r<n := Nat.lt_of_not_ge fun g =>
      Nat.not_le_of_lt l0 (h1 ▸ e.weak g (Nat.le_trans (X.le x r) c))
    rcases w.only b c hr a with low|⟨eq,v⟩
    · exact .inl (e.mono low (by omega))
    exact .inr ⟨congrArg f eq,v.imp_left fun h => by rw [h,e.zero]⟩
  rw [e.top_eq j,←e.root_eq j w.live]
  rcases w.kind with d|d
  · exact .inl ⟨d.1,by rw [d.2]⟩
  exact .inr ⟨d.1,by rw [d.2,h1]⟩

theorem movedHead (w : Trunk X n u m) (e : Rebase X Y (n-1) p f)
    (head : X.p n r=u) (hr : 0<r) : Y.p (p+1) r=f u := by
  have := w.lt
  have j : f n=p+1 := by rw [e.place (by omega : n-1<n) w.start];omega
  rw [←j,e.exact (by omega : n-1<n) w.start r hr,head]

end Trunk

theorem Stand.stock (w : Stand Q U V a b m)
    (e : Rebase X U (n-1) p f) (t : Trunk X n u m) (eq : f u=a) :
    Rebase X V (n-1) (p+(b-a)) (move a (b-a) ∘ f) := by
  have l := e.old (by have := t.lt;omega : u≤n-1)
  exact e.slide w.slide (by omega)

end BM.Table
