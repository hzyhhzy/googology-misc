import ParenChargedStep
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- Reuse the inserted prefix of a slide on the other side of a hinge.
If the slide starts at the hinge it must preserve all positive rows. -/
theorem Slide.transplant (w : Slide Y V a d s)
    (mx : X.Marked) (mv : V.Marked) (e : Hinge X Y b m p q)
    (h : 1<m) (ab : a≤b) (start : a=b → s=1) :
    ∃ U, Slide X U a d s ∧ U.Marked ∧ Hinge U V (b+d) m U.n V.n := by
  have pos := w.pos
  have bx := Nat.le_trans e.left e.le
  have yb := Nat.le_trans e.right e.ge
  have bv : b+d≤V.n := by rw [w.len];omega
  have eq : X.take (b-1)=Y.take (b-1) := take_same _ (by omega) (by omega)
    (fun x hx => e.past (by omega))
  let B := V.take (b+d-1)
  have len : B.n=b+d-1 := Nat.min_eq_left (by omega)
  have e0 : Emb (X.take (b-1)) B (move a d) := by
    rw [eq];apply (w.emb.pre (Y.take_pre _)).cut (V.take_pre _)
    rw [take_n,len];have := move_high a d (min (b-1) Y.n);omega
  let U := B.join X (b-1) (move a d)
  have j := e0.join (by omega : b-1≤X.n)
  have f : retarget (b-1) B.n (move a d)=move a d := by
    funext i
    by_cases l : i≤b-1
    · exact retarget_old l _ _
    rw [retarget_new (by omega : b-1<i),move_ge (by omega : a≤i)];omega
  rw [f] at j
  have bg : Pre B U := B.join_pre _ _ _
  have u : U.Marked := j.marked mx (by rw [join_take];exact mv.take _)
  have n : U.n=X.n+d := by unfold U;rw [join_n];omega
  have pr : ∀ ⦃x⦄, x<b+d → ∀ r, U.p x r=V.p x r :=
    fun {_} hx r => (bg.eq (by omega) r).symm.trans (V.take_p (by omega) _)
  have nr : ∀ ⦃x⦄, b≤x → x≤X.n → ∀ r, 0<r → U.p (x+d) r=move a d (X.p x r) := by
    intro x hx hn r hr
    have z := j.exact (by omega : b-1<x) hn r hr
    rw [move_ge (by omega : a≤x)] at z;exact z
  have edge : ∀ r, r<m → U.p (b+d) r=V.p (b+d) r := by
    intro r hr
    by_cases l : r=0
    · rw [l,base,base]
    rw [nr (Nat.le_refl _) bx _ (by omega),e.same (Nat.le_refl _) hr,w.row ab yb (by
      intro t;have := start (by omega);omega)]
  refine ⟨U,⟨pos,by omega,n,?_,?_,?_,?_⟩,u,.empty (by omega) bv ?_⟩
  · intro x r z
    by_cases g : r=0
    · rw [g,base,base]
    have y : x<b := by by_cases l : a=b; · have := start l;omega
                       omega
    rw [pr (by omega : x<b+d),w.old z,e.past y]
  · intro r hr
    rcases Nat.eq_or_lt_of_le ab with t|t
    · subst a;rw [nr (Nat.le_refl _) bx _ (by have := start rfl;omega),move_lt (X.lt pos _)]
    rw [pr (by omega : a+d<b+d),w.high hr,e.past t]
  · intro r hr
    apply (w.low hr).same
    intro x _ hx
    rcases Nat.eq_or_lt_of_le (by omega : x≤b+d) with t|t
    · subst x;exact edge _ (by have := start (by omega);omega)
    exact pr t _
  · intro x ax xn r
    by_cases l : r=0
    · rw [l,base,base,move_ge (by omega : a≤x-1)];omega
    rcases Nat.lt_or_ge x b with t|t
    · rw [pr (by omega : x+d<b+d),w.copy ax (by omega),e.past t]
    exact nr t xn _ (by omega)
  intro x r z
  rcases z with l|⟨rfl,hr⟩
  · exact pr l _
  exact edge _ (by omega)

end BM.Table
