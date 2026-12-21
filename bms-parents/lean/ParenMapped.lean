import ParenExchange
/-!
Transport a deletion to a larger background. A slide at
the first column after the background is allowed when it
preserves all positive rows.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {f g : Nat → Nat}

theorem Rebase.front_slide (e : Rebase P Q t a f) (s : Slide Q U u d m)
    (hu : u ≤ a+1) (hm : u=a+1 → m ≤ 1) :
    Rebase P U t (a+d) (move u d ∘ f) := by
  have hb := e.front
  have hw := e.length
  refine ⟨e.toEmb.comp s.emb,e.source,?_,by rw [s.len];omega,?_,?_⟩
  · exact Nat.le_trans (move_high _ _ _) (by omega)
  · intro i hi hi'
    rw [Function.comp_apply,e.place hi hi',move_ge (by omega)]
    omega
  intro i hi hi' r hr
  have := e.place hi hi'
  have lim : u ≤ f i := by omega
  rw [Function.comp_apply,move_ge lim,s.row lim (e.size hi') (by
    intro eq;have := hm (by omega);omega),e.exact hi hi' _ hr]
  rfl

theorem Rebase.interior (e : Rebase X P t a f) (hi : i ≤ X.n) :
    f i ≤ a ↔ i ≤ t := by
  refine ⟨fun h => ?_,fun h => e.old h⟩
  by_cases gt : t < i
  · have := e.place gt hi;omega
  omega

theorem Slot.mapTail (s : Slot X Y t h (t+k) t)
    (l : Rebase X P t a f) (r : Rebase Y Q t a g)
    (eq : P.take a = Q.take a) (same : ∀ i, i ≤ t → f i = g i) :
    Slot P Q a h (a+k) a := by
  have np := l.length
  have nq := r.length
  have n := s.size
  refine ⟨by omega,Nat.le_refl _,by have := s.le;omega,r.target,by omega,
    fun hi => common_initial eq hi.le _,?_⟩
  intro v hv hi i hr
  have old := s.tail hv (by omega) i hr
  rw [Nat.add_assoc,l.row (by omega : 0 < k+v) (by omega) hr,r.row hv (by omega) hr]
  rw [Nat.add_assoc] at old
  rcases old with ⟨e,sm⟩|⟨u,hu,e,eq⟩
  · rw [same _ sm.le,e]
    by_cases lo : i ≤ h
    · exact .fixed (.of_le (r.old (by rw [←e];exact sm.le)) lo)
    rw [Y.above (by omega : h < i),r.zero]
    exact .fixed (.zero _ _ _)
  have b := X.lt (by omega : 0 < t+(k+v)) i
  have c := Y.lt (by omega : 0 < t+v) i
  rw [e,Nat.add_assoc,eq,l.index (by omega : 0 < k+u) (by omega),r.index hu (by omega)]
  exact .inr ⟨u,hu,by omega,rfl⟩

theorem Rebase.fresh (e : Rebase X P t a f) (old : X.take t=Y.take t)
    (ty : t ≤ Y.n) : ∃ Q g, Rebase Y Q t a g ∧ P.take a=Q.take a ∧
      ∀ i, i ≤ t → f i=g i := by
  have b := e.background
  rw [old] at b
  have hn : (P.take a).n=a := Nat.min_eq_left e.target
  have y := b.join ty
  rw [hn] at y
  refine ⟨_,_,y,?_,fun _ hi => (retarget_old hi _ _).symm⟩
  have v := (P.take a).join_take Y t f
  rwa [hn,eq_comm] at v

end BM.Table
