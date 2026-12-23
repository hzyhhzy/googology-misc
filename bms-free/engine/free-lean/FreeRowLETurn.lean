import FreeRowLERule

namespace BM.Table.Free.RowLE
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

variable {E : Rules}
namespace Related

def Last (E : Rules) (f : Nat → Nat) (P Q : Table h) (g : Nat → Nat) :=
  Pair E f P.n (P.p P.n) (Q.p Q.n) g

theorem first (d : Related E f P Q) (l : P.Live) :
    ∃ g, Last E f P Q g ∧ g P.top ≤ Q.top ∧ Q.Live := by
  obtain ⟨g,b⟩ := d.col _ l.npos (Nat.le_refl _)
  have hp := l.pos
  rw [l.root_eq] at hp
  have cg : Last E f P Q g := by
    unfold Last
    rw [d.size] at b ⊢
    exact b
  have gr := Pair.pos cg _ l hp
  have eq := Pair.cells cg _ l hp
  have t : g P.top ≤ Q.top := by
    apply Classical.byContradiction; intro no
    have h := Nat.lt_of_not_le no
    rw [top_zero h] at eq
    omega
  exact ⟨g,cg,t,show 0 < Q.top by omega⟩

theorem lower (d : Related E f P Q) (l : P.Live)
    (b : Last E f P Q g) (lt : g P.top < Q.top) : Related E f P Q.lower := by
  have size := d.size
  have hq : Q.Live := (d.first l).choose_spec.2.2
  have hp := l.pos
  rw [l.root_eq] at hp
  refine ⟨by rw [hq.lower_n,size],?_⟩
  intro i hi hi'
  rcases Nat.eq_or_lt_of_le hi' with rfl|e
  · rw [size]
    unfold Last at b
    rw [size] at b
    refine ⟨g,b.pos,?_,b.rule,b.strict⟩
    intro r hr pr
    have pos : 0 < P.p P.n r := by rw [size];exact pr
    have u : r ≤ P.top := by
      apply Classical.byContradiction; intro no
      have h := Nat.lt_of_not_le no
      rw [top_zero h] at pos
      omega
    have t : g r < Q.top := by
      rcases Nat.eq_or_lt_of_le u with rfl|s
      · exact lt
      rw [size] at hp
      exact Nat.lt_trans (b.strict _ _ hr s pr hp) lt
    rw [hq.lower_last,seam,if_pos t,b.cells _ hr pr]
  have q : Q.lower.p i = Q.p i := funext (lower_old (by omega))
  rw [q]
  exact d.col _ hi hi'

theorem drop (d : Related E f P Q) : Related E f P.drop Q.drop := by
  have e := d.size
  refine ⟨by rw [drop_n,drop_n,e],?_⟩
  intro i hi hi'
  rw [drop_n] at hi'
  have p : P.drop.p i = P.p i := funext (drop_p (by omega))
  have q : Q.drop.p i = Q.p i := funext (drop_p (by omega))
  rw [p,q]
  exact d.col _ hi (by omega)

/-- Track the old origin of every new cell, including the seam. -/
def labels (P : Table h) (f : Nat → Nat) (i : Nat) :=
  if i < P.n then f i else f (i-P.w)

theorem labels_move (l : P.Live) (f : Nat → Nat) (x : Nat) :
    labels P f (move P.root P.w x) = f x := by
  have := l.root_w
  by_cases c : x < P.root
  · rw [move_lt c,labels,if_pos (by omega : x < P.n)]
  rw [move_ge (by omega : P.root ≤ x),labels,if_neg (by omega : ¬x+P.w<P.n),
    Nat.add_sub_cancel]

theorem turn (d : Related E f P Q) (l : P.Live)
    (b : Last E f P Q g) (t : Q.top = g P.top) :
    Related E (labels P f) P.turn Q.turn ∧ Last E (labels P f) P.turn Q.turn g := by
  have hq : Q.Live := (d.first l).choose_spec.2.2
  unfold Last at b
  have pos := l.pos
  rw [l.root_eq] at pos
  have u : Q.root = P.root := by rw [hq.root_eq,l.root_eq,t,b.cells _ l pos]
  have hp := l.pos
  have root := l.root_eq
  have rw₁ := l.root_w
  have n := d.size
  have w : Q.w = P.w := by rw [Table.w,Table.w,u,n]
  have old : ∀ i, i < P.n → labels P f i = f i :=
    fun _ e => if_pos e
  refine And.intro ?_ ?tail
  case tail =>
    unfold Last
    rw [turn_n,turn_n,w]
    apply b.shift (F := move P.root P.w) (move_lt hp _)
    · rw [←move_ge (Nat.le_of_lt l.lt) P.w,labels_move l]
    · exact fun _ _ _ => labels_move l _ _
    · exact fun r _ => l.turn_copy l.lt (Nat.le_refl _) r
    intro r _
    rw [show Q.n + P.w = Q.n + Q.w by rw [w],hq.turn_copy hq.lt (Nat.le_refl _),u,w]
  refine ⟨by rw [turn_n,turn_n,w,n],?_⟩
  intro i hi hi'
  rw [turn_n] at hi'
  rcases Nat.lt_trichotomy i P.n with x|x|x
  · obtain ⟨m,D⟩ := d.col i hi (by omega)
    refine ⟨m,?_⟩
    apply D.shift (F := id) rfl (old _ x)
    · intro r _ _
      exact old _ (Nat.lt_of_le_of_lt (P.le _ r) x)
    · exact fun r _ => turn_old x r
    · exact fun r _ => turn_old (by omega) r
  · subst i
    have height : 0 < P.p P.n P.top := by rw [←root];exact hp
    obtain ⟨_,a⟩ := d.col _ hp (Nat.le_of_lt l.lt)
    have fg : labels P f P.n = f P.root := by
      rw [labels,if_neg (Nat.lt_irrefl _),show P.n-P.w=P.root by omega]
    have s := b.splice a l height root.symm fg
      (fun r _ _ _ => old _ (P.lt hi r))
      (fun r _ _ _ => old _ (Nat.lt_trans (P.lt hp r) l.lt))
    have p : P.turn.p P.n = P.seam := funext l.turn_seam
    have q : Q.turn.p P.n = Q.seam := by rw [n]; exact funext hq.turn_seam
    rw [p,q]
    unfold seam
    rw [t,u]
    exact s
  let j := i - P.w
  have hj : P.root < j := by unfold j;omega
  have hj' : j ≤ P.n := by unfold j;omega
  obtain ⟨m,a⟩ := d.col _ (Nat.lt_trans hp hj) hj'
  refine ⟨m,?_⟩
  have e : i = j+P.w := by unfold j;omega
  apply a.shift (F := move P.root P.w) (move_lt hp _)
  · rw [e,←move_ge (Nat.le_of_lt hj) P.w,labels_move l]
  · exact fun _ _ _ => labels_move l _ _
  · intro r _
    rw [e,l.turn_copy hj hj']
  intro r _
  rw [e,←w,hq.turn_copy (by omega : Q.root < j) (by omega),u,w]

end Related
end BM.Table.Free.RowLE
