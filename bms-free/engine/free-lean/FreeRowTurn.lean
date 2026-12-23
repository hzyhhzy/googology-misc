import FreeRowRule

namespace BM.Table.Free
set_option autoImplicit false
variable {h n i j k a b x y t r s m d u v z l : Nat} {P Q A B C : Table h}
variable {f g : Nat → Nat}

variable {E : Rules}
namespace Related

theorem first (d : Related E f P Q) (l : P.Live) :
    ∃ g, Pair E f P.n (P.p P.n) (Q.p Q.n) g ∧ Q.top = g P.top ∧
      Q.Live ∧ Q.root = P.root := by
  obtain ⟨g,b⟩ := d.col _ l.npos (Nat.le_refl _)
  have hp := l.pos
  rw [l.root_eq] at hp
  have cg : Pair E f P.n (P.p P.n) (Q.p Q.n) g := by
    rw [d.size] at b ⊢
    exact b
  have gr := cg.pos _ l hp
  have eq := cg.cells _ l hp
  have top : Q.top = g P.top := by
    apply Q.control_unique (.inr (by omega))
    intro t hgt
    by_cases z : Q.p Q.n t = 0
    · exact z
    obtain ⟨r,hr,pr,rfl⟩ := cg.onto t (by omega) (by omega)
    have k := (cg.bound l hr hp pr).mpr hgt
    rw [top_zero k] at pr
    omega
  have live : Q.Live := by rw [Live,top];exact gr
  exact ⟨g,cg,top,live,by rw [live.root_eq,l.root_eq,top,eq]⟩

theorem quiet (d : Related E f P Q) (l : ¬P.Live) : ¬Q.Live := by
  intro a
  have hn := a.npos
  have en := d.size
  obtain ⟨_,q⟩ := d.col _ (by omega : 0 < Q.n) (by omega)
  have hp := a.pos
  rw [a.root_eq] at hp
  obtain ⟨r,hr,pr,_⟩ := q.onto _ a hp
  rw [←en] at pr
  unfold Live at l
  rw [top_zero (by omega : P.top < r)] at pr
  omega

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

theorem turn (d : Related E f P Q) (l : P.Live) :
    Related E (labels P f) P.turn Q.turn := by
  obtain ⟨g,b,t,hq,u⟩ := d.first l
  have hp := l.pos
  have root := l.root_eq
  have rw₁ := l.root_w
  have n := d.size
  have w : Q.w = P.w := by rw [Table.w,Table.w,u,n]
  have old : ∀ i, i < P.n → labels P f i = f i :=
    fun _ e => if_pos e
  refine ⟨by rw [turn_n,turn_n,w,n],?_⟩
  intro i hi hi'
  rw [turn_n] at hi'
  rcases Nat.lt_trichotomy i P.n with x|x|x
  · apply (d.col i hi (by omega)).shift (F := id) rfl (fun _ a => a) (old _ x)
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
  have a := d.col _ (Nat.lt_trans hp hj) hj'
  have e : i = j+P.w := by unfold j;omega
  apply a.shift (F := move P.root P.w) (move_lt hp _) (fun x h => Nat.lt_of_lt_of_le h (move_low _ _ _))
  · rw [e,←move_ge (Nat.le_of_lt hj) P.w,labels_move l]
  · exact fun _ _ _ => labels_move l _ _
  · intro r _
    rw [e,l.turn_copy hj hj']
  intro r _
  rw [e,←w,hq.turn_copy (by omega : Q.root < j) (by omega),u,w]

end Related
end BM.Table.Free
