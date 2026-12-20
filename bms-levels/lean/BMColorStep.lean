import BMLabels
/-! Copying below the anchor removes exactly the old labels between
the anchor and the beginning of the current block. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}
variable {c' : Nat → Nat} {L' : Nat → Nat → Prop}


structure ColorStep (O P Q X Z C G : Table h) (d a s p q : Nat) (c : Nat → Nat)
    (L : Nat → Nat → Prop) (c' : Nat → Nat) (L' : Nat → Nat → Prop) : Prop
    extends Edit P Q X Z C G d a s p q where
  pastLabels : Labels O P c L
  keep : ∀ ⦃i⦄, i ≤ a → c' i = c i ∧ L' i = L i
  copy : ∀ ⦃i⦄, a < i → i ≤ q → c' i = c (i+d*G.w) ∧
    L' i = fun t => L (i+d*G.w) t ∧ (L (G.root+d*G.w) t → L G.root t)
  shift : ∀ ⦃u⦄, 0 < u → c' (q+u) = c (p+u) ∧ L' (q+u) = L (p+u)

theorem Edit.coloring (w : Edit P Q X Z C G d a s p q) (old : Labels O P c L) :
    ∃ c' L', ColorStep O P Q X Z C G d a s p q c L c' L' := by
  have le := w.slot.right
  refine ⟨fun i => if i ≤ a then c i else if i ≤ q then c (i+d*G.w) else c (p+(i-q)),
    fun i => if i ≤ a then L i else if i ≤ q then
      fun t => L (i+d*G.w) t ∧ (L (G.root+d*G.w) t → L G.root t) else L (p+(i-q)),
    w,old,?_,?_,?_⟩
  · intro i hi;simp [hi]
  · intro i hi hi';simp [Nat.not_le_of_lt hi,hi']
  intro u hu
  simp [show ¬q+u ≤ a by omega,show ¬q+u ≤ q by omega]

namespace ColorStep

theorem mid (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : a < i) (hi' : i ≤ q) :
    1 < G.top ∧ a = G.root ∧ G.root < i ∧ i+d*G.w ≤ X.n := by
  rcases w.kind with ⟨_,_,_,_,eq,_⟩|⟨_,_,_,_,eq,_⟩
  · omega
  have := w.width;omega

theorem under (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : a < i) (hi' : i ≤ q) :
    Chain P 1 (i+d*G.w) (G.root+d*G.w) := by
  obtain ⟨_,_,_,lim⟩ := w.mid hi hi'
  exact w.original.forest w.beginX.le (w.trailTo.pre w.beginX (Nat.le_refl _)) (by omega) lim

theorem over (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hs : 1 < G.top) :
    Chain P 1 (G.root+d*G.w) G.root := (w.escape hs).pre w.beginX w.hv

theorem subs (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : a < i) (hi' : i ≤ q) :
    Sub (L G.root) (L (G.root+d*G.w)) ∧
    Sub (L (G.root+d*G.w)) (L (i+d*G.w)) ∧
    Sub (L G.root) (L' i) ∧ Sub (L' i) (L (i+d*G.w)) := by
  obtain ⟨hs,_,_,lim⟩ := w.mid hi hi'
  have l := (w.pastLabels.ancestor w.hv' (w.over hs)).2
  have r := (w.pastLabels.ancestor (Nat.le_trans lim w.beginX.le) (w.under hi hi')).2
  rw [(w.copy hi hi').2]
  exact ⟨l,r,fun _ b => ⟨r (l b),fun _ => b⟩,fun _ b => b.1⟩

theorem valid (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : i ≤ Q.n) : Label O (c' i) (L' i) := by
  have o := w.pastLabels
  rcases Nat.lt_or_ge a i with lt|le
  · rcases Nat.lt_or_ge q i with tail|mid
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt tail)
      obtain ⟨eq,bit⟩ := w.shift (by omega : 0 < u)
      rw [eq,bit]
      exact o.valid (by have := w.slot.size;omega)
    obtain ⟨hs,_,large,lim⟩ := w.mid lt mid
    have hx := Nat.le_trans lim w.beginX.le
    have v := o.valid hx
    obtain ⟨eq,bit⟩ := w.copy lt mid
    rw [eq,bit]
    refine ⟨v.bound,fun _ e => v.member e.1,fun pos => ⟨v.last pos,?_⟩,?_⟩
    · intro b
      have e := ((o.valid w.hv').member b).2.le
      have l := (o.below hx (w.under lt mid) (by omega)).1
      omega
    intro t ht c he
    exact ⟨v.first ht c he,fun b => o.roots w.hv' (w.over hs) w.live.pos b he⟩
  rw [(w.keep le).1,(w.keep le).2]
  exact o.valid (Nat.le_trans le (Nat.le_trans w.slot.left w.slot.le))

end ColorStep
end BM.Table
