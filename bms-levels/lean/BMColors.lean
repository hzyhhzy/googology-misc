import BMColorStep
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}
variable {c' : Nat → Nat} {L' : Nat → Nat → Prop}


namespace ColorStep

theorem revive (w : ColorStep O P Q X Z C G d a s p q c L c' L') (l : Link a s p q r i j) :
    c' j = c i ∧ L' j = L i := by
  rcases l with ⟨rfl,h⟩|⟨u,hu,rfl,rfl⟩
  · exact w.keep h.le
  exact w.shift hu

theorem mid_parent (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : a < i) (hi' : i ≤ q) :
    c' (Q.p i 1) < c' i ∧ Sub (L' (Q.p i 1)) (L' i) := by
  obtain ⟨hs,ea,lo,hx⟩ := w.mid hi hi'
  have lt := Q.lt (by omega : 0 < i) 1
  have up := Nat.le_trans hx w.beginX.le
  have v := w.pastLabels
  obtain ⟨le,path⟩ := w.first_copy lo (Nat.le_trans hi' w.span.2.2.2)
  obtain ⟨eq,bit⟩ := w.copy hi hi'
  rcases Nat.eq_or_lt_of_le le with e|l
  · have ka := w.keep (by omega : Q.p i 1 ≤ a)
    rw [ka.1,ka.2,←e,eq]
    exact ⟨(v.below up ((w.under hi hi').trans (w.over hs)) (by omega)).1,
      (w.subs hi hi').2.2.1⟩
  obtain ⟨old,earlier⟩ := w.copy (by omega : a < Q.p i 1) (by omega)
  obtain ⟨less,inc⟩ := v.below up path (by omega)
  rw [eq,bit,old,earlier]
  exact ⟨less,fun _ e => ⟨inc e.1,e.2⟩⟩

theorem parent (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : 0 < i) (hi' : i ≤ Q.n) :
    c' (Q.p i 1) < c' i ∧ Sub (L' (Q.p i 1)) (L' i) := by
  rcases Nat.lt_or_ge a i with gt|le
  · rcases Nat.lt_or_ge q i with tail|mid
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt tail)
      have du : 0 < u := by omega
      obtain ⟨par,lp⟩ := w.revive (w.slot.tail du hi' 1 (by omega))
      obtain ⟨child,lc⟩ := w.shift du
      rw [par,lp,child,lc]
      exact w.pastLabels.parent (by omega) (by have := w.slot.size;omega)
    exact w.mid_parent gt mid
  obtain ⟨par,lp⟩ := w.keep (Nat.le_trans (Q.le i 1) le)
  obtain ⟨child,lc⟩ := w.keep le
  rw [par,lp,child,lc,←w.slot.fixed (.of_le le w.one)]
  exact w.pastLabels.parent hi (Nat.le_trans le (Nat.le_trans w.slot.left w.slot.le))

theorem bridge (w : ColorStep O P Q X Z C G d a s p q c L c' L') (hi : a < i) (hi' : i ≤ q) (hu : 0 < u)
    (hv : q+u ≤ Q.n) : ¬Sub (L' (q+u)) (L' i) := by
  intro inc
  let j := p+u
  have j' : j ≤ P.n := by unfold j;have := w.slot.size;omega
  have old := w.pastLabels
  obtain ⟨hs,_,_,hx⟩ := w.mid hi hi'
  rw [(w.shift hu).2] at inc
  by_cases gt : i+d*G.w < j
  · exact old.distinct gt j' (inc.trans (w.subs hi hi').2.2.2)
  have b := w.branch hs
  obtain ⟨pj,hb⟩ := w.inner_path hs (by unfold j;omega : p < j) (by omega)
  have pv := b.path.squeeze (w.trailTo.pre w.beginX (Nat.le_refl _)) hb
  have l1 := (old.ancestor j' pj).2
  have l2 := (old.ancestor w.hv' pv).2
  rw [(w.copy hi hi').2] at inc
  exact old.distinct b.gt (Nat.le_trans hb w.hv')
    (fun _ z => (inc (l1 z)).2 (l2 z))

end ColorStep
end BM.Table
