import BMHat
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


theorem Mask.comp (a : Mask P Q s f) (b : Mask Q U s g) : Mask P U s (g ∘ f) :=
  ⟨a.toEmb.comp b.toEmb,by rw [Function.comp_apply,a.last,b.last],
   fun _ hr => by rw [b.exact hr,a.exact hr];rfl⟩

theorem Offer.delay [R : Rank h] (w : Offer Y X s k) (my : Y.Marked) (mp : P.Marked)
    (mv : V.Marked) (m : Mask Y P s f) (e : Mask (X.take Y.n) A s f)
    (b : Delay A P.lower (P.pump j).lower P.n s (j*P.w) P.top)
    (rb : Rebase X V Y.n (P.pump j).n (move P.n (j*P.w) ∘ f))
    (bg : V.take (P.pump j).n = A.hat (P.pump j).lower s) :
    V ≺ʳ P := by
  have lp := m.live w.live m.last
  have l := lp.pump j
  have mt := mp.pump lp j
  have same : SameLow A P s := b.same.trans (lp.low_common b.high)
  cases w with
  | @direct Y X s k hi hk eq path =>
    rw [eq] at e
    have first := b.emb (m.recover hi mp e same)
    obtain ⟨F,up,old⟩ := m.repair hi mp hk j
    apply Weak.thenBelow _ ((expand_below l.npos k).thenWeak (lp.pump_eq j).1)
    have ly : Y.Live := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    apply rb.cover_desc (my.expand k) mv (mt.expand k) (eq.trans (ly.take_term hk).symm)
      (ly.longer hk) path (by rw [bg];exact first.extend (l.lower_pre hk) :
        Emb (V.take (P.pump j).n) ((P.pump j).expand k) id) up
    · exact fun _ h => (old _ h).symm
    intro big
    have he := old _ (Nat.le_refl _)
    rw [Function.comp_apply,m.last,move_self,←lp.pump_n] at he
    rw [←he];exact up.mono (Nat.lt_succ_self _) big
  | @lower Y X s k hi next =>
    obtain ⟨up,endF⟩ := m.first hi mp
    let B := Y.lower.clad P.lower s f
    have d : Delay B P.lower (P.pump j).lower P.n s (j*P.w) P.top :=
      ⟨Y.lower.clad_low _ _ _,lp.lower_n,b.late,b.extra,b.high,b.bound⟩
    have mb := up.clad_marked endF s my.lower_table mp.lower_table
    have mc := d.marked mb mt.lower_table
    have me := (up.clad_mask endF s).comp d.mask
    have hi1 := Live.lower_n (P := Y) (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    have hn := d.n.trans (lp.pump_n j).symm
    have low := next.rank my.lower_table mc mv
      (by rw [hi1,hn];exact rb :
        Rebase X V Y.lower.n (B.hat (P.pump j).lower s).n (move P.n (j*P.w) ∘ f))
      me (by rw [hi1,hn,bg];exact e.comp b.mask)
        (by rw [hn,bg];exact b.low_same d)
    have ne := me.live next.live me.last
    have last := (d.emb (up.clad_emb endF s)).rank mt.lower_table
    exact (low.trans ((expand_desc ne.npos k).weak.trans last)).thenBelow
      (l.lower_below.thenWeak (lp.pump_eq j).1)

end BM.Table
