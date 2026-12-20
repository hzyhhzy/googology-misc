import BMPad
/-! Simultaneous transport of a last column with an altered low part.
Only rows above s must be attached by exact addresses. -/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q : Nat} {P Q U V A B C G X Y Z : Table h} {f g : Nat → Nat}


structure SameLow (P Q : Table h) (s : Nat) : Prop extends Common P Q where
  low : ∀ ⦃r⦄, r ≤ s → P.p P.n r = Q.p Q.n r

theorem SameLow.flip (w : SameLow P Q s) : SameLow Q P s :=
  ⟨w.toCommon.flip,fun _ hr => (w.low hr).symm⟩

theorem SameLow.trans (w : SameLow P Q s) (v : SameLow Q U s) : SameLow P U s :=
  ⟨w.toCommon.trans v.toCommon,fun _ hr => (w.low hr).trans (v.low hr)⟩

theorem SameLow.refl (P : Table h) (s : Nat) : SameLow P P s :=
  ⟨.refl _,fun _ _ => rfl⟩

theorem Live.low_common (l : P.Live) (hs : s < P.top) :
    SameLow P.lower P s :=
  ⟨(Fall.lower l).common.flip,fun _ hr => l.lower_low (Nat.lt_of_le_of_lt hr hs)⟩

structure Mask (P Q : Table h) (s : Nat) (f : Nat → Nat) : Prop extends Emb P Q f where
  last : f P.n = Q.n
  exact : ∀ ⦃r⦄, s < r → Q.p Q.n r = f (P.p P.n r)

def clad (P Q : Table h) (s : Nat) (f : Nat → Nat) :=
  build h Q.n fun i r => if i < Q.n ∨ r ≤ s then Q.p i r else f (P.p P.n r)

@[simp] theorem clad_n (P Q : Table h) (s : Nat) (f : Nat → Nat) : (P.clad Q s f).n = Q.n := rfl

theorem clad_fixed (P : Table h) (f : Nat → Nat) (hi : i ≤ Q.n) (e : i < Q.n ∨ r ≤ s) :
    (P.clad Q s f).p i r = Q.p i r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hi0 : i = 0
  · simp [hi0]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh]
  unfold clad
  rw [build_p hi (by omega) (by omega)]
  · rw [if_pos e]
  rw [if_pos e];exact Q.lt (by omega) _

theorem clad_low (P Q : Table h) (s : Nat) (f : Nat → Nat) : SameLow (P.clad Q s f) Q s :=
  ⟨⟨rfl,fun _ hi _ => clad_fixed P f (Nat.le_of_lt hi) (.inl hi)⟩,
   fun _ hr => clad_fixed P f (Nat.le_refl _) (.inr hr)⟩

theorem Emb.clad_exact (e : Emb P Q f) (endF : f P.n = Q.n) (hr : s < r) :
    (P.clad Q s f).p Q.n r = f (P.p P.n r) := by
  by_cases he : P.n = 0
  · rw [he,e.zero] at endF
    rw [he,P.zero,e.zero,←endF,Table.zero]
  by_cases hh : h < r
  · rw [above _ hh,above _ hh,e.zero]
  unfold clad
  rw [build_p (Nat.le_refl _) (by omega) (by omega)] <;>
    simp only [Nat.lt_irrefl, false_or,if_neg (Nat.not_le.mpr hr)]
  rw [← endF]
  exact e.mono (P.lt (by omega) _) (Nat.le_refl _)

theorem Emb.clad_mask (e : Emb P Q f) (endF : f P.n = Q.n) (s : Nat) :
    Mask P (P.clad Q s f) s f := by
  have c := P.clad_low Q s f
  refine ⟨⟨e.zero,e.bound,e.mono,?_⟩,endF,fun _ hr => e.clad_exact endF hr⟩
  intro i hi r hr
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst i
    rw [endF]
    apply Chain.step
    by_cases h : s < r
    · rw [e.clad_exact endF h];exact .refl _
    have t := e.next (Nat.le_refl _) r
    rw [endF] at t
    rw [clad_fixed P f (Nat.le_refl _) (.inr (by omega : r ≤ s))]
    by_cases hn : Q.n = 0
    · exact t.same (by intro i _ hi;rw [hn,Q.zero] at hi;omega)
    exact c.toCommon.flip.path (Q.lt (by omega) _) t
  exact c.toCommon.flip.path (by rw [← endF];exact e.mono h (Nat.le_refl _)) (e.hit hi r)

theorem Emb.clad_emb (e : Emb P Q f) (endF : f P.n = Q.n) (s : Nat) :
    Emb (P.clad Q s f) Q _root_.id := by
  refine ⟨rfl,Nat.le_refl _,fun h _ => h,?_⟩
  intro i hi r hr
  rw [clad_n] at hi
  by_cases h : i < Q.n ∨ r ≤ s
  · rw [clad_fixed P f hi h];exact .one _ _ _
  rw [show i=Q.n by omega,e.clad_exact endF (by omega : s < r)]
  have t := e.hit (Nat.le_refl _) r
  rw [endF] at t;exact t

theorem Mask.unique (m : Mask P Q s f) (l : Mask P U s f) (same : SameLow Q U s) : Q = U := by
  apply same.toCommon.eq
  intro r _
  rcases Nat.lt_or_ge s r with gt|le
  · rw [m.exact gt,l.exact gt]
  exact same.low le

theorem Mask.marked (e : Mask P Q s f) (mp : P.Marked) (mq : Q.drop.Marked)
    (low : ∀ r, 0 < r → r+1 ≤ s → Chain Q r (Q.p Q.n r) (Q.p Q.n (r+1))) :
    Q.Marked := by
  by_cases hn : Q.n = 0
  · have he : Q.drop = Q := by unfold Table.drop;apply take_all;omega
    rwa [he] at mq
  apply Marked.from_drop mq (by omega : 0 < Q.n)
  intro r hr _
  rcases Nat.lt_or_ge s (r+1) with gt|le
  · rw [e.exact gt]
    have c := e.next (Nat.le_refl _) r
    rw [e.last] at c
    exact c.trans (e.path (P.le _ _) (mp _ (Nat.le_refl _) _))
  exact low r hr le

theorem Emb.clad_marked (e : Emb P Q f) (endF : f P.n = Q.n) (s : Nat)
    (mp : P.Marked) (mq : Q.Marked) : (P.clad Q s f).Marked := by
  have eq := P.clad_low Q s f
  apply (e.clad_mask endF s).marked mp (by rw [eq.drop];exact mq.take _)
  intro r _ hr
  rw [eq.low hr,eq.low (by omega : r ≤ s)]
  exact (mq _ (Nat.le_refl _) _).same fun i hi hu =>
    eq.past (by rw [eq.len];by_cases hn : Q.n = 0
                · rw [hn,Q.zero] at hu;omega
                exact Nat.lt_of_le_of_lt hu (Q.lt (by omega) _)) _

end BM.Table
