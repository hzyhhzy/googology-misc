import RiseRead
/-! The recognizer is sound and complete, with parameter round trips. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


namespace Whole

theorem advance' (w : Whole P a m (.more d b S) T) :
    Whole P (a+1) m S (T.push (a+1) b) := by
  refine ⟨w.advance,?_⟩
  rw [w.size,Spine.span];omega

theorem stair (w : Whole P a m S T) (hi : a ≤ i) (hi' : i+1 < P.n) :
    P.control i < P.control (i+1) ∧ Head P (i+1) i (P.control (i+1)) := by
  induction S generalizing a T with
  | tip d b =>
    have n := w.size
    rw [Spine.span] at n
    rw [show i=a by omega,w.first.ctrl w.pos]
    exact ⟨w.lower,w.first⟩
  | more d b S ih =>
    by_cases f : i=a
    · rw [f,w.first.ctrl w.pos]
      exact ⟨w.lower,w.first⟩
    exact ih w.advance' (by omega)

theorem scan (w : Whole P a m S T) (mp : P.Marked) : cut P (a+1) = S.mass := by
  have u := w.legal.mass_pos
  have low : S.mass ≤ cut P (a+1) := by
    apply (cut_iff mp (by omega) u).mpr
    rw [w.size]
    exact w.inner u (Nat.le_refl _)
  have v := cut_iff mp (by omega : 0 < a+1) (by omega : 0 < S.mass+1)
  have eq : P.p P.n (S.mass+1) ≤ a := by
    rw [w.size,w.back (by omega : S.mass < S.mass+1)]
    exact w.track.le _
  omega

theorem recover (w : Whole P a m S T) (mp : P.Marked) :
    readSpine P a (S.span-2) = S := by
  induction S generalizing a T with
  | tip d b =>
    have u := w.scan mp
    rw [cut_add,show a+1+1=P.n by rw [w.size,Spine.span],cut_last mp w.live.npos,Spine.mass] at u
    rw [Spine.span,show 2-2=0 by rfl,readSpine,w.first.ctrl w.pos,
      show count P (a+1)=b by omega]
    rfl
  | more d b S ih =>
    have u := w.scan mp
    rw [cut_add,w.advance'.scan mp,Spine.mass] at u
    have hs := S.span_le
    rw [Spine.span,show S.span+1-2=S.span-2+1 by omega,readSpine,
      w.first.ctrl w.pos,show count P (a+1)=b by omega,ih w.advance']
    rfl

end Whole

namespace Plan.Valid
variable {C : Plan}

theorem pattern (w : C.Valid h) : Pattern (C.source h) := by
  have z : Whole (C.source h) 1 C.spine.depth C.spine (.run 1 C.initial) := w.seed.whole
  have u := z.tip
  refine ⟨by omega,z.firstRow,?_,fun _ hi hi' => z.stair hi hi'⟩
  rw [z.top,Tail.len_run,show (C.source h).control 2=C.spine.depth from z.first.ctrl Nat.one_pos]
  exact w.2

theorem readback (w : C.Valid h) : readPlan (C.source h) = C := by
  have z : Whole (C.source h) 1 C.spine.depth C.spine (.run 1 C.initial) := w.seed.whole
  have mp := w.ordinary.marked
  have x := cut_add (C.source h) 1
  rw [cut_first mp,z.scan mp,z.top,Tail.len_run] at x
  have y : count (C.source h) 1 = C.initial := by omega
  unfold readPlan
  rw [source_n,show 1+C.spine.span-3=C.spine.span-2 by omega,z.recover mp,y]

theorem accepted (w : C.Valid h) : recognize (C.source h) = some C := by
  rw [recognize,if_pos (detect_iff.mpr w.pattern),w.readback]

end Plan.Valid

theorem recognize_iff {C : Plan} (mp : P.Marked) :
    recognize P = some C ↔ C.Valid h ∧ C.source h = P := by
  constructor
  · intro f
    unfold recognize at f
    split at f
    · rename_i e
      have w := detect_iff.mp e
      rw [←Option.some.inj f]
      exact ⟨w.fits mp,w.reconstruct mp⟩
    contradiction
  rintro ⟨v,rfl⟩
  exact v.accepted

end BM.Table.Rise
