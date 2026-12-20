import BMReady
/-!
The ordinal argument appears only as a proof of nonemptiness.
No ordinal comparisons or search limits are part of the executable
procedure. The first phase of the fast variant restarts on overflow.
-/
namespace BM.Table
set_option autoImplicit false
variable {h n m i j k W : Nat} {P Q X Y O U V : Table h} {sparse fixed : Bool}


theorem failB [R : Rank h] (b : ¬P.standardB = true) : ¬P.Standard :=
  fun s => b (standardB_iff.mpr s)

theorem Ready.go (s : Ready O P) (r : Nonempty (Rank h)) (b : ¬P.standardB = true) :
    Ready O (P.advance true) ∧ (P.advance true).budget O.widthBound < P.budget O.widthBound := by
  obtain ⟨R⟩ := r
  obtain ⟨s',p⟩ := s.next (failB b)
  exact ⟨s',p.bigger.budget s'.bound⟩

theorem Ordinary.go_fast (o : P.Ordinary) (r : Nonempty (Rank h)) (b : ¬P.standardB = true)
    (hu : (P.advance false).n ≤ W) :
    (P.advance false).Ordinary ∧ (P.advance false).budget W < P.budget W := by
  obtain ⟨R⟩ := r
  have p := fast_progress o (failB b)
  exact ⟨p.ordinary,p.bigger.budget hu⟩

def referenceLoop (r : Nonempty (Rank h)) (O P : Table h) (s : Ready O P) : Table h :=
  if b : P.standardB = true then P
  else referenceLoop r O (P.advance true) (s.go r b).1
termination_by P.budget O.widthBound
decreasing_by exact (s.go r b).2

def fastLoop (r : Nonempty (Rank h)) (W : Nat) (P : Table h) (o : P.Ordinary) :
    Option (Table h) :=
  if b : P.standardB = true then some P
  else if u : (P.advance false).n ≤ W then fastLoop r W (P.advance false) (o.go_fast r b u).1
  else none
termination_by P.budget W
decreasing_by exact (o.go_fast r b u).2

variable [R : Rank h]
include R in
theorem referenceLoop_steps (r : Nonempty (Rank h)) (s : Ready O P) :
    (referenceLoop r O P s).Standard ∧ ∃ n, Steps true W P (referenceLoop r O P s) n := by
  induction P, s using referenceLoop.induct r O with
  | case1 P s b =>
    rw [referenceLoop,dif_pos b];exact ⟨standardB_iff.mp b,0,.done _⟩
  | case2 P s b ih =>
    rw [referenceLoop,dif_neg b]
    obtain ⟨ok,n,d⟩ := ih
    exact ⟨ok,n+1,.step (failB b) (.inl rfl) d⟩

include R in
theorem fastLoop_steps (r : Nonempty (Rank h)) (W : Nat) (o : P.Ordinary) :
    ∃ Q n, Steps false W P Q n ∧
      ((Q.Standard ∧ fastLoop r W P o = some Q) ∨
       (¬Q.Standard ∧ W < (Q.advance false).n ∧ fastLoop r W P o = none)) := by
  induction P, o using fastLoop.induct r W with
  | case1 P o b =>
    rw [fastLoop,dif_pos b];exact ⟨_,0,.done _,.inl ⟨standardB_iff.mp b,rfl⟩⟩
  | case2 P o b u ih =>
    rw [fastLoop,dif_neg b,dif_pos u]
    obtain ⟨Q,n,s,e⟩ := ih
    exact ⟨Q,n+1,.step (failB b) (.inr u) s,e⟩
  | case3 P o b u =>
    rw [fastLoop,dif_neg b,dif_neg u]
    exact ⟨_,0,.done _,.inr ⟨failB b,Nat.lt_of_not_ge u,rfl⟩⟩

end BM.Table
