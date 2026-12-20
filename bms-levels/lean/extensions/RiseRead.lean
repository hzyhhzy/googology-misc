import RiseCounts
/-! The finite recognizer and its parameter extraction. -/
namespace BM.Table.Rise
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q c : Nat} {P Q U V X Y Z : Table h}
variable {S : Spine} {T U₀ : Tail}


structure Pattern (P : Table h) : Prop where
  size : 3 ≤ P.n
  last : P.p P.n 1 = P.n-1
  limit : P.top ≤ P.control 2
  head : ∀ ⦃i⦄, 0 < i → i+1 < P.n →
    P.control i < P.control (i+1) ∧ Head P (i+1) i (P.control (i+1))

def detect (P : Table h) : Bool :=
  decide (3 ≤ P.n ∧ P.p P.n 1 = P.n-1 ∧ P.top ≤ P.control 2) &&
  (List.range (P.n-2)).all fun k =>
    let i := k+1
    let d := P.control (i+1)
    decide (P.control i < d) &&
    (List.range h).all fun r => P.p (i+1) (r+1) == (if r+1 ≤ d then i else 0)

theorem detect_iff : detect P = true ↔ Pattern P := by
  simp only [detect,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨⟨size,last,top⟩,all⟩
    refine ⟨size,last,top,?_⟩
    intro i hi hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have z := all i (by omega)
    refine ⟨z.1,?_⟩
    intro r hr
    by_cases g : h < r
    · rw [P.above g,if_neg (by have := P.control_le (i.succ+1);omega :
        ¬r ≤ P.control (i.succ+1))]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    exact z.2 r (by omega)
  intro w
  refine ⟨⟨w.size,w.last,w.limit⟩,?_⟩
  intro i hi
  have e := w.head (by omega : 0 < i+1) (by omega)
  exact ⟨e.1,fun _ _ => e.2 (Nat.succ_pos _)⟩

def readSpine (P : Table h) : Nat → Nat → Spine
| a, 0 => .tip (P.control (a+1)) (count P (a+1))
| a, k+1 => .more (P.control (a+1)) (count P (a+1)) (readSpine P (a+1) k)

def readPlan (P : Table h) : Plan :=
  ⟨readSpine P 1 (P.n-3),count P 1⟩

def recognize (P : Table h) : Option Plan :=
  if detect P then some (readPlan P) else none

@[simp] theorem read_depth (P : Table h) (a k : Nat) :
    (readSpine P a k).depth = P.control (a+1) := by cases k <;> rfl

@[simp] theorem read_span (P : Table h) (a k : Nat) :
    (readSpine P a k).span = k+2 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [readSpine,Spine.span,ih]

namespace Pattern

theorem count_pos (w : Pattern P) (mp : P.Marked) (e : a+2 = P.n) :
    0 < count P (a+1) := by
  have n := w.size
  have c := cut_last mp (by omega)
  have t := cut_add P (a+1)
  have s := (cut_iff mp (by omega : 0 < a+1) Nat.one_pos).mpr (by rw [w.last];omega)
  rw [show a+1+1 = P.n by omega,c] at t;omega

theorem legal (w : Pattern P) (mp : P.Marked) (ha : 0 < a) (e : a+k+2 = P.n) :
    (readSpine P a k).Legal h := by
  induction k generalizing a with
  | zero =>
    have he := (w.head ha (by omega)).1
    rw [readSpine,Spine.Legal]
    exact ⟨by omega,P.control_le _,w.count_pos mp (by omega)⟩
  | succ k ih =>
    have he := (w.head ha (by omega)).1
    rw [readSpine,Spine.Legal,read_depth]
    exact ⟨by omega,(w.head (by omega : 0 < a+1) (by omega)).1,ih (by omega) (by omega)⟩

theorem mass (mp : P.Marked) (e : a+k+2 = P.n) :
    (readSpine P a k).mass = cut P (a+1) := by
  induction k generalizing a with
  | zero =>
    rw [readSpine,Spine.mass,cut_add P (a+1),show a+1+1=P.n by omega,cut_last mp (by omega)]
    omega
  | succ k ih =>
    rw [readSpine,Spine.mass,ih (by omega : a+1+k+2=P.n),←cut_add]

theorem fits (w : Pattern P) (mp : P.Marked) : (readPlan P).Valid h := by
  have n := w.size
  have e : 1+(P.n-3)+2 = P.n := by omega
  refine ⟨w.legal mp Nat.one_pos e,?_⟩
  change (readSpine P 1 (P.n-3)).mass + count P 1 ≤ (readSpine P 1 (P.n-3)).depth
  rw [mass mp e,←cut_add,cut_first mp,read_depth]
  exact w.limit

theorem cells (w : Pattern P) (mp : P.Marked) (ha : 0 < a) (e : a+k+2 = P.n)
    (rem : Remainder P a T) (hi : 0 < i) (hi' : i ≤ k+2) (hr : 0 < r) :
    P.p (a+i) r = (readSpine P a k).raw a T i r := by
  induction k generalizing a T i with
  | zero =>
    rw [readSpine,Spine.raw]
    by_cases f : i=1
    · rw [if_pos f,f];exact (w.head ha (by omega)).2 hr
    rw [if_neg f,rem.more mp _ hr,show a+i=P.n by omega,show a+1+1=P.n by omega,
      cut_last mp (by omega),Nat.zero_add]
  | succ k ih =>
    rw [readSpine,Spine.raw]
    by_cases f : i=1
    · rw [if_pos f,f];exact (w.head ha (by omega)).2 hr
    rw [if_neg f,show a+i=a+1+(i-1) by omega]
    exact ih (by omega) (by omega) (rem.more mp) (by omega) (by omega)

theorem reconstruct (w : Pattern P) (mp : P.Marked) :
    (readPlan P).source h = P := by
  have c := w.fits mp
  have n := w.size
  have eq : 1+(P.n-3)+2 = P.n := by omega
  have len : (readPlan P).spine.span = P.n-3+2 := read_span _ _ _
  apply Table.ext (by rw [Plan.source_n,len];omega)
  intro i hi hi' r hr _
  rw [Plan.source_n,len] at hi'
  by_cases f : i = 1
  · subst i
    have := ((readPlan P).source h).lt Nat.one_pos r
    have := P.lt Nat.one_pos r
    omega
  have h₀ : 0 < i-1 := by omega
  have f₁ := c.work.cells h₀ (by rw [len];omega) hr
  have f₂ := w.cells mp Nat.one_pos eq (begin_tail mp) h₀ (by omega) hr
  rw [Nat.add_sub_of_le hi] at f₁ f₂
  exact f₁.trans f₂.symm

end Pattern
end BM.Table.Rise
