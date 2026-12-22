import HardyRecord

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
open Upper.Parts
variable {T : Parts D R} {v w : List (A × O)}
variable {g : A → ℕ}

/-- The charge g for one assembly step must leave room in f
for either the numerical bill or one proper replacement. -/
structure Enough (T : Parts D R) (f g : A → ℕ) : Prop where
  base : ∀ x, 3*T.size x + g x + 7 ≤ f x
  part : ∀ x y, T.part y x → f y + g x + 4 ≤ f x

structure Account (T : Parts D R) (γ : O) (M : P.Pt → ℕ) (f g : A → ℕ) where
  h : Record T γ M f
  value : O
  d : ℕ
  fits : h.budget ≤ d
  small : value < κo (j+2)
  ready : Sized (Record.joined T γ M f) R γ Record.amount g h (raw h.log) value d

namespace Account
variable (q : Account T γ M f g)

theorem scale : Scale γ j (P.names q.h.pt) q.h.time q.value :=
  q.h.window.scaled q.ready.name q.small

theorem level : j+2 ≤ q.d := q.h.level.trans q.fits

theorem time : Short q.d q.h.time := q.h.time_le.more q.fits

theorem spent_size : Short q.d (spent q.h.log) := q.h.paid.sum.more q.fits

def price (s : P.Pt) (x : A) := max (q.d+4) (M s)+f x
def reserve (s : P.Pt) (x : A) := q.price s x - (g x + 4)

theorem room (u : Enough T f g) (s : P.Pt) (x : A) :
    q.d + 3*T.size x + 3 ≤ q.reserve s x ∧ M s ≤ q.reserve s x ∧
    q.reserve s x + g x + 4 ≤ q.price s x := by
  have h := u.base x
  unfold reserve price
  omega

theorem smaller (u : Enough T f g) (s : P.Pt) (p : T.part y x) :
    q.price s y ≤ q.reserve s x := by
  have h := u.part _ _ p
  unfold reserve price
  omega

def endRank := ψ j (q.h.time + extra j q.value)
def nextCap (x : A) := ψ j (q.h.time + bill j q.value (T.size x))

def Allows (s : P.Pt) (x : A) :=
  ∀ y, T.part y x → ∃ b < q.nextCap x,
    Sized D R (fee γ j) M f s (y::raw q.h.log) b (q.reserve s x)

theorem replace (u : Enough T f g) (p : P.ext q.h.pt s) (on : D.on s x)
    (fresh : Fresh R (raw q.h.log) x) (subs : q.Allows s x) :
    ∃ r : Account T γ M f g, r.value < q.value ∧ r.h.pt = s ∧
      r.h.time = q.h.time + bill j q.value (T.size x) + 1 ∧
      raw r.h.log = x::raw q.h.log ∧ r.d+4 ≤ q.price s x := by
  have w := (q.scale.entry (T.size x)).widen (P.grow p)
  have t : q.h.time ≤ q.h.time + bill j q.value (T.size x) + 1 :=
    le_self_add.trans le_self_add
  let b := q.nextCap x
  let h' : T.History γ := ⟨s,(x,b)::q.h.log,_,w.succ,(q.h.live.grow p).cons on fresh,
    ⟨q.h.caps.grow p t,⟨w.strict (Order.lt_succ _),w.bound⟩,fun y l => by
      obtain ⟨z,k,m⟩ := subs y l
      exact ⟨z,k,m.plain⟩⟩⟩
  have v := Short.openAt q.scale q.ready.size q.time q.level (T.size x)
  obtain ⟨a,c,z⟩ := q.room u s x
  have d : q.d ≤ q.reserve s x := by omega
  have j' : j+2 ≤ q.reserve s x := q.level.trans d
  have k : Short (q.reserve s x) (spent q.h.log + b) :=
    ((q.spent_size.more (show q.d ≤ q.d+3*T.size x+2 by omega)).add v.2).more a
  let r : Record T γ M f :=
    ⟨h',q.reserve s x,c,j',v.1.more (by omega),⟨q.h.paid.change p (q.fits.trans d),k,subs⟩⟩
  have step : (Record.frame T γ M f).ext q.h r := ⟨p,t,[(x,b)],rfl⟩
  have use : (Record.joined T γ M f).on r x := ⟨on,fun _ l => ⟨x,List.mem_cons_self,l⟩⟩
  obtain ⟨a',e',g'⟩ := q.ready.step step use fresh
  have l : r.budget ≤ max q.d r.budget + g x := by omega
  let r' : Account T γ M f g := ⟨r,a',_,l,e'.trans q.small,g'⟩
  refine ⟨r',e',rfl,rfl,rfl,?_⟩
  change max q.d (q.reserve s x) + g x + 4 ≤ q.price s x
  omega

end Account

#print axioms Account.replace

end
end SCG.Hardy
