import BMOrder
import FiniteDemandHostAmbient
import Mathlib.SetTheory.Ordinal.Rank

/-!
Every finite triangular table is accessible. No chain or nearest-smaller
hypothesis is needed. The upper bound is obtained from ordinal labels
satisfying the finite-demand relations. The seam demands are all at rows
strictly below the control. The last label is held fixed by each turn and
strictly decreases on the deletion that concludes a genuine expansion.
-/
namespace BM.Table
set_option autoImplicit false
open OrdinalFormal.ReflectionTransport
namespace Labels

variable {h : Nat} {P : Table h} {i r : Nat}

abbrev L := Ordinal.{0}
abbrev R := FiniteDemand.relation.{0} Nat.lt Nat.lt_wfRel.wf

/-- A dummy position 0 is included to keep real addresses 1-based. -/
def atoms (P : Table h) : List (Atom Nat) :=
  (List.range (P.n+1)).flatMap fun i =>
  (List.range (h+1)).filterMap fun r =>
  if 0 < r ∧ P.p i r ≠ 0 then some ⟨r,P.p i r,P.p i r,i⟩ else none

theorem atom_mem {e : Atom Nat} : e ∈ atoms P ↔
    ∃ i r, 0 < r ∧ P.p i r ≠ 0 ∧ e = ⟨r,P.p i r,P.p i r,i⟩ := by
  simp only [atoms, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, r, _, h⟩
    split at h
    · rename_i hp
      exact ⟨i,r,hp.1,hp.2,(Option.some.inj h).symm⟩
    contradiction
  rintro ⟨i,r,hr,hp,rfl⟩
  have hb := P.bound hr hp
  exact ⟨i,by omega,r,by omega,by simp [hr,hp]⟩

def graph (P : Table h) : Diagram Nat where
  size := P.n+1
  atoms := atoms P
  valid := by
    intro e he
    obtain ⟨i,r,hr,hp,rfl⟩ := atom_mem.mp he
    have := P.bound hr hp
    exact ⟨le_rfl,P.lt_of_ne hp,by change i < P.n+1; omega⟩

def needs (P : Table h) : List (TopAtom Nat) :=
  (List.range P.top).filterMap fun r =>
  if 0 < r ∧ P.p P.n r ≠ 0 then some ⟨r,P.p P.n r,P.p P.n r⟩ else none

theorem needs_mem {e : TopAtom Nat} : e ∈ needs P ↔
    ∃ r, r < P.top ∧ 0 < r ∧ P.p P.n r ≠ 0 ∧ e = ⟨r,P.p P.n r,P.p P.n r⟩ := by
  simp only [needs, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨r,hr,h⟩
    split at h
    · rename_i hx
      exact ⟨r,hr,hx.1,hx.2,(Option.some.inj h).symm⟩
    contradiction
  rintro ⟨r,hr,hl,hp,rfl⟩
  exact ⟨r,hr,by simp [hl,hp]⟩

structure Rep (P : Table h) (f : Nat → L) : Prop where
  dom : ∀ i, i ≤ P.n → FiniteDemand.domain (f i)
  mono : ∀ {i j}, i < j → j ≤ P.n → f i < f j
  rel : ∀ {i r}, 0 < r → P.p i r ≠ 0 → R r (f (P.p i r)) (f (P.p i r)) (f i)

variable {f : Nat → L}

theorem iff_rep : Rep P f ↔ Representation (· < ·) FiniteDemand.domain R (graph P) f := by
  constructor
  · intro hf
    refine ⟨fun i hi => hf.dom i (Nat.le_of_lt_succ hi),
      fun _ _ hi hj => hf.mono hi (Nat.le_of_lt_succ hj), ?_⟩
    intro e he
    obtain ⟨i,r,hr,hp,rfl⟩ := atom_mem.mp he
    exact hf.rel hr hp
  intro hf
  exact ⟨fun i hi => hf.domain i (Nat.lt_succ_of_le hi),
    fun hij hj => hf.ordered _ _ hij (Nat.lt_succ_of_le hj),
    fun hr hp => hf.relations _ (atom_mem.mpr ⟨_,_,hr,hp,rfl⟩)⟩

theorem Rep.drop (hf : Rep P f) : Rep P.drop f := by
  refine ⟨fun i hi => hf.dom i (by rw [drop_n] at hi; omega), fun hij hj =>
      hf.mono hij (by rw [drop_n] at hj; omega), ?_⟩
  intro i r hr hp
  have hi := (P.drop.bound hr hp).1
  have hn : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le _) (P.drop.lt_of_ne hp)
  rw [drop_n] at hi
  rw [drop_p (by omega : i < P.n)] at hp ⊢
  exact hf.rel hr hp

theorem Rep.reflect (hf : Rep P f) (hl : P.Live) :
    ∃ g : Nat → L, Rep P.drop g ∧
      (∀ i, i < P.root → g i = f i) ∧
      (∀ i, i < P.n → g i < f P.root) ∧
      ∀ r, 0 < r → r < P.top → P.p P.n r ≠ 0 →
        R r (g (P.p P.n r)) (g (P.p P.n r)) (f P.root) := by
  have hn := hl.npos
  have hsize : (graph P.drop).size = P.n := by
    change P.drop.n+1 = P.n
    rw [drop_n]; omega
  have hp : P.p P.n P.top ≠ 0 := P.at_control (Nat.ne_of_gt hl)
  have cut : P.root < (graph P.drop).size := by rw [hsize]; exact hl.lt
  have ctrl : R P.top (f P.root) (f P.root) (f P.n) := by
    rw [hl.root_eq]; exact hf.rel hl hp
  have bound : Bounded (· < ·) (graph P.drop).size f (f P.n) := by
    intro j hj
    rw [hsize] at hj
    exact hf.mono hj le_rfl
  have hv : ∀ d ∈ needs P, d.Valid (graph P.drop).size := by
    intro d hd
    obtain ⟨r,_,_,hp,rfl⟩ := needs_mem.mp hd
    rw [hsize]
    exact ⟨le_rfl,P.lt_of_ne hp⟩
  have ha : ∀ d ∈ needs P, Admissible Nat.lt (· < ·) P.top P.root (f P.root) f d := by
    intro d hd
    obtain ⟨r,hr,_,_,rfl⟩ := needs_mem.mp hd
    exact .inl hr
  have he : ∀ d ∈ needs P, d.Holds R f (f P.n) := by
    intro d hd
    obtain ⟨r,_,hr,hp,rfl⟩ := needs_mem.mp hd
    exact hf.rel hr hp
  obtain ⟨g, hg, fix, hb, hnew⟩ := FiniteDemand.finite_reflection Nat.lt Nat.lt_wfRel.wf
    (graph P.drop) P.root P.top (f P.root) (f P.n) f (needs P) cut
    (iff_rep.mp hf.drop) (hf.dom _ le_rfl) bound ctrl hv ha he
  refine ⟨g,iff_rep.mpr hg,fix,fun i hi => hb i (hsize.symm ▸ hi),?_⟩
  intro r hr hrt hp
  exact hnew _ (needs_mem.mpr ⟨r,hrt,hr,hp,rfl⟩)

theorem Rep.turn (hf : Rep P f) (hl : P.Live) :
    ∃ F : Nat → L, Rep P.turn F ∧ F P.turn.n = f P.n := by
  obtain ⟨g,hg,hfix,hbelow,hnew⟩ := hf.reflect hl
  let F : Nat → L := fun i => if i < P.n then g i else f (i-P.w)
  have old : ∀ i, i < P.n → F i = g i := fun _ hi => if_pos hi
  have fixed : ∀ i, i < P.root → F i = f i := by
    intro i hi
    rw [old i (Nat.lt_trans hi hl.lt), hfix i hi]
  have hw := hl.root_w
  have moved : ∀ i, F (move P.root P.w i) = f i := by
    intro i
    by_cases hi : i < P.root
    · rw [move_lt hi, fixed i hi]
    rw [move_ge (by omega : P.root ≤ i)]
    unfold F
    rw [if_neg (by omega : ¬i+P.w < P.n), Nat.add_sub_cancel]
  have new : ∀ i, P.n ≤ i → F i = f (i-P.w) :=
    fun _ hi => if_neg (Nat.not_lt.mpr hi)
  have fs : F P.n = f P.root := by rw [new _ le_rfl, show P.n-P.w=P.root by omega]
  refine ⟨F, ⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [turn_n] at hi
    by_cases hy : i < P.n
    · rw [old i hy]; exact hg.dom i (by rw [drop_n]; omega)
    rw [new i (by omega)]
    exact hf.dom _ (by omega)
  · intro i j hij hj
    rw [turn_n] at hj
    by_cases hy : j < P.n
    · rw [old i (by omega), old j hy]; exact hg.mono hij (by rw [drop_n]; omega)
    rw [new j (by omega)]
    by_cases hx : i < P.n
    · rw [old i hx]
      apply lt_of_lt_of_le (hbelow i hx)
      rcases Nat.eq_or_lt_of_le (show P.root ≤ j-P.w by omega) with h1 | h1
      · rw [h1]
      exact (hf.mono h1 (by omega)).le
    rw [new i (by omega)]
    exact hf.mono (by omega) (by omega)
  · intro i r hr hp
    have hi := (P.turn.bound hr hp).1
    rw [turn_n] at hi
    rcases Nat.lt_trichotomy i P.n with hy | hy | hy
    · rw [turn_old hy, ← drop_p hy] at hp ⊢
      have ht := P.drop.lt_of_ne hp
      rw [old i hy, old _ (by omega)]
      exact hg.rel hr hp
    · subst i
      rw [hl.turn_seam, seam] at hp ⊢
      rw [fs]
      split at hp
      · rename_i ht
        rw [if_pos ht, old _ (P.lt_of_ne hp)]
        exact hnew r hr ht hp
      · rename_i ht
        rw [if_neg ht, fixed _ (P.lt_of_ne hp)]
        exact hf.rel hr hp
    · let j := i-P.w
      have hj : P.root < j := by unfold j; omega
      have hj' : j ≤ P.n := by unfold j; omega
      have eq : i = j+P.w := by unfold j; omega
      rw [eq, hl.turn_copy hj hj'] at hp ⊢
      rw [moved, new _ (by omega), Nat.add_sub_cancel]
      apply hf.rel hr
      intro e
      rw [e, move_lt hl.pos] at hp
      contradiction
  · rw [turn_n, new _ (by omega), Nat.add_sub_cancel]

theorem Rep.pump (hf : Rep P f) (hl : P.Live) (k : Nat) :
    ∃ F : Nat → L, Rep (P.pump k) F ∧ F (P.pump k).n = f P.n := by
  induction k with
  | zero => exact ⟨f,hf,rfl⟩
  | succ k ih =>
    obtain ⟨F,hF,hf⟩ := ih
    obtain ⟨G,hG,hg⟩ := hF.turn (hl.pump k)
    exact ⟨G,hG,hg.trans hf⟩

theorem Rep.step (hf : Rep P f) {Q : Table h} (s : Step Q P) :
    ∃ g, Rep Q g ∧ g Q.n < f P.n := by
  obtain ⟨hn,k,rfl⟩ := s
  by_cases hl : P.Live
  · obtain ⟨F,hF,hf⟩ := hf.pump hl k
    rw [hl.expand]
    refine ⟨F,hF.drop,?_⟩
    rw [← hf]
    apply hF.mono _ le_rfl
    rw [drop_n, hl.pump_n]; omega
  rw [inert hl]
  exact ⟨_,hf.drop,hf.mono (by rw [drop_n]; omega) le_rfl⟩

theorem acc (b : L) : ∀ (P : Table h) (f : Nat → L), Rep P f → f P.n = b → Acc Step P := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    intro P f hf hb
    constructor
    intro Q hq
    obtain ⟨g,hg,he⟩ := hf.step hq
    exact ih _ (hb ▸ he) Q g hg rfl

end Labels

theorem step_wf (h : Nat) : WellFounded (@Step h) := by
  constructor
  intro P
  obtain ⟨f,hf,_⟩ := FiniteDemand.initial_representation Nat.lt Nat.lt_wfRel.wf
    FiniteDemand.HostAmbient.actual.{0} (Labels.graph P)
  exact Labels.acc _ P f (Labels.iff_rep.mpr hf) rfl

instance stepWF {h : Nat} : IsWellFounded (Table h) Step := ⟨step_wf h⟩

noncomputable def rho {h : Nat} : Table h → Ordinal.{0} := IsWellFounded.rank Step

theorem rho_eq {h : Nat} (P : Table h) :
    rho P = ⨆ Q : {Q // Step Q P}, Order.succ (rho Q.val) :=
  IsWellFounded.rank_eq Step P

noncomputable instance ordinalRank {h : Nat} : Rank h where
  lt P Q := rho P < rho Q
  wf := InvImage.wf rho Ordinal.lt_wf
  trans := fun x y => lt_trans x y
  negTrans := fun x y => not_lt.mpr (le_trans (not_lt.mp x) (not_lt.mp y))
  step := fun s => IsWellFounded.rank_lt_of_rel s
  cofinal := by
    intro P Q l
    rw [rho_eq Q, Ordinal.lt_iSup_iff] at l
    obtain ⟨⟨A,ha⟩,hA⟩ := l
    exact ⟨A,ha,not_lt.mpr (Order.lt_succ_iff.mp hA)⟩

theorem equal_iff_rho {h : Nat} {P Q : Table h} : P ≈ʳ Q ↔ rho P = rho Q := by
  change (¬rho Q < rho P) ∧ (¬rho P < rho Q) ↔ rho P = rho Q
  exact ⟨fun ⟨a,b⟩ => le_antisymm (not_lt.mp a) (not_lt.mp b), fun e =>
    ⟨not_lt.mpr e.le,not_lt.mpr e.ge⟩⟩

end BM.Table
