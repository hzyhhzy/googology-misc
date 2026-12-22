import SCGReadWord
import SCGEncodeShape
import SCGMatrix
import SCGDenotation

/-!
A local well-order proof for the actual BM4 initial segment.  No global
well-order instance for arbitrary generated arrays is used in this module.
-/
namespace SCG
open F YesMetaZFC.BMS StabilityFrame
noncomputable section

theorem crest_eq : Endpoint.matrix.val.raw = crest.rawWord := by decide +kernel

theorem nonempty_rep {x : F} (e : x ≠ nil) : x.rawWord ≠ [] := by
  have t : x.rawWord.length = x.count := by rw [rawWord,Raw.length_pack,word_count]
  intro h
  cases x with
  | nil => contradiction
  | node i a t' => simp [h] at t


def Represents (x : F) (a : GeneratedArray) : Prop := a.val.raw = x.rawWord

theorem Represents.unique {x : F} {a b : GeneratedArray}
    (ha : Represents x a) (hb : Represents x b) : a = b :=
  Subtype.ext (ValidArray.ext (Eq.trans ha (Eq.symm hb)))


theorem same_forest {x y : F} {a : GeneratedArray}
    (h : Represents x a) (k : Represents y a) : x = y :=
  rawWord_inj (Eq.trans (Eq.symm h) k)

abbrev Trees := {x : F // Rooted x}
abbrev Terms := {x : F // OT x ∧ x < E}
abbrev Initial := {b : GeneratedArray // GeneratedStrictDescent b Endpoint.matrix}
abbrev earlier := Subrel GeneratedStrictDescent (fun b => GeneratedStrictDescent b Endpoint.matrix)

def intoTrees : ((· < ·) : Terms → Terms → Prop) ↪r ((· < ·) : Trees → Trees → Prop) :=
  RelEmbedding.ofMonotone (fun x => writeSegment x)
    (fun x y l => encode_lt x.property.1 x.property.2 y.property.1 y.property.2 l)

def intoTerms : ((· < ·) : Trees → Trees → Prop) ↪r ((· < ·) : Terms → Terms → Prop) :=
  RelEmbedding.ofMonotone (fun x => readSegment x)
    (fun x y l => decode_strict x.property.1 y.property.1 l)


instance termWellOrder : IsWellOrder Terms (· < ·) :=
  (Buchholz.valueIso ot_E).toRelEmbedding.isWellOrder

instance treeWellOrder : IsWellOrder Trees (· < ·) := intoTerms.isWellOrder

theorem next_smaller {a : GeneratedArray} {x y : F}
    (r : Represents x a) (e : y < x) (n : ℕ) (h : expand x.rawWord n = y.rawWord) :
    ∃ b, Represents y b ∧ GeneratedStrictDescent b a := by
  let b : GeneratedArray := ⟨a.val.expand n,a.property.expand n⟩
  have rb : Represents y b := by
    change (a.val.expand n).raw = y.rawWord
    rw [ValidArray.raw_expand,show a.val.raw = x.rawWord from r,h]
  refine ⟨b,rb,Relation.TransGen.single ⟨⟨n,rfl⟩,?_⟩⟩
  intro u
  have hb : b = a := Subtype.ext u
  exact e.ne (same_forest (hb ▸ rb) r)

theorem below_rep {a b : GeneratedArray} {x : F}
    (h : GeneratedStrictDescent b a) (r : Represents x a) (hx : Rooted x) :
    ∃ y, Rooted y ∧ Represents y b ∧ y < x := by
  have step {b a : GeneratedArray} {x : F} (t : GeneratedStep b a)
      (v : Represents x a) (g : Rooted x) : ∃ y, Rooted y ∧ Represents y b ∧ y < x := by
    obtain ⟨⟨n,e⟩,ne⟩ := t
    have xne : x ≠ nil := by
      rintro rfl
      apply ne
      apply ValidArray.ext
      rw [e,ValidArray.raw_expand,show a.val.raw = nil.rawWord from v]
      rfl
    obtain ⟨f,s⟩ := g.plan xne
    refine ⟨f n,s.rooted g n,?_,s.lt n⟩
    change b.val.raw = _
    rw [e,ValidArray.raw_expand,show a.val.raw = x.rawWord from v,s.expansion g n]
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact step h r hx
  | head h _ ih =>
    obtain ⟨y,g,v,l⟩ := ih
    obtain ⟨z,p,u,k⟩ := step h v g
    exact ⟨z,p,u,k.trans l⟩

theorem descend (a : GeneratedArray) {x y : F} (r : Represents x a)
    (hx : Rooted x) (hy : Rooted y) (lt : y < x) :
    ∃ b, Represents y b ∧ GeneratedStrictDescent b a := by
  obtain ⟨f,s⟩ := hx.plan (ne_of_gt (nil_le.trans_lt lt))
  obtain ⟨n,l⟩ := s.cofinal hx hy lt
  obtain ⟨b,g,d⟩ := next_smaller r (s.lt n) n (s.expansion hx n)
  rcases l.lt_or_eq with m|m
  · obtain ⟨c,u,v⟩ := descend b g (s.rooted hx n) hy m
    exact ⟨c,u,Relation.TransGen.trans v d⟩
  exact ⟨b,m.symm ▸ g,d⟩
termination_by Buchholz.val (intoTerms ⟨x,hx⟩).val
decreasing_by
  exact Buchholz.val_strict (intoTerms ⟨_,s.rooted hx n⟩).property.1
    (intoTerms ⟨x,hx⟩).property.1 (intoTerms.map_rel_iff.mpr (s.lt n))

theorem realize {x : F} (h : Rooted x) :
    ∃ b, Represents x b ∧ GeneratedStrictDescent b Endpoint.matrix := by
  obtain ⟨n,m⟩ := above_any h
  obtain ⟨b,g,d⟩ := next_smaller (a := Endpoint.matrix) crest_eq (first_rooted n).lt_crest n (expand_crest n)
  obtain ⟨c,u,v⟩ := descend b g (first_rooted n) h m
  exact ⟨c,u,Relation.TransGen.trans v d⟩

theorem forest_of_matrix {b : GeneratedArray} (h : GeneratedStrictDescent b Endpoint.matrix) :
    ∃ x, Rooted x ∧ Represents x b := by
  induction h using Relation.TransGen.head_induction_on with
  | @single a h =>
    obtain ⟨⟨n,e⟩,_⟩ := h
    refine ⟨first n,first_rooted n,?_⟩
    change a.val.raw = _
    rw [e,ValidArray.raw_expand,crest_eq,expand_crest]
  | @head a b h _ ih =>
    obtain ⟨x,hx,r⟩ := ih
    obtain ⟨⟨n,e⟩,ne⟩ := h
    have xne : x ≠ nil := by
      rintro rfl
      apply ne
      apply ValidArray.ext
      rw [e,ValidArray.raw_expand,show b.val.raw = nil.rawWord from r]
      rfl
    obtain ⟨f,s⟩ := hx.plan xne
    refine ⟨f n, s.rooted hx n, ?_⟩
    change a.val.raw = _
    rw [e,ValidArray.raw_expand,show b.val.raw = x.rawWord from r,s.expansion hx n]


def concrete (x : Trees) : Initial :=
  ⟨(realize x.property).choose,(realize x.property).choose_spec.2⟩

theorem concrete_rep (x : Trees) : Represents x.val (concrete x).val :=
  (realize x.property).choose_spec.1

theorem concrete_earlier (x y : Trees) (l : x < y) : earlier (concrete x) (concrete y) := by
  obtain ⟨a,r,d⟩ := descend _ (concrete_rep y) y.property x.property l
  rw [r.unique (concrete_rep x)] at d
  exact d


theorem earlier_iff (x y : Trees) : earlier (concrete x) (concrete y) ↔ x < y := by
  refine ⟨fun h => ?_,concrete_earlier x y⟩
  obtain ⟨z,_,p,l⟩ := below_rep h (concrete_rep y) y.property
  change x.val < y.val
  exact same_forest p (concrete_rep x) ▸ l

def toInitial : ((· < ·) : Trees → Trees → Prop) ↪r earlier where
  toFun := concrete
  inj' := by
    intro x y e
    have h := concrete_rep x
    rw [e] at h
    exact Subtype.ext (same_forest h (concrete_rep y))
  map_rel_iff' := earlier_iff _ _

theorem onto_initial : Function.Surjective concrete := by
  intro b
  obtain ⟨x,r,e⟩ := forest_of_matrix b.property
  exact ⟨⟨x,r⟩,Subtype.ext ((concrete_rep _).unique e)⟩

def forestIso : ((· < ·) : Trees → Trees → Prop) ≃r earlier :=
  RelIso.ofSurjective toInitial onto_initial


instance localWellOrder : IsWellOrder Initial earlier :=
  forestIso.symm.toRelEmbedding.isWellOrder

def otOrdinal : Ordinal.{0} := Ordinal.type ((· < ·) : Terms → Terms → Prop)
def treeOrdinal : Ordinal.{0} := Ordinal.type ((· < ·) : Trees → Trees → Prop)
def bmsOrdinal : Ordinal.{0} := Ordinal.type earlier

theorem tree_eq_bms : treeOrdinal = bmsOrdinal := forestIso.ordinalType_congr

theorem ot_eq_tree : otOrdinal = treeOrdinal :=
  le_antisymm intoTrees.ordinal_type_le intoTerms.ordinal_type_le

theorem ot_eq_bms : otOrdinal = bmsOrdinal := ot_eq_tree.trans tree_eq_bms

#print axioms realize
#print axioms forest_of_matrix
#print axioms tree_eq_bms
#print axioms ot_eq_bms

end
end SCG
