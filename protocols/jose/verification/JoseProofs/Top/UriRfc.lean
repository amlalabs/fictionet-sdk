module

public import FictionetProtoJose
public import Jose.Facts.ProtoSpec
public import JoseProofs.Top.JwkRfc

/-!
# The translated URI recognizer meets RFC 3986

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec.Rfc3986`):

* `is_uri_rfc`: every octet string the translated `is_uri` accepts is a
  `URI` of RFC 3986 §3 (`JoseProtoSpec.Uri3986`).
* `string_or_uri_rfc`: every octet string the translated `string_or_uri`
  accepts is an RFC 7519 §2 `StringOrURI`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec JoseJwkRfc

namespace JoseUriRfc

/-! ## Steps of the translated code -/

theorem add_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ x.val = z.val + y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp at e
  exact ⟨e.1, e.2.1⟩

theorem index_ok {v : Slice U8} {i : Usize} {x : U8} (h : v.index_usize i = ok x) :
    i.val < v.val.length ∧ v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases e : v.val[i.val]? with
  | none =>
    rw [Slice.getElem?_Usize_eq, e] at h
    simp at h
  | some y =>
    rw [Slice.getElem?_Usize_eq, e] at h
    simp only [ok.injEq] at h
    subst h
    exact ⟨(List.getElem?_eq_some_iff.mp e).1, rfl⟩

/-! ## Octet ranges -/

/-- `l[a..b]`. -/
def seg (l : Bytes) (a b : Nat) : Bytes := (l.drop a).take (b - a)

theorem seg_self (l : Bytes) (a : Nat) : seg l a a = [] := by simp [seg]

theorem seg_append (l : Bytes) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    seg l a c = seg l a b ++ seg l b c := by
  unfold seg
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, List.take_add, List.drop_drop, Nat.add_sub_cancel' ab]

theorem seg_cons (l : Bytes) {a b : Nat} (ab : a < b) (inside : a < l.length) :
    seg l a b = l[a] :: seg l (a + 1) b := by
  unfold seg
  rw [List.drop_eq_getElem_cons inside, show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons]

theorem seg_length (l : Bytes) {a b : Nat} (inside : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp [seg]
  omega

theorem mem_seg {l : Bytes} {a b : Nat} {x : Wire.Byte} (h : x ∈ seg l a b) :
    ∃ i, a ≤ i ∧ i < b ∧ l[i]? = some x := by
  unfold seg at h
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  simp only [List.length_take, List.length_drop] at hj
  refine ⟨a + j, by omega, by omega, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [List.getElem_take, List.getElem_drop] at e
  rw [e]

/-! ## Character classes -/

theorem is_alpha_true {o : U8} (h : uri.is_alpha o = ok true) : Rfc3986.alpha o := by
  simp [uri.is_alpha] at h
  simp [Rfc3986.alpha]
  scalar_tac

theorem is_digit_true {o : U8} (h : uri.is_digit o = ok true) : Rfc3986.digit o := by
  simp [uri.is_digit] at h
  simp [Rfc3986.digit]
  scalar_tac

theorem is_hex_true {o : U8} (h : uri.is_hex o = ok true) : Rfc3986.hexdig o := by
  simp [uri.is_hex, uri.is_digit] at h
  simp [Rfc3986.hexdig, Rfc3986.digit]
  scalar_tac

theorem is_unreserved_true {o : U8} (h : uri.is_unreserved o = ok true) :
    Rfc3986.unreserved o := by
  simp [uri.is_unreserved, uri.is_alpha, uri.is_digit] at h
  simp [Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit]
  scalar_tac

theorem is_sub_delim_true {o : U8} (h : uri.is_sub_delim o = ok true) : Rfc3986.subDelim o := by
  simp [uri.is_sub_delim] at h
  simp [Rfc3986.subDelim]
  scalar_tac

theorem is_pchar_true {o : U8} (h : uri.is_pchar o = ok true) : Rfc3986.pcharPlain o := by
  simp [uri.is_pchar, uri.is_unreserved, uri.is_alpha, uri.is_digit, uri.is_sub_delim] at h
  simp [Rfc3986.pcharPlain, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]
  scalar_tac

/-- The plain characters of each class, as RFC 3986 Appendix A names them. -/
def Cls : uri.Class → Wire.Byte → Prop
  | .Scheme, b => Rfc3986.alpha b ∨ Rfc3986.digit b ∨ b.val ∈ [43, 45, 46]
  | .Userinfo, b => Rfc3986.unreserved b ∨ Rfc3986.subDelim b ∨ b.val = 58
  | .RegName, b => Rfc3986.unreserved b ∨ Rfc3986.subDelim b
  | .Path, b => Rfc3986.pcharPlain b ∨ b.val = 47
  | .Query, b => Rfc3986.pcharPlain b ∨ b.val = 47 ∨ b.val = 63
  | .Digit, b => Rfc3986.digit b
  | .Hex, b => Rfc3986.hexdig b
  | .Future, b => Rfc3986.unreserved b ∨ Rfc3986.subDelim b ∨ b.val = 58

theorem plain_true {c : uri.Class} {o : U8} (h : uri.plain c o = ok true) : Cls c o := by
  cases c
  · simp [uri.plain, uri.is_alpha, uri.is_digit] at h
    simp [Cls, Rfc3986.alpha, Rfc3986.digit]
    scalar_tac
  · simp [uri.plain, uri.is_unreserved, uri.is_alpha, uri.is_digit, uri.is_sub_delim] at h
    simp [Cls, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]
    scalar_tac
  · simp [uri.plain, uri.is_unreserved, uri.is_alpha, uri.is_digit, uri.is_sub_delim] at h
    simp [Cls, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]
    scalar_tac
  · simp [uri.plain, uri.is_pchar, uri.is_unreserved, uri.is_alpha, uri.is_digit,
      uri.is_sub_delim] at h
    simp [Cls, Rfc3986.pcharPlain, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit,
      Rfc3986.subDelim]
    scalar_tac
  · simp [uri.plain, uri.is_pchar, uri.is_unreserved, uri.is_alpha, uri.is_digit,
      uri.is_sub_delim] at h
    simp [Cls, Rfc3986.pcharPlain, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit,
      Rfc3986.subDelim]
    scalar_tac
  · exact is_digit_true h
  · exact is_hex_true h
  · simp [uri.plain, uri.is_unreserved, uri.is_alpha, uri.is_digit, uri.is_sub_delim] at h
    simp [Cls, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]
    scalar_tac

/-! ## The loops -/

/-- What the translated `run` accepts. -/
theorem run_sound (text : Slice U8) (stop : Usize) (c : uri.Class) (at' : Usize)
    (inside : stop.val ≤ text.val.length) (h : uri.run_loop text stop c at' = ok true) :
    Rfc3986.Run (Cls c) (seg text.val at'.val stop.val) ∧
      (uri.escapes c = ok false → ∀ b ∈ seg text.val at'.val stop.val, Cls c b) := by
  rw [uri.run_loop] at h
  by_cases lt : at' < stop
  · simp only [lt, ↓reduceIte] at h
    have ltv : at'.val < stop.val := lt
    obtain ⟨octet, read, h⟩ := bind_inv h
    obtain ⟨_, got⟩ := index_ok read
    have cons := seg_cons text.val ltv (by omega)
    have first : text.val[at'.val] = octet := by
      rw [List.getElem?_eq_getElem (by omega)] at got
      exact Option.some.inj got
    rw [first] at cons
    by_cases percent : octet = 37#u8
    · simp only [percent, ↓reduceIte] at h
      obtain ⟨esc, escRun, h⟩ := bind_inv h
      cases esc
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨room, roomRun, h⟩ := bind_inv h
      obtain ⟨_, roomVal⟩ := sub_ok roomRun
      by_cases short : room < 3#usize
      · simp [short] at h
      simp only [short, ↓reduceIte] at h
      have roomv : 3 ≤ room.val := by scalar_tac
      obtain ⟨i1, i1Run, h⟩ := bind_inv h
      have i1v := add_ok i1Run
      obtain ⟨high, highRead, h⟩ := bind_inv h
      obtain ⟨_, highGot⟩ := index_ok highRead
      obtain ⟨b1, b1Run, h⟩ := bind_inv h
      cases b1
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨i3, i3Run, h⟩ := bind_inv h
      have i3v := add_ok i3Run
      obtain ⟨low, lowRead, h⟩ := bind_inv h
      obtain ⟨_, lowGot⟩ := index_ok lowRead
      obtain ⟨b2, b2Run, h⟩ := bind_inv h
      cases b2
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨at1, at1Run, h⟩ := bind_inv h
      have at1v := add_ok at1Run
      replace i1v : i1.val = at'.val + 1 := by scalar_tac
      replace i3v : i3.val = at'.val + 2 := by scalar_tac
      replace at1v : at1.val = at'.val + 3 := by scalar_tac
      have ih := run_sound text stop c at1 inside h
      have cons1 := seg_cons text.val (a := at'.val + 1) (b := stop.val) (by omega) (by omega)
      have cons2 := seg_cons text.val (a := at'.val + 2) (b := stop.val) (by omega) (by omega)
      have highIs : text.val[at'.val + 1] = high := by
        rw [i1v, List.getElem?_eq_getElem (by omega)] at highGot
        exact Option.some.inj highGot
      have lowIs : text.val[at'.val + 2] = low := by
        rw [i3v, List.getElem?_eq_getElem (by omega)] at lowGot
        exact Option.some.inj lowGot
      rw [highIs] at cons1
      rw [lowIs] at cons2
      have spelled : seg text.val at'.val stop.val = 37#u8 :: high :: low :: seg text.val at1.val stop.val := by
        rw [cons, cons1, cons2, at1v, percent]
      rw [spelled]
      refine ⟨.escaped (is_hex_true b1Run) (is_hex_true b2Run) ih.1, fun noEsc => ?_⟩
      rw [escRun] at noEsc
      simp at noEsc
    · simp only [percent, ↓reduceIte] at h
      obtain ⟨b, bRun, h⟩ := bind_inv h
      cases b
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨at1, at1Run, h⟩ := bind_inv h
      have at1v := add_ok at1Run
      replace at1v : at1.val = at'.val + 1 := by scalar_tac
      have ih := run_sound text stop c at1 inside h
      rw [cons, ← at1v]
      refine ⟨.plain (plain_true bRun) ih.1, fun noEsc b member => ?_⟩
      rcases List.mem_cons.mp member with same | later
      · rw [same]; exact plain_true bRun
      · exact ih.2 noEsc b later
  · simp only [lt, ↓reduceIte] at h
    have : stop.val ≤ at'.val := by scalar_tac
    have empty : seg text.val at'.val stop.val = [] := by simp [seg]; omega
    rw [empty]
    exact ⟨.nil, fun _ _ member => by simp at member⟩
termination_by stop.val - at'.val
decreasing_by all_goals omega

/-- What the translated `find` returns. -/
theorem find_sound (text : Slice U8) (stop : Usize) (o : U8) (at' r : Usize)
    (le : at'.val ≤ stop.val) (h : uri.find_loop text stop o at' = ok r) :
    at'.val ≤ r.val ∧ r.val ≤ stop.val ∧ (∀ b ∈ seg text.val at'.val r.val, b ≠ o) ∧
      (r.val < stop.val → text.val[r.val]? = some o) := by
  rw [uri.find_loop] at h
  by_cases lt : at' < stop
  · simp only [lt, ↓reduceIte] at h
    have ltv : at'.val < stop.val := lt
    obtain ⟨octet, read, h⟩ := bind_inv h
    obtain ⟨inside, got⟩ := index_ok read
    by_cases hit : octet = o
    · simp only [hit, ↓reduceIte, ok.injEq] at h
      subst h
      refine ⟨le_rfl, le, fun b member => by simp [seg_self] at member, fun _ => ?_⟩
      rw [got, hit]
    · simp only [hit, ↓reduceIte] at h
      obtain ⟨at1, at1Run, h⟩ := bind_inv h
      have at1v := add_ok at1Run
      replace at1v : at1.val = at'.val + 1 := by scalar_tac
      obtain ⟨lo, hi, before, last⟩ := find_sound text stop o at1 r (by omega) h
      refine ⟨by omega, hi, fun b member => ?_, last⟩
      rw [seg_cons text.val (by omega) inside] at member
      rcases List.mem_cons.mp member with same | later
      · rw [same]
        rw [List.getElem?_eq_getElem inside] at got
        rw [Option.some.inj got]
        exact hit
      · exact before b (by rwa [at1v])
  · simp only [lt, ↓reduceIte, ok.injEq] at h
    subst h
    have : stop.val ≤ at'.val := by scalar_tac
    refine ⟨by omega, le_rfl, fun b member => ?_, fun bad => absurd bad (by omega)⟩
    have : seg text.val at'.val stop.val = [] := by simp [seg]; omega
    simp [this] at member
termination_by stop.val - at'.val
decreasing_by all_goals omega

theorem get_of {l : Bytes} {i : Nat} {x : Wire.Byte} (h : l[i]? = some x) (inside : i < l.length) :
    l[i] = x := by
  rw [List.getElem?_eq_getElem inside] at h
  exact Option.some.inj h

theorem seg_one (l : Bytes) {a : Nat} (inside : a < l.length) : seg l a (a + 1) = [l[a]] := by
  rw [seg_cons l (by omega) inside, seg_self]

theorem seg_two (l : Bytes) {a : Nat} (inside : a + 1 < l.length) :
    seg l a (a + 2) = [l[a], l[a + 1]] := by
  rw [seg_cons l (by omega) (by omega), seg_cons l (by omega) inside, seg_self]

theorem seg_three (l : Bytes) {a : Nat} (inside : a + 2 < l.length) :
    seg l a (a + 3) = [l[a], l[a + 1], l[a + 2]] := by
  rw [seg_cons l (by omega) (by omega), seg_cons l (by omega) (by omega),
    seg_cons l (by omega) inside, seg_self]

/-- A delimiter at `d` splits `l[a..e]`. -/
theorem seg_split (l : Bytes) {a d e : Nat} (ad : a ≤ d) (de : d < e) (inside : e ≤ l.length) :
    seg l a e = seg l a d ++ l[d] :: seg l (d + 1) e := by
  rw [seg_append l ad (by omega), seg_cons l de (by omega)]

/-! ## Productions -/

theorem scheme_sound {text : Slice U8} {e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.scheme text e = ok true) : Rfc3986.Scheme (seg text.val 0 e.val) := by
  unfold uri.scheme at h
  by_cases zero : e = 0#usize
  · simp [zero] at h
  simp only [zero, ↓reduceIte] at h
  obtain ⟨o, read, h⟩ := bind_inv h
  obtain ⟨_, got⟩ := index_ok read
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have pos : 0 < e.val := by scalar_tac
  have rest := (run_sound text e .Scheme 1#usize inside h).2 rfl
  have firstIs : text.val[0] = o := get_of got (by omega)
  refine ⟨o, seg text.val 1 e.val, ?_, is_alpha_true bRun, fun b member => rest b member⟩
  rw [seg_cons text.val pos (by omega), firstIs]

theorem dec_octet_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.dec_octet text a e = ok true) : Rfc3986.DecOctet (seg text.val a.val e.val) := by
  unfold uri.dec_octet at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  have digits := (run_sound text e .Digit a inside bRun).2 rfl
  simp only [↓reduceIte] at h
  obtain ⟨size, sizeRun, h⟩ := bind_inv h
  obtain ⟨_, sizeVal⟩ := sub_ok sizeRun
  by_cases one : size = 1#usize
  · have len : e.val = a.val + 1 := by scalar_tac
    have sp := seg_one text.val (a := a.val) (by omega)
    rw [← len] at sp
    exact .inl ⟨_, sp, digits _ (by simp [sp])⟩
  simp only [one, ↓reduceIte] at h
  by_cases two : size = 2#usize
  · simp only [two, ↓reduceIte] at h
    have len : e.val = a.val + 2 := by scalar_tac
    obtain ⟨x, xRead, h⟩ := bind_inv h
    obtain ⟨_, xGot⟩ := index_ok xRead
    have sp := seg_two text.val (a := a.val) (by omega)
    rw [← len] at sp
    have xIs : text.val[a.val] = x := get_of xGot (by omega)
    have dx : Rfc3986.digit x := by rw [← xIs]; exact digits _ (by simp [sp])
    have dy : Rfc3986.digit text.val[a.val + 1] := digits _ (by simp [sp])
    simp at h
    have : x.val ≠ 48 := by scalar_tac
    refine .inr (.inl ⟨x, _, by rw [sp, xIs], ?_, ?_, dy⟩)
    · simp [Rfc3986.digit] at dx; omega
    · simp [Rfc3986.digit] at dx; omega
  simp only [two, ↓reduceIte] at h
  by_cases three : size = 3#usize
  swap
  · simp [three] at h
  simp only [three, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  have len : e.val = a.val + 3 := by scalar_tac
  have sp := seg_three text.val (a := a.val) (by omega)
  rw [← len] at sp
  have d1 : Rfc3986.digit text.val[a.val + 1] := digits _ (by simp [sp])
  have d2 : Rfc3986.digit text.val[a.val + 2] := digits _ (by simp [sp])
  obtain ⟨first, firstRead, h⟩ := bind_inv h
  obtain ⟨_, firstGot⟩ := index_ok firstRead
  have firstIs : text.val[a.val] = first := get_of firstGot (by omega)
  by_cases isOne : first = 49#u8
  · refine .inr (.inr (.inl ⟨_, _, ?_, d1, d2⟩))
    rw [sp, firstIs, isOne]
  simp only [isOne, ↓reduceIte] at h
  by_cases isTwo : first = 50#u8
  swap
  · simp [isTwo] at h
  simp only [isTwo, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = a.val + 1 := by scalar_tac
  obtain ⟨second, secondRead, h⟩ := bind_inv h
  obtain ⟨_, secondGot⟩ := index_ok secondRead
  have secondIs : text.val[a.val + 1] = second := by
    rw [iv] at secondGot
    exact get_of secondGot (by omega)
  by_cases small : second < 53#u8
  · refine .inr (.inr (.inr (.inl ⟨second, _, by rw [sp, firstIs, isTwo, secondIs], ?_, ?_, d2⟩)))
    · rw [← secondIs]; simp [Rfc3986.digit] at d1; omega
    · scalar_tac
  simp only [small, ↓reduceIte] at h
  by_cases five : second = 53#u8
  swap
  · simp [five] at h
  simp only [five, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i1, i1Run, h⟩ := bind_inv h
  have i1v := add_ok i1Run
  replace i1v : i1.val = a.val + 2 := by scalar_tac
  obtain ⟨third, thirdRead, h⟩ := bind_inv h
  obtain ⟨_, thirdGot⟩ := index_ok thirdRead
  have thirdIs : text.val[a.val + 2] = third := by
    rw [i1v] at thirdGot
    exact get_of thirdGot (by omega)
  simp at h
  refine .inr (.inr (.inr (.inr ⟨third, by rw [sp, firstIs, isTwo, secondIs, five, thirdIs], ?_, ?_⟩)))
  · rw [← thirdIs]; simp [Rfc3986.digit] at d2; omega
  · scalar_tac

theorem ipv4_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.ipv4 text a e = ok true) : Rfc3986.IPv4address (seg text.val a.val e.val) := by
  unfold uri.ipv4 at h
  by_cases ae : a.val ≤ e.val
  swap
  · -- `find` returns `end` at once, which refuses
    rw [uri.find, uri.find_loop] at h
    have : ¬ a < e := by scalar_tac
    simp [this] at h
  obtain ⟨first, firstRun, h⟩ := bind_inv h
  obtain ⟨f1, f2, _, f4⟩ := find_sound text e 46#u8 a first ae firstRun
  by_cases firstEnd : first = e
  · simp [firstEnd] at h
  simp only [firstEnd, ↓reduceIte] at h
  have firstLt : first.val < e.val := by
    have : first.val ≠ e.val := fun same => firstEnd (UScalar.eq_of_val_eq same)
    omega
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = first.val + 1 := by scalar_tac
  obtain ⟨second, secondRun, h⟩ := bind_inv h
  obtain ⟨s1, s2, _, s4⟩ := find_sound text e 46#u8 i second (by omega) secondRun
  by_cases secondEnd : second = e
  · simp [secondEnd] at h
  simp only [secondEnd, ↓reduceIte] at h
  have secondLt : second.val < e.val := by
    have : second.val ≠ e.val := fun same => secondEnd (UScalar.eq_of_val_eq same)
    omega
  obtain ⟨i1, i1Run, h⟩ := bind_inv h
  have i1v := add_ok i1Run
  replace i1v : i1.val = second.val + 1 := by scalar_tac
  obtain ⟨third, thirdRun, h⟩ := bind_inv h
  obtain ⟨t1, t2, _, t4⟩ := find_sound text e 46#u8 i1 third (by omega) thirdRun
  by_cases thirdEnd : third = e
  · simp [thirdEnd] at h
  simp only [thirdEnd, ↓reduceIte] at h
  have thirdLt : third.val < e.val := by
    have : third.val ≠ e.val := fun same => thirdEnd (UScalar.eq_of_val_eq same)
    omega
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b1, b1Run, h⟩ := bind_inv h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨b2, b2Run, h⟩ := bind_inv h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i2, i2Run, h⟩ := bind_inv h
  have i2v := add_ok i2Run
  replace i2v : i2.val = third.val + 1 := by scalar_tac
  have o1 := dec_octet_sound (inside := by omega) bRun
  have o2 := dec_octet_sound (inside := by omega) b1Run
  have o3 := dec_octet_sound (inside := by omega) b2Run
  have o4 := dec_octet_sound (inside := inside) h
  have d1 : text.val[first.val] = 46#u8 := get_of (f4 firstLt) (by omega)
  have d2 : text.val[second.val] = 46#u8 := get_of (s4 secondLt) (by omega)
  have d3 : text.val[third.val] = 46#u8 := get_of (t4 thirdLt) (by omega)
  rw [iv] at o2
  rw [i1v] at o3
  rw [i2v] at o4
  refine ⟨_, _, _, _, o1, o2, o3, o4, ?_⟩
  rw [seg_split text.val f1 firstLt inside, d1, seg_split text.val (by omega : first.val + 1 ≤ second.val) secondLt inside, d2,
    seg_split text.val (by omega : second.val + 1 ≤ third.val) thirdLt inside, d3]
  simp

theorem h16_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.h16 text a e = ok true) : Rfc3986.H16 (seg text.val a.val e.val) := by
  unfold uri.h16 at h
  by_cases empty : e ≤ a
  · simp [empty] at h
  simp only [empty, ↓reduceIte] at h
  obtain ⟨size, sizeRun, h⟩ := bind_inv h
  obtain ⟨_, sizeVal⟩ := sub_ok sizeRun
  by_cases long : size > 4#usize
  · simp [long] at h
  simp only [long, ↓reduceIte] at h
  have hex := (run_sound text e .Hex a inside h).2 rfl
  have lt : a.val < e.val := by scalar_tac
  have le4 : size.val ≤ 4 := by scalar_tac
  rw [Rfc3986.H16, seg_length text.val inside]
  exact ⟨by omega, by omega, hex⟩

/-- `count( h16 ":" )` written out. -/
abbrev flat (groups : List Bytes) : Bytes := groups.flatMap (fun group => group ++ [58#u8])

/-- What `pieces` reads after `base` pieces: groups of `h16 ":"`, then a final
`h16`, or an `IPv4address` where `last` allows one. -/
def Pieces (last : uri.Last) (l : Bytes) (base count : Nat) : Prop :=
  ∃ (groups : List Bytes) (final : Bytes), (∀ g ∈ groups, Rfc3986.H16 g) ∧ l = flat groups ++ final ∧
    ((Rfc3986.H16 final ∧ count = base + groups.length + 1) ∨
      (last = .Ls32 ∧ Rfc3986.IPv4address final ∧ count = base + groups.length + 2))

theorem last_piece_sound {text : Slice U8} {a e : Usize} {last : uri.Last} {base : Usize}
    {count : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.last_piece text a e last base = ok (some count)) :
    Pieces last (seg text.val a.val e.val) base.val count.val := by
  unfold uri.last_piece at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨allowed, allowedRun, h⟩ := bind_inv h
    cases allowed
    · simp at h
    have ls32 : last = .Ls32 := by cases last <;> simp_all
    simp only [↓reduceIte] at h
    obtain ⟨b2, b2Run, h⟩ := bind_inv h
    cases b2
    · simp at h
    simp only [↓reduceIte] at h
    obtain ⟨i, iRun, h⟩ := bind_inv h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    have iv := add_ok iRun
    refine ⟨[], _, by simp, by simp, .inr ⟨ls32, ipv4_sound inside b2Run, by scalar_tac⟩⟩
  · simp only [↓reduceIte] at h
    obtain ⟨i, iRun, h⟩ := bind_inv h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    have iv := add_ok iRun
    refine ⟨[], _, by simp, by simp, .inl ⟨h16_sound inside bRun, by scalar_tac⟩⟩

theorem pieces_loop_sound (text : Slice U8) (e : Usize) (last : uri.Last) (at' base count : Usize)
    (inside : e.val ≤ text.val.length)
    (h : uri.pieces_loop text e last at' base = ok (some count)) :
    Pieces last (seg text.val at'.val e.val) base.val count.val := by
  rw [uri.pieces_loop] at h
  by_cases lt : at' < e
  swap
  · simp [lt] at h
  simp only [lt, ↓reduceIte] at h
  have ltv : at'.val < e.val := lt
  obtain ⟨stop, stopRun, h⟩ := bind_inv h
  obtain ⟨s1, s2, _, s4⟩ := find_sound text e 58#u8 at' stop (by omega) stopRun
  by_cases stopEnd : stop = e
  · simp only [stopEnd, ↓reduceIte] at h
    exact last_piece_sound inside h
  simp only [stopEnd, ↓reduceIte] at h
  have stopLt : stop.val < e.val := by
    have : stop.val ≠ e.val := fun same => stopEnd (UScalar.eq_of_val_eq same)
    omega
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨base1, base1Run, h⟩ := bind_inv h
  have base1v := add_ok base1Run
  replace base1v : base1.val = base.val + 1 := by scalar_tac
  obtain ⟨at1, at1Run, h⟩ := bind_inv h
  have at1v := add_ok at1Run
  replace at1v : at1.val = stop.val + 1 := by scalar_tac
  obtain ⟨groups, final, hs, spelled, ends⟩ := pieces_loop_sound text e last at1 base1 count inside h
  have colon : text.val[stop.val] = 58#u8 := get_of (s4 stopLt) (by omega)
  refine ⟨seg text.val at'.val stop.val :: groups, final, ?_, ?_, ?_⟩
  · intro g member
    rcases List.mem_cons.mp member with same | later
    · rw [same]; exact h16_sound (by omega) bRun
    · exact hs g later
  · rw [seg_split text.val s1 stopLt inside, colon, ← at1v, spelled]
    simp
  · simp only [base1v] at ends
    simp only [List.length_cons]
    rcases ends with ⟨f, c⟩ | ⟨l, f, c⟩
    · exact .inl ⟨f, by omega⟩
    · exact .inr ⟨l, f, by omega⟩
termination_by e.val - at'.val
decreasing_by all_goals omega

theorem pieces_sound {text : Slice U8} {a e : Usize} {last : uri.Last} {count : Usize}
    (inside : e.val ≤ text.val.length) (h : uri.pieces text a e last = ok (some count)) :
    (seg text.val a.val e.val = [] ∧ count.val = 0) ∨ Pieces last (seg text.val a.val e.val) 0 count.val := by
  unfold uri.pieces at h
  by_cases empty : a = e
  · simp only [empty, ↓reduceIte, ok.injEq, Option.some.injEq] at h
    subst h
    exact .inl ⟨by rw [empty]; exact seg_self _ _, rfl⟩
  simp only [empty, ↓reduceIte] at h
  exact .inr (pieces_loop_sound text e last a 0#usize count inside h)

theorem find_double_colon_sound (text : Slice U8) (e at' r : Usize)
    (h : uri.find_double_colon_loop text e at' = ok r) :
    r = e ∨ (at'.val ≤ r.val ∧ r.val + 1 < e.val ∧ text.val[r.val]? = some 58#u8 ∧
      text.val[r.val + 1]? = some 58#u8) := by
  rw [uri.find_double_colon_loop] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = at'.val + 1 := by scalar_tac
  by_cases lt : i < e
  swap
  · simp only [lt, ↓reduceIte, ok.injEq] at h
    exact .inl h.symm
  simp only [lt, ↓reduceIte] at h
  have ltv : i.val < e.val := lt
  obtain ⟨i1, i1Read, h⟩ := bind_inv h
  obtain ⟨_, g1⟩ := index_ok i1Read
  obtain ⟨i2, i2Read, h⟩ := bind_inv h
  obtain ⟨_, g2⟩ := index_ok i2Read
  by_cases both : i1 = 58#u8 ∧ i2 = 58#u8
  · simp only [both, decide_true, Bool.and_self, ↓reduceIte, ok.injEq] at h
    subst h
    rw [iv] at g2
    exact .inr ⟨le_rfl, by omega, by rw [g1, both.1], by rw [g2, both.2]⟩
  have : (decide (i1 = 58#u8) && decide (i2 = 58#u8)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases x : i1 = 58#u8
    · exact .inr (fun y => both ⟨x, y⟩)
    · exact .inl x
  simp only [this, Bool.false_eq_true, ↓reduceIte] at h
  rcases find_double_colon_sound text e i r h with same | ⟨lo, rest⟩
  · exact .inl same
  · exact .inr ⟨by omega, rest⟩
termination_by e.val - at'.val
decreasing_by all_goals omega

theorem leading_of {l : Bytes} {count k : Nat}
    (h : (l = [] ∧ count = 0) ∨ Pieces .H16 l 0 count) (le : count ≤ k + 1) : Rfc3986.Leading k l := by
  rcases h with ⟨empty, _⟩ | ⟨groups, final, hs, spelled, ends⟩
  · exact .inl empty
  · rcases ends with ⟨f, c⟩ | ⟨wrong, _⟩
    · exact .inr ⟨groups, final, by omega, hs, f, spelled⟩
    · cases wrong

/-- The three shapes of the part after `"::"`. -/
theorem tail_of {l : Bytes} {count : Nat} (h : (l = [] ∧ count = 0) ∨ Pieces .Ls32 l 0 count) :
    (l = [] ∧ count = 0) ∨ (Rfc3986.H16 l ∧ count = 1) ∨
      ∃ m groups low, Rfc3986.Groups m groups ∧ Rfc3986.Ls32 low ∧ l = groups ++ low ∧
        count = m + 2 := by
  rcases h with empty | ⟨gs, final, hs, spelled, ends⟩
  · exact .inl empty
  rcases ends with ⟨f, c⟩ | ⟨_, four, c⟩
  · rcases List.eq_nil_or_concat gs with none | ⟨init, g, rfl⟩
    · subst none
      exact .inr (.inl ⟨by simpa [spelled] using f, by simpa using c⟩)
    · refine .inr (.inr ⟨init.length, flat init, g ++ [58#u8] ++ final,
        ⟨init, rfl, fun x m => hs x (by simp [m]), rfl⟩,
        .inl ⟨g, final, hs g (by simp), f, rfl⟩, by rw [spelled]; simp, by simp at c; omega⟩)
  · exact .inr (.inr ⟨gs.length, flat gs, final, ⟨gs, rfl, hs, rfl⟩, .inr four, spelled,
      by simpa using c⟩)

theorem ipv6_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.ipv6 text a e = ok true) : Rfc3986.IPv6address (seg text.val a.val e.val) := by
  unfold uri.ipv6 uri.find_double_colon at h
  obtain ⟨double, doubleRun, h⟩ := bind_inv h
  by_cases whole : double = e
  · simp only [whole, ↓reduceIte] at h
    obtain ⟨o, oRun, h⟩ := bind_inv h
    cases o with
    | none => simp at h
    | some count =>
      have eight : count.val = 8 := by
        simp only at h
        split at h
        · assumption
        · simp at h
      rcases tail_of (pieces_sound inside oRun) with ⟨_, zero⟩ | ⟨_, one⟩ |
          ⟨m, groups, low, gs, ls, spelled, c⟩
      · omega
      · omega
      · have six : m = 6 := by omega
        subst six
        exact .inl ⟨groups, low, gs, ls, spelled⟩
  simp only [whole, ↓reduceIte] at h
  rcases find_double_colon_sound text e a double doubleRun with same | ⟨ad, de, c1, c2⟩
  · exact absurd same whole
  obtain ⟨o, oRun, h⟩ := bind_inv h
  cases o with
  | none => simp at h
  | some left =>
  simp only at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = double.val + 2 := by scalar_tac
  obtain ⟨o1, o1Run, h⟩ := bind_inv h
  cases o1 with
  | none => simp at h
  | some right =>
  simp only at h
  obtain ⟨sum, sumRun, h⟩ := bind_inv h
  have sumv := add_ok sumRun
  simp only [ok.injEq, decide_eq_true_eq] at h
  have bound : left.val + right.val ≤ 7 := by scalar_tac
  have leftPieces := pieces_sound (by omega) oRun
  have rightPieces := pieces_sound inside o1Run
  rw [iv] at rightPieces
  have spelled : seg text.val a.val e.val =
      seg text.val a.val double.val ++ [58#u8, 58#u8] ++ seg text.val (double.val + 2) e.val := by
    rw [seg_split text.val ad (by omega) inside, get_of c1 (by omega),
      seg_cons text.val (a := double.val + 1) (b := e.val) (by omega) (by omega),
      get_of c2 (by omega)]
    simp
  rw [spelled]
  rcases tail_of rightPieces with ⟨empty, zero⟩ | ⟨f, one⟩ | ⟨m, groups, low, gs, ls, tail, c⟩
  · refine .inr (.inr (.inr (.inr ⟨_, leading_of leftPieces (by omega), by rw [empty]; simp⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, leading_of leftPieces (by omega), f, rfl⟩)))
  · by_cases small : m ≤ 4
    · refine .inr (.inr (.inl ⟨4 - m, _, groups, low, by omega,
        leading_of leftPieces (by omega), ?_, ls, by rw [tail]; simp⟩))
      rw [show 4 - (4 - m) = m by omega]
      exact gs
    · have five : m = 5 := by omega
      subst five
      have noLeft : seg text.val a.val double.val = [] := by
        rcases leftPieces with ⟨empty, _⟩ | ⟨_, _, _, _, ends⟩
        · exact empty
        · rcases ends with ⟨_, c'⟩ | ⟨wrong, _⟩
          · omega
          · cases wrong
      refine .inr (.inl ⟨groups, low, gs, ls, by rw [noLeft, tail]; simp⟩)

theorem ne_of_val {x y : Usize} (h : x ≠ y) : x.val ≠ y.val := fun same => h (UScalar.eq_of_val_eq same)

theorem ip_future_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.ip_future text a e = ok true) : Rfc3986.IPvFuture (seg text.val a.val e.val) := by
  unfold uri.ip_future at h
  by_cases empty : e ≤ a
  · simp [empty] at h
  simp only [empty, ↓reduceIte] at h
  have lt : a.val < e.val := by scalar_tac
  obtain ⟨v, vRead, h⟩ := bind_inv h
  obtain ⟨_, vGot⟩ := index_ok vRead
  have isV : v.val = 118 ∨ v.val = 86 := by
    by_cases lower : v = 118#u8
    · exact .inl (by rw [lower]; rfl)
    by_cases upper : v = 86#u8
    · exact .inr (by rw [upper]; rfl)
    simp [lower, upper] at h
  have notBoth : ((v != 118#u8) && (v != 86#u8)) = false := by
    rcases isV with x | x
    · have : v = 118#u8 := UScalar.eq_of_val_eq (by rw [x]; rfl)
      simp [this]
    · have : v = 86#u8 := UScalar.eq_of_val_eq (by rw [x]; rfl)
      simp [this]
  simp only [notBoth, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = a.val + 1 := by scalar_tac
  obtain ⟨dot, dotRun, h⟩ := bind_inv h
  obtain ⟨d1, d2, _, d4⟩ := find_sound text e 46#u8 i dot (by omega) dotRun
  by_cases noVersion : dot = i
  · simp [noVersion] at h
  simp only [noVersion, ↓reduceIte] at h
  obtain ⟨room, roomRun, h⟩ := bind_inv h
  obtain ⟨_, roomVal⟩ := sub_ok roomRun
  by_cases short : room < 2#usize
  · simp [short] at h
  simp only [short, ↓reduceIte] at h
  have roomv : 2 ≤ room.val := by scalar_tac
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i2, i2Run, h⟩ := bind_inv h
  have i2v := add_ok i2Run
  replace i2v : i2.val = dot.val + 1 := by scalar_tac
  have version := (run_sound text dot .Hex i (by omega) bRun).2 rfl
  have rest := (run_sound text e .Future i2 inside h).2 rfl
  have dotLt : dot.val < e.val := by omega
  have dotIs : text.val[dot.val] = 46#u8 := get_of (d4 dotLt) (by omega)
  have vIs : text.val[a.val] = v := get_of vGot (by omega)
  have versionLen := seg_length text.val (a := i.val) (b := dot.val) (by omega)
  have restLen := seg_length text.val (a := i2.val) (b := e.val) inside
  have dotNe := ne_of_val noVersion
  refine ⟨v, seg text.val i.val dot.val, seg text.val i2.val e.val, isV, ?_, version, ?_, rest, ?_⟩
  · intro nil; rw [nil] at versionLen; simp at versionLen; omega
  · intro nil; rw [nil] at restLen; simp at restLen; omega
  · rw [seg_cons text.val lt (by omega), vIs, ← iv, seg_split text.val d1 dotLt inside, dotIs, ← i2v]
    simp

theorem ip_inner_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.ip_inner text a e = ok true) :
    Rfc3986.IPv6address (seg text.val a.val e.val) ∨ Rfc3986.IPvFuture (seg text.val a.val e.val) := by
  unfold uri.ip_inner at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inr (ip_future_sound inside h)
  · exact .inl (ipv6_sound inside bRun)

/-- `host [ ":" port ]`. -/
def HostPort (l : Bytes) : Prop :=
  ∃ host port, l = host ++ port ∧ Rfc3986.Host host ∧
    (port = [] ∨ ∃ digits, (∀ b ∈ digits, Rfc3986.digit b) ∧ port = 58#u8 :: digits)

theorem host_port_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.host_port text a e = ok true) : HostPort (seg text.val a.val e.val) := by
  unfold uri.host_port at h
  by_cases empty : a = e
  · rw [empty, seg_self]
    exact ⟨[], [], rfl, .inr (.inr .nil), .inl rfl⟩
  simp only [empty, ↓reduceIte] at h
  obtain ⟨o, oRead, h⟩ := bind_inv h
  obtain ⟨aIn, oGot⟩ := index_ok oRead
  have oIs : text.val[a.val] = o := get_of oGot aIn
  by_cases bracket : o = 91#u8
  · simp only [bracket, ↓reduceIte] at h
    obtain ⟨close, closeRun, h⟩ := bind_inv h
    by_cases ae : a.val ≤ e.val
    swap
    · rw [uri.find, uri.find_loop] at closeRun
      have : ¬ a < e := by scalar_tac
      simp only [this, ↓reduceIte, ok.injEq] at closeRun
      subst closeRun
      simp at h
    obtain ⟨c1, c2, _, c4⟩ := find_sound text e 93#u8 a close ae closeRun
    by_cases closeEnd : close = e
    · simp [closeEnd] at h
    simp only [closeEnd, ↓reduceIte] at h
    have closeLt : close.val < e.val := by have := ne_of_val closeEnd; omega
    have closeIs : text.val[close.val] = 93#u8 := get_of (c4 closeLt) (by omega)
    have aLt : a.val < close.val := by
      rcases Nat.lt_or_eq_of_le c1 with lt | same
      · exact lt
      · exfalso
        have := closeIs
        simp only [← same, oIs, bracket] at this
        exact absurd this (by decide)
    obtain ⟨i1, i1Run, h⟩ := bind_inv h
    have i1v := add_ok i1Run
    replace i1v : i1.val = a.val + 1 := by scalar_tac
    obtain ⟨b, bRun, h⟩ := bind_inv h
    cases b
    · simp at h
    simp only [↓reduceIte] at h
    have literal := ip_inner_sound (by omega) bRun
    obtain ⟨i2, i2Run, h⟩ := bind_inv h
    have i2v := add_ok i2Run
    replace i2v : i2.val = close.val + 1 := by scalar_tac
    have hostSpelled : seg text.val a.val (close.val + 1) =
        [91#u8] ++ seg text.val i1.val close.val ++ [93#u8] := by
      rw [seg_cons text.val (by omega) aIn, oIs, bracket, i1v,
        seg_append text.val (by omega : a.val + 1 ≤ close.val) (by omega : close.val ≤ close.val + 1),
        seg_one text.val (by omega), closeIs]
      simp
    have host : Rfc3986.Host (seg text.val a.val (close.val + 1)) :=
      .inl ⟨_, literal, hostSpelled⟩
    by_cases closed : i2 = e
    · simp only [closed, ↓reduceIte] at h
      have : e.val = close.val + 1 := by rw [← closed, i2v]
      rw [this]
      exact ⟨_, [], by simp, host, .inl rfl⟩
    simp only [closed, ↓reduceIte] at h
    obtain ⟨o3, o3Read, h⟩ := bind_inv h
    obtain ⟨_, o3Got⟩ := index_ok o3Read
    by_cases colon : o3 = 58#u8
    swap
    · simp [colon] at h
    simp only [colon, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i4, i4Run, h⟩ := bind_inv h
    have i4v := add_ok i4Run
    replace i4v : i4.val = close.val + 2 := by scalar_tac
    have digits := (run_sound text e .Digit i4 inside h).2 rfl
    have i2Lt : i2.val < e.val := by have := ne_of_val closed; omega
    have colonIs : text.val[close.val + 1] = 58#u8 := by
      rw [i2v] at o3Got; rw [get_of o3Got (by omega), colon]
    refine ⟨_, 58#u8 :: seg text.val i4.val e.val, ?_, host, .inr ⟨_, digits, rfl⟩⟩
    rw [seg_split text.val (by omega : a.val ≤ close.val + 1) (by omega) inside, colonIs, i4v]
  · simp only [bracket, ↓reduceIte] at h
    obtain ⟨colon, colonRun, h⟩ := bind_inv h
    by_cases ae : a.val ≤ e.val
    swap
    · have : e.val < a.val := by omega
      have : seg text.val a.val e.val = [] := by simp [seg]; omega
      rw [this]
      exact ⟨[], [], rfl, .inr (.inr .nil), .inl rfl⟩
    obtain ⟨k1, k2, _, k4⟩ := find_sound text e 58#u8 a colon ae colonRun
    obtain ⟨b, bRun, h⟩ := bind_inv h
    cases b
    · simp at h
    simp only [↓reduceIte] at h
    have regName := (run_sound text colon .RegName a (by omega) bRun).1
    by_cases noPort : colon = e
    · rw [← noPort]
      exact ⟨_, [], by simp, .inr (.inr regName), .inl rfl⟩
    simp only [noPort, ↓reduceIte] at h
    obtain ⟨i1, i1Run, h⟩ := bind_inv h
    have i1v := add_ok i1Run
    replace i1v : i1.val = colon.val + 1 := by scalar_tac
    have colonLt : colon.val < e.val := by have := ne_of_val noPort; omega
    have colonIs : text.val[colon.val] = 58#u8 := get_of (k4 colonLt) (by omega)
    have digits := (run_sound text e .Digit i1 inside h).2 rfl
    refine ⟨_, 58#u8 :: seg text.val i1.val e.val, ?_, .inr (.inr regName), .inr ⟨_, digits, rfl⟩⟩
    rw [seg_split text.val k1 colonLt inside, colonIs, i1v]

theorem authority_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.authority text a e = ok true) : Rfc3986.Authority (seg text.val a.val e.val) := by
  unfold uri.authority at h
  obtain ⟨at', atRun, h⟩ := bind_inv h
  by_cases ae : a.val ≤ e.val
  swap
  · have : seg text.val a.val e.val = [] := by simp [seg]; omega
    rw [this]
    exact ⟨[], [], [], rfl, .inl rfl, .inr (.inr .nil), .inl rfl⟩
  obtain ⟨t1, t2, _, t4⟩ := find_sound text e 64#u8 a at' ae atRun
  by_cases none : at' = e
  · simp only [none, ↓reduceIte] at h
    obtain ⟨host, port, spelled, isHost, isPort⟩ := host_port_sound inside h
    exact ⟨[], host, port, by simpa using spelled, .inl rfl, isHost, isPort⟩
  simp only [none, ↓reduceIte] at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = at'.val + 1 := by scalar_tac
  have atLt : at'.val < e.val := by have := ne_of_val none; omega
  have atIs : text.val[at'.val] = 64#u8 := get_of (t4 atLt) (by omega)
  have info := (run_sound text at' .Userinfo a (by omega) bRun).1
  obtain ⟨host, port, spelled, isHost, isPort⟩ := host_port_sound inside h
  refine ⟨seg text.val a.val at'.val ++ [64#u8], host, port, ?_, .inr ⟨_, info, rfl⟩, isHost, isPort⟩
  rw [seg_split text.val t1 atLt inside, atIs, ← iv, spelled]
  simp

/-! ## Paths -/

theorem run_head {P : Wire.Byte → Prop} {x : Wire.Byte} {t : Bytes} (h : Rfc3986.Run P (x :: t)) :
    P x ∨ x = 37#u8 := by
  cases h with
  | plain p _ => exact .inl p
  | escaped _ _ _ => exact .inr rfl

theorem slash_not_pchar : ¬ Rfc3986.pcharPlain 47#u8 := by
  simp [Rfc3986.pcharPlain, Rfc3986.unreserved, Rfc3986.alpha, Rfc3986.digit, Rfc3986.subDelim]

theorem path_segments {l : Bytes} (h : Rfc3986.Run (Cls .Path) l) :
    ∃ (first : Bytes) (segments : List Bytes), Rfc3986.Run Rfc3986.pcharPlain first ∧
      (∀ s ∈ segments, Rfc3986.Segment s) ∧ l = first ++ segments.flatMap (fun s => 47#u8 :: s) := by
  induction h with
  | nil => exact ⟨[], [], .nil, by simp, rfl⟩
  | @plain b rest pb _ ih =>
    obtain ⟨first, segments, hf, hs, spelled⟩ := ih
    by_cases slash : b.val = 47
    · have : b = 47#u8 := UScalar.eq_of_val_eq (by rw [slash]; rfl)
      subst this
      refine ⟨[], first :: segments, .nil, ?_, by simp [spelled]⟩
      intro s member
      rcases List.mem_cons.mp member with same | later
      · rw [same]; exact hf
      · exact hs s later
    · have pc : Rfc3986.pcharPlain b := by
        rcases pb with p | p
        · exact p
        · exact absurd p slash
      exact ⟨b :: first, segments, .plain pc hf, hs, by simp [spelled]⟩
  | @escaped high low rest hh hl _ ih =>
    obtain ⟨first, segments, hf, hs, spelled⟩ := ih
    exact ⟨37#u8 :: high :: low :: first, segments, .escaped hh hl hf, hs, by simp [spelled]⟩

theorem path_abempty_of {l : Bytes} (h : Rfc3986.Run (Cls .Path) l)
    (start : l = [] ∨ l.head? = some 47#u8) : Rfc3986.PathAbempty l := by
  obtain ⟨first, segments, hf, hs, spelled⟩ := path_segments h
  cases first with
  | nil => exact ⟨segments, hs, by simpa using spelled⟩
  | cons x t =>
    exfalso
    rcases start with empty | head
    · rw [spelled] at empty; simp at empty
    · rw [spelled] at head
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at head
      subst head
      rcases run_head hf with p | p
      · exact slash_not_pchar p
      · exact absurd p (by decide)

theorem path_rootless_of {l : Bytes} (h : Rfc3986.Run (Cls .Path) l) (nonempty : l ≠ [])
    (noSlash : l.head? ≠ some 47#u8) : Rfc3986.PathRootless l := by
  obtain ⟨first, segments, hf, hs, spelled⟩ := path_segments h
  cases first with
  | nil =>
    exfalso
    cases segments with
    | nil => exact nonempty (by simpa using spelled)
    | cons s rest => exact noSlash (by rw [spelled]; simp)
  | cons x t => exact ⟨x :: t, _, ⟨by simp, hf⟩, ⟨segments, hs, rfl⟩, spelled⟩

theorem hier_part_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.hier_part text a e = ok true) : Rfc3986.HierPart (seg text.val a.val e.val) := by
  unfold uri.hier_part at h
  by_cases empty : a = e
  · rw [empty, seg_self]; exact .inr (.inr (.inr rfl))
  simp only [empty, ↓reduceIte] at h
  obtain ⟨o, oRead, h⟩ := bind_inv h
  obtain ⟨aIn, oGot⟩ := index_ok oRead
  have oIs : text.val[a.val] = o := get_of oGot aIn
  by_cases ae : a.val < e.val
  swap
  · -- a past e: the run accepts the empty range
    have : seg text.val a.val e.val = [] := by simp [seg]; omega
    rw [this]; exact .inr (.inr (.inr rfl))
  have cons := seg_cons text.val ae aIn
  by_cases slash : o = 47#u8
  swap
  · simp only [slash, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
    have path := (run_sound text e .Path a inside h).1
    refine .inr (.inr (.inl (path_rootless_of path (by rw [cons]; simp) ?_)))
    rw [cons, oIs]; simpa using slash
  simp only [slash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i1, i1Run, h⟩ := bind_inv h
  have i1v := add_ok i1Run
  replace i1v : i1.val = a.val + 1 := by scalar_tac
  by_cases one : i1 = e
  · have : e.val = a.val + 1 := by rw [← one, i1v]
    rw [this, seg_one text.val aIn, oIs, slash]
    exact .inr (.inl (.inl rfl))
  simp only [one, ↓reduceIte] at h
  have i1Lt : a.val + 1 < e.val := by have := ne_of_val one; omega
  obtain ⟨o2, o2Read, h⟩ := bind_inv h
  obtain ⟨i1In, o2Got⟩ := index_ok o2Read
  have o2Is : text.val[a.val + 1] = o2 := by rw [i1v] at o2Got; exact get_of o2Got (by omega)
  have cons2 := seg_cons text.val (a := a.val + 1) (b := e.val) i1Lt (by omega)
  by_cases slash2 : o2 = 47#u8
  swap
  · simp only [slash2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
    have path := (run_sound text e .Path i1 inside h).1
    rw [i1v] at path
    have rootless := path_rootless_of path (by rw [cons2]; simp) (by rw [cons2, o2Is]; simpa using slash2)
    obtain ⟨first, rest, nz, ab, spelled⟩ := rootless
    refine .inr (.inl (.inr ⟨first, rest, nz, ab, ?_⟩))
    rw [cons, oIs, slash, spelled]
    rfl
  simp only [slash2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, i3Run, h⟩ := bind_inv h
  have i3v := add_ok i3Run
  replace i3v : i3.val = a.val + 2 := by scalar_tac
  obtain ⟨slashAt, slashRun, h⟩ := bind_inv h
  obtain ⟨s1, s2, _, s4⟩ := find_sound text e 47#u8 i3 slashAt (by omega) slashRun
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have auth := authority_sound (by omega) bRun
  have path := (run_sound text e .Path slashAt inside h).1
  have ab := path_abempty_of path (by
    by_cases atEnd : slashAt.val = e.val
    · left; rw [atEnd, seg_self]
    · right
      rw [seg_cons text.val (by omega) (by omega), get_of (s4 (by omega)) (by omega)]
      rfl)
  refine .inl ⟨_, _, auth, ab, ?_⟩
  rw [cons, oIs, slash, cons2, o2Is, slash2, ← i3v, seg_append text.val s1 s2]
  simp

theorem optional_query_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.optional_query text a e = ok true) :
    seg text.val a.val e.val = [] ∨ ∃ body, Rfc3986.Query body ∧ seg text.val a.val e.val =
      text.val[a.val]! :: body := by
  unfold uri.optional_query at h
  by_cases empty : a = e
  · rw [empty, seg_self]; exact .inl rfl
  simp only [empty, ↓reduceIte] at h
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = a.val + 1 := by scalar_tac
  by_cases ae : a.val < e.val
  swap
  · have : seg text.val a.val e.val = [] := by simp [seg]; omega
    exact .inl this
  have q := (run_sound text e .Query i inside h).1
  rw [iv] at q
  refine .inr ⟨_, q, ?_⟩
  rw [seg_cons text.val ae (by omega), getElem!_pos text.val a.val (by omega)]

/-! ## The URI -/

/-- RFC 3986 §3. Every octet string the translated `is_uri` accepts is a
`URI`: `scheme ":" hier-part [ "?" query ] [ "#" fragment ]`. -/
theorem is_uri_rfc (text : Slice U8) (accepted : uri.is_uri text = ok true) :
    JoseProtoSpec.Uri3986 text.val := by
  unfold uri.is_uri at accepted
  have h := accepted
  simp only at h
  obtain ⟨colon, colonRun, h⟩ := bind_inv h
  obtain ⟨c1, c2, _, c4⟩ := find_sound text (Slice.len text) 58#u8 0#usize colon (by simp) colonRun
  by_cases none : colon = Slice.len text
  · simp [none] at h
  simp only [none, ↓reduceIte] at h
  have lenv : (Slice.len text).val = text.val.length := rfl
  have colonLt : colon.val < text.val.length := by have := ne_of_val none; omega
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  have sch := scheme_sound (by omega) bRun
  obtain ⟨i, iRun, h⟩ := bind_inv h
  have iv := add_ok iRun
  replace iv : i.val = colon.val + 1 := by scalar_tac
  obtain ⟨hash, hashRun, h⟩ := bind_inv h
  obtain ⟨h1, h2, _, h4⟩ := find_sound text (Slice.len text) 35#u8 i hash (by omega) hashRun
  obtain ⟨question, questionRun, h⟩ := bind_inv h
  obtain ⟨q1, q2, _, q4⟩ := find_sound text hash 63#u8 i question h1 questionRun
  obtain ⟨b1, b1Run, h⟩ := bind_inv h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  have hier := hier_part_sound (by omega) b1Run
  obtain ⟨b2, b2Run, h⟩ := bind_inv h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  have query := optional_query_sound (by omega) b2Run
  have fragment := optional_query_sound (by omega) h
  refine ⟨seg text.val 0 colon.val, seg text.val i.val question.val,
    seg text.val question.val hash.val, seg text.val hash.val text.val.length, sch, hier, ?_, ?_, ?_⟩
  · rcases query with empty | ⟨body, isQuery, spelled⟩
    · exact .inl empty
    · refine .inr ⟨body, isQuery, ?_⟩
      have qLt : question.val < hash.val := by
        rcases Nat.lt_or_eq_of_le q2 with lt | same
        · exact lt
        · rw [same, seg_self] at spelled; simp at spelled
      rw [spelled, getElem!_pos text.val question.val (by omega), get_of (q4 qLt) (by omega)]
  · rcases fragment with empty | ⟨body, isQuery, spelled⟩
    · exact .inl (by rw [← lenv]; exact empty)
    · refine .inr ⟨body, isQuery, ?_⟩
      have hLt : hash.val < text.val.length := by
        rcases Nat.lt_or_eq_of_le (show hash.val ≤ text.val.length by omega) with lt | same
        · exact lt
        · rw [lenv, ← same, seg_self] at spelled; simp at spelled
      rw [← lenv, spelled, getElem!_pos text.val hash.val (by omega), get_of (h4 (by omega)) (by omega)]
  · have whole : text.val = seg text.val 0 text.val.length := by simp [seg]
    conv => lhs; rw [whole]
    rw [seg_split text.val (by omega : 0 ≤ colon.val) colonLt (le_refl _), get_of (c4 (by omega)) (by omega),
      ← iv, seg_append text.val (q1 : i.val ≤ question.val) (by omega : question.val ≤ text.val.length),
      seg_append text.val (q2 : question.val ≤ hash.val) (by omega : hash.val ≤ text.val.length)]
    simp

/-- RFC 7519 §2. Every octet string the translated `string_or_uri` accepts
is a `StringOrURI`: if it contains `:`, it is an RFC 3986 `URI`. -/
theorem string_or_uri_rfc (text : Slice U8) (accepted : uri.string_or_uri text = ok true) :
    JoseProtoSpec.StringOrURI JoseProtoSpec.Uri3986 text.val := by
  unfold uri.string_or_uri at accepted
  simp only at accepted
  obtain ⟨found, foundRun, h⟩ := bind_inv accepted
  intro hasColon
  by_cases none : found = Slice.len text
  · exfalso
    obtain ⟨_, _, before, _⟩ := find_sound text (Slice.len text) 58#u8 0#usize found (by simp) foundRun
    have whole : seg text.val (0#usize).val found.val = text.val := by
      rw [none]; simp [seg]
    rw [whole] at before
    exact before _ hasColon rfl
  simp only [none, ↓reduceIte] at h
  exact is_uri_rfc text h

end JoseUriRfc
