module

public import FictionetProtoJose
public import Jose.Facts.ProtoSpec
public import JoseProofs.Effect.Jwk
import all FictionetProtoJose.Groups.uri_Class
import all FictionetProtoJose.Groups.uri_dec_octet
import all FictionetProtoJose.Groups.uri_find_double_colon_loop
import all FictionetProtoJose.Groups.uri_find_loop
import all FictionetProtoJose.Groups.uri_h16
import all FictionetProtoJose.Groups.uri_ip_future
import all FictionetProtoJose.Groups.uri_ip_inner
import all FictionetProtoJose.Groups.uri_ipv4
import all FictionetProtoJose.Groups.uri_ipv6
import all FictionetProtoJose.Groups.uri_is_alpha
import all FictionetProtoJose.Groups.uri_is_digit
import all FictionetProtoJose.Groups.uri_is_hex
import all FictionetProtoJose.Groups.uri_is_pchar
import all FictionetProtoJose.Groups.uri_is_sub_delim
import all FictionetProtoJose.Groups.uri_is_unreserved
import all FictionetProtoJose.Groups.uri_last_piece
import all FictionetProtoJose.Groups.uri_pieces_loop
import all FictionetProtoJose.Groups.uri_plain
import all FictionetProtoJose.Groups.uri_run_loop

/-!
# Effect lemmas for URI character classes, loops, and IP address recognizers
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

theorem ne_of_val {x y : Usize} (h : x ≠ y) : x.val ≠ y.val := fun same => h (UScalar.eq_of_val_eq same)

/-! ## Character classes -/

theorem is_alpha_true {o : U8} (h : uri.is_alpha o = ok true) : Rfc3986.alpha o := by
  simp [uri.is_alpha] at h
  simp [Rfc3986.alpha]
  scalar_tac

theorem is_alpha_s : uri.is_alpha 115#u8 = ok true := by
  simp [uri.is_alpha]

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

theorem escapes_scheme : uri.escapes .Scheme = ok false := by rfl
theorem escapes_digit : uri.escapes .Digit = ok false := by rfl
theorem escapes_hex : uri.escapes .Hex = ok false := by rfl
theorem escapes_future : uri.escapes .Future = ok false := by rfl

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

theorem run_fn_sound (text : Slice U8) (start stop : Usize) (c : uri.Class)
    (inside : stop.val ≤ text.val.length) (h : uri.run text start stop c = ok true) :
    Rfc3986.Run (Cls c) (seg text.val start.val stop.val) ∧
      (uri.escapes c = ok false → ∀ b ∈ seg text.val start.val stop.val, Cls c b) := by
  unfold uri.run at h
  exact run_sound text stop c start inside h

theorem run_of_ge (text : Slice U8) (start stop : Usize) (c : uri.Class)
    (ge : stop.val ≤ start.val) : uri.run text start stop c = ok true := by
  unfold uri.run
  rw [uri.run_loop]
  have hlt : ¬ start < stop := by scalar_tac
  simp [hlt]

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

theorem find_fn_sound (text : Slice U8) (start stop : Usize) (o : U8) (r : Usize)
    (le : start.val ≤ stop.val) (h : uri.find text start stop o = ok r) :
    start.val ≤ r.val ∧ r.val ≤ stop.val ∧ (∀ b ∈ seg text.val start.val r.val, b ≠ o) ∧
      (r.val < stop.val → text.val[r.val]? = some o) := by
  unfold uri.find at h
  exact find_sound text stop o start r le h

theorem find_of_ge (text : Slice U8) (start stop : Usize) (o : U8)
    (ge : stop.val ≤ start.val) : uri.find text start stop o = ok stop := by
  unfold uri.find
  rw [uri.find_loop]
  have hlt : ¬ start < stop := by scalar_tac
  simp [hlt]

theorem find_at_match (text : Slice U8) (start stop : Usize) (o : U8)
    (lt : start.val < stop.val) (read : text.index_usize start = ok o) :
    uri.find text start stop o = ok start := by
  unfold uri.find
  rw [uri.find_loop]
  have hlt : start < stop := lt
  simp [hlt, read]

theorem find_step_ne (text : Slice U8) (start next stop : Usize) (x o : U8)
    (lt : start.val < stop.val) (read : text.index_usize start = ok x) (hne : x ≠ o)
    (hnext : start + 1#usize = ok next) :
    uri.find text start stop o = uri.find text next stop o := by
  unfold uri.find
  conv_lhs => rw [uri.find_loop]
  have hlt : start < stop := lt
  simp [hlt, read, hne, hnext]

/-! ## IPv4, IPv6, and IPvFuture productions -/

theorem dec_octet_sound {text : Slice U8} {a e : Usize} (inside : e.val ≤ text.val.length)
    (h : uri.dec_octet text a e = ok true) : Rfc3986.DecOctet (seg text.val a.val e.val) := by
  unfold uri.dec_octet at h
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  have digits := (run_fn_sound text a e .Digit inside bRun).2 escapes_digit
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
    refine .inr (.inl ?_)
    exists x, text.val[a.val + 1]
    refine ⟨by rw [sp, xIs], ?_, ?_, dy⟩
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
  · refine .inr (.inr (.inl ?_))
    exists text.val[a.val + 1], text.val[a.val + 2]
    exact ⟨by rw [sp, firstIs, isOne], d1, d2⟩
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
  · refine .inr (.inr (.inr (.inl ?_)))
    exists second, text.val[a.val + 2]
    refine ⟨by rw [sp, firstIs, isTwo, secondIs], ?_, ?_, d2⟩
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
  · rw [find_of_ge text a e 46#u8 (by omega)] at h
    simp at h
  obtain ⟨first, firstRun, h⟩ := bind_inv h
  obtain ⟨f1, f2, _, f4⟩ := find_fn_sound text a e 46#u8 first ae firstRun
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
  obtain ⟨s1, s2, _, s4⟩ := find_fn_sound text i e 46#u8 second (by omega) secondRun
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
  obtain ⟨t1, t2, _, t4⟩ := find_fn_sound text i1 e 46#u8 third (by omega) thirdRun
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
  exists seg text.val a.val first.val, seg text.val (first.val + 1) second.val,
    seg text.val (second.val + 1) third.val, seg text.val (third.val + 1) e.val
  refine ⟨o1, o2, o3, ?_⟩
  refine ⟨o4, ?_⟩
  rw [seg_split text.val f1 firstLt inside, d1,
    seg_split text.val (by omega : first.val + 1 ≤ second.val) secondLt inside, d2,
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
  have hex := (run_fn_sound text a e .Hex inside h).2 escapes_hex
  have lt : a.val < e.val := by scalar_tac
  have le4 : size.val ≤ 4 := by scalar_tac
  rw [Rfc3986.H16, seg_length text.val inside]
  exact ⟨by omega, by omega, hex⟩

/-- `count( h16 ":" )` written out. -/
abbrev flat (groups : List Bytes) : Bytes := groups.flatMap (fun group => group ++ [58#u8])

/-- What `pieces` reads after `base` pieces: groups of `h16 ":"`, then a final
`h16`, or an `IPv4address` where `last` allows one. -/
inductive Pieces (last : uri.Last) (l : Bytes) (base count : Nat) : Prop where
  | mk (groups : List Bytes) (final : Bytes)
      (hs : ∀ g ∈ groups, Rfc3986.H16 g)
      (spelled : l = flat groups ++ final)
      (ends : (Rfc3986.H16 final ∧ count = base + groups.length + 1) ∨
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
    exact .mk [] _ (by simp) (by simp) (.inr ⟨ls32, ipv4_sound inside b2Run, by scalar_tac⟩)
  · simp only [↓reduceIte] at h
    obtain ⟨i, iRun, h⟩ := bind_inv h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    have iv := add_ok iRun
    exact .mk [] _ (by simp) (by simp) (.inl ⟨h16_sound inside bRun, by scalar_tac⟩)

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
  obtain ⟨s1, s2, _, s4⟩ := find_fn_sound text at' e 58#u8 stop (by omega) stopRun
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
  cases pieces_loop_sound text e last at1 base1 count inside h with
  | mk groups final hs spelled ends =>
    have colon : text.val[stop.val] = 58#u8 := get_of (s4 stopLt) (by omega)
    refine .mk (seg text.val at'.val stop.val :: groups) final ?_ ?_ ?_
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
  rcases h with ⟨empty, _⟩ | hp
  · exact .inl empty
  · cases hp with
    | mk groups final hs spelled ends =>
      rcases ends with ⟨f, c⟩ | ⟨wrong, _⟩
      · refine .inr ?_
        exists groups, final
        exact ⟨by omega, hs, f, spelled⟩
      · cases wrong

/-- The three shapes of the part after `"::"`. -/
inductive TailShape (l : Bytes) (count : Nat) : Prop where
  | empty (hl : l = []) (hc : count = 0)
  | one (h16 : Rfc3986.H16 l) (hc : count = 1)
  | many (m : Nat) (groups low : Bytes) (gs : Rfc3986.Groups m groups)
      (ls : Rfc3986.Ls32 low) (spelled : l = groups ++ low) (hc : count = m + 2)

theorem tail_of {l : Bytes} {count : Nat} (h : (l = [] ∧ count = 0) ∨ Pieces .Ls32 l 0 count) :
    TailShape l count := by
  rcases h with ⟨hl, hc⟩ | hp
  · exact .empty hl hc
  cases hp with
  | mk gs final hs spelled ends =>
    rcases ends with ⟨f, c⟩ | ⟨_, four, c⟩
    · rcases List.eq_nil_or_concat gs with none | ⟨init, g, rfl⟩
      · subst none
        exact .one (by simpa [spelled] using f) (by simpa using c)
      · have hgs : Rfc3986.Groups init.length (flat init) :=
          ⟨init, rfl, fun x m => hs x (by simp [m]), rfl⟩
        have hls : Rfc3986.Ls32 (g ++ [58#u8] ++ final) := by
          refine .inl ?_
          exists g, final
          exact ⟨hs g (by simp), f, rfl⟩
        exact .many init.length (flat init) (g ++ [58#u8] ++ final) hgs hls
          (by rw [spelled]; simp) (by simp at c; omega)
    · exact .many gs.length (flat gs) final ⟨gs, rfl, hs, rfl⟩ (.inr four) spelled (by simpa using c)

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
      cases tail_of (pieces_sound inside oRun) with
      | empty _ zero => omega
      | one _ one => omega
      | many m groups low gs ls spelled c =>
        have six : m = 6 := by omega
        subst six
        refine .inl ?_
        exists groups, low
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
  cases tail_of rightPieces with
  | empty empty zero =>
    refine .inr (.inr (.inr (.inr ⟨_, leading_of leftPieces (by omega), by rw [empty]; simp⟩)))
  | one f one =>
    refine .inr (.inr (.inr (.inl ?_)))
    exists seg text.val a.val double.val, seg text.val (double.val + 2) e.val
    exact ⟨leading_of leftPieces (by omega), f, rfl⟩
  | many m groups low gs ls tail c =>
    by_cases small : m ≤ 4
    · refine .inr (.inr (.inl ?_))
      exists 4 - m, seg text.val a.val double.val, groups, low
      refine ⟨by omega, leading_of leftPieces (by omega), ?_, ?_⟩
      · rw [show 4 - (4 - m) = m by omega]
        exact gs
      · exact ⟨ls, by rw [tail]; simp⟩
    · have five : m = 5 := by omega
      subst five
      have noLeft : seg text.val a.val double.val = [] := by
        rcases leftPieces with ⟨empty, _⟩ | hp
        · exact empty
        · cases hp with
          | mk _ _ _ _ ends =>
            rcases ends with ⟨_, c'⟩ | ⟨wrong, _⟩
            · omega
            · cases wrong
      refine .inr (.inl ?_)
      exists groups, low
      exact ⟨gs, ls, by rw [noLeft, tail]; simp⟩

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
  obtain ⟨d1, d2, _, d4⟩ := find_fn_sound text i e 46#u8 dot (by omega) dotRun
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
  have version := (run_fn_sound text i dot .Hex (by omega) bRun).2 escapes_hex
  have rest := (run_fn_sound text i2 e .Future inside h).2 escapes_future
  have dotLt : dot.val < e.val := by omega
  have dotIs : text.val[dot.val] = 46#u8 := get_of (d4 dotLt) (by omega)
  have vIs : text.val[a.val] = v := get_of vGot (by omega)
  have versionLen := seg_length text.val (a := i.val) (b := dot.val) (by omega)
  have restLen := seg_length text.val (a := i2.val) (b := e.val) inside
  have dotNe := ne_of_val noVersion
  exists v, seg text.val i.val dot.val, seg text.val i2.val e.val
  refine ⟨isV, ?_, version, ?_⟩
  · intro nil; rw [nil] at versionLen; simp at versionLen; omega
  · refine ⟨?_, rest, ?_⟩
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

end JoseUriRfc
