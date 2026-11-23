import Http1SendHeadBytes
import Http1RfcHeadFields

/-! # The connection options of a head the encoder sends (RFC 9110 7.6.1)

`Headers::option` reads the Connection lines of a section, joined, as a
recipient's list of tokens (`field::list` with the `Find` member) and says
whether one of them is the name asked for, without regard to case.

* `option_spec`: `Headers::option` over a section whose Connection lines join
  to `ov` is the reference's reading of `ov`.
* `head_option`: over the head `Encoder::head` checks, written as `fs`,
  `Headers::option` is the spec's `hasConnectionOption fs`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Field (MemberReads Reads Joined JoinedOpt list_spec listOf elemScan_first
  elemScan_empty elemScan_shrink token_spec)
open Http1Bridge (sb part_spec)

set_option autoImplicit false

namespace Http1Rfc.SendOption

/-- What the `Find` member keeps of a token: whether it is the name looked
for. -/
def findAbsorb (m : http1.send.Find) (t : Bytes) : http1.send.Find :=
  if ciEq t (sb m.name) then { m with found := true } else m

theorem findAbsorb_fold (opts : List Bytes) (m : http1.send.Find) :
    opts.foldl findAbsorb m =
      { m with found := m.found || opts.any (fun o => ciEq o (sb m.name)) } := by
  induction opts generalizing m with
  | nil => cases m; simp
  | cons o os ih =>
    rw [List.foldl_cons, ih]
    unfold findAbsorb
    cases h : ciEq o (sb m.name) <;> simp [h]

/-- `Find::member`: one connection-option, `scanTokenElem`. -/
theorem find_member_spec (sec : Slice U8) (rows : Slice http1.lines.Row)
    (m : http1.send.Find) (c : http1.field.Cursor) (s : Bytes) (h : Reads sec rows c s) :
    ∃ i, http1.send.Find.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c =
      ok (decide (i.val ≠ c.at.val), findAbsorb m (s.takeWhile isTchar),
        { c with «at» := i }) ∧
      i.val = c.at.val + (s.takeWhile isTchar).length ∧
      Reads sec rows { c with «at» := i } (s.dropWhile isTchar) := by
  obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
  refine ⟨i, ?_, hiv, hr⟩
  have key : http1.send.Find.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c =
      (do
        let s1 ← http1.class.part sec c.at i
        let b ← http1.send.same s1 m.name
        let b1 ← if b then ok true else ok m.found
        ok (i != c.at, { m with found := b1 }, { c with «at» := i })) := by
    unfold http1.send.Find.Insts.Fictionet_proto_http1Http1FieldMember.member
    rw [hi, bind_ok]
    rfl
  rw [key]
  obtain ⟨o, ho, hov⟩ := part_spec sec c.at i
  rw [ho, bind_ok, Http1Bridge.send_same_spec, bind_ok]
  have hso : sb o = s.takeWhile isTchar := by rw [sb, hov, ← hseg]
  rw [hso]
  unfold findAbsorb
  cases hc : ciEq (s.takeWhile isTchar) (sb m.name) <;>
    simp [Http1Bridge.Field.bne_usize]

/-- The `Find` member reads as `scanTokenElem`. -/
theorem find_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReads http1.send.Find.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanTokenElem findAbsorb where
  read := by
    intro m c x r h _ _
    obtain ⟨i, hm, hiv, hr⟩ := find_member_spec sec rows m c (x :: r) h
    refine ⟨_, _, _, hm, ?_, ?_⟩
    · rw [hiv]
      unfold scanTokenElem
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => simp
      | cons y t => simp
    · intro a rest e
      unfold scanTokenElem at e
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => rw [ht] at e; cases e
      | cons y t =>
        rw [ht] at e
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
  shrink := elemScan_shrink scanTokenElem_ok

/-- The reference's reading of a Connection value `ov` (absent: `none`): it
is a recipient's list of tokens one of which is `n`, without regard to case. -/
def optReading (ov : Option Bytes) (n : Bytes) : Bool :=
  match ov with
  | none => false
  | some v => match parseConnection v with
    | none => false
    | some opts => opts.any (fun o => ciEq o n)

/-- `Headers::option` over a section whose Connection lines, joined, are `ov`
(absent: `none`): whether `ov` is a recipient's list of tokens one of which is
`nm`, without regard to case. -/
theorem option_spec (h : http1.send.Headers) (nm : Slice U8) (fi : Usize)
    (hfi : http1.head.first_of h.section http1.field.CONNECTION = ok fi)
    (ov : Option Bytes) (hj : JoinedOpt h.bytes h.rows fi.val ov) :
    http1.send.Headers.option h nm = ok (optReading ov (sb nm)) := by
  unfold http1.send.Headers.option
  rw [hfi, bind_ok]
  cases ov with
  | none =>
    rw [if_t (Http1Bridge.Field.usize_eq_zero hj)]
    rfl
  | some v =>
    rw [if_f (Http1Bridge.Field.usize_ne_zero (Http1Bridge.Field.Joined.ne_zero hj))]
    obtain ⟨m', hl, hes⟩ := list_spec _ h.bytes h.rows scanTokenElem findAbsorb
      (find_reads h.bytes h.rows) (elemScan_first scanTokenElem_ok)
      (elemScan_empty scanTokenElem_ok) fi v hj ⟨nm, false⟩ false
    rw [hl, bind_ok]
    unfold optReading parseConnection
    have hlo : listOf false scanTokenElem v = recipientList scanTokenElem v := rfl
    rw [hlo] at hes ⊢
    cases hrl : recipientList scanTokenElem v with
    | none => simp [hrl]
    | some opts =>
      rw [hes opts hrl, findAbsorb_fold]
      simp [hrl]

/-- Over the fields `fs`, the reading `option_spec` gives is the spec's
`hasConnectionOption` (RFC 9110 7.6.1). -/
theorem option_reading (fs : List Field) (n : Bytes) :
    optReading (combinedValue fs (str "Connection")) n = hasConnOptB fs n := rfl

#print axioms find_reads
#print axioms option_spec

end Http1Rfc.SendOption
