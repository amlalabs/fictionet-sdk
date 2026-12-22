module

public import QpackProofs.Effect.Body
public import QpackProofs.Effect.Held
import all FictionetProtoQpack.Groups.decoder_Decoder_decode_section
import all FictionetProtoQpack.Groups.decoder_Decoder_hold
import all FictionetProtoQpack.Groups.decoder_carrier_of

@[expose] public section

set_option autoImplicit false

/-! # One encoded field section (RFC 9204 sections 2.1.2, 2.2.1, 4.5)

`decode_section_spec`: the translated `decode_section` on stream `sid` gives
the outcome `Qpack.decodeSection` gives, and leaves the decoder holding the
state `DecoderState.afterSection` describes. The two outcomes the spec does
not have are the decoder's resource refusals: `TooLarge` exactly when the
section's representations overrun the arena's budget (`Exceeds`), and
`Full` exactly when the spec holds the section and the decoder already holds
as many sections as it was made for. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

/-- Section 4.5.1: `bytes` starts with a section prefix that reads to Required
Insert Count `ric` and Base `base`, its representations from `here`. -/
structure PrefixRead (lim : Qpack.Limits) (st : Qpack.DecoderState) (bytes : Qpack.Bytes)
    (ric base here : Nat) where
  b0 : UInt8
  r0 : Qpack.Bytes
  enc : Nat
  b1 : UInt8
  r2 : Qpack.Bytes
  delta : Nat
  split : bytes = b0 :: r0
  readRic : Qpack.readInt lim .requiredInsertCount 8 b0 r0 = .ok (enc, b1 :: r2)
  decRic : Qpack.decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc = some ric
  readDelta : Qpack.readInt lim .deltaBase 7 b1 r2 = .ok (delta, bytes.drop here)
  decBase : Qpack.decodeBase ric (b1.toNat ≥ 0x80) delta = some base

/-- Named witness for `SectionOutcome ... .TooLarge`. -/
structure SectionTooLarge (lim : Qpack.Limits) (pol : Qpack.DecoderPolicy)
    (st : Qpack.DecoderState) (sid : Nat) (bytes : Qpack.Bytes) (budget : Nat) where
  ric : Nat
  base : Nat
  here : Nat
  decodeEq : Qpack.decodeSection lim pol st sid bytes =
    Qpack.decodeBody lim pol st.table ric base (bytes.drop here) (Qpack.isRequestStream sid)
  exceeds : Exceeds lim st.table ric base budget (bytes.drop here)
  prefixRead : PrefixRead lim st bytes ric base here

/-- What `decode_section` may give for the octets `bytes` on stream `sid`,
against `Qpack.decodeSection`, with `ls` the arena's lines. -/
def SectionOutcome (lim : Qpack.Limits) (pol : Qpack.DecoderPolicy) (st : Qpack.DecoderState)
    (sid : Nat) (bytes : Qpack.Bytes) (budget heldMax : Nat) (ls : List Qpack.FieldLine) :
    decoder.Outcome → Prop
  | .Blocked ric base here => Qpack.decodeSection lim pol st sid bytes =
      .blocked ⟨sid, ric.val, base.val, bytes.drop here.val⟩
  | .Decoded ric => Qpack.decodeSection lim pol st sid bytes = .decoded ric.val ls ∧
      linesSize ls ≤ budget
  | .Failed s => Qpack.decodeSection lim pol st sid bytes = .error (scopeError s)
  | .TooLarge => Nonempty (SectionTooLarge lim pol st sid bytes budget)
  | .Full => (∃ b, Qpack.decodeSection lim pol st sid bytes = .blocked b) ∧
      st.blocked.length = heldMax

/-- The spec's outcome a decoder outcome stands for, when it is one of the
spec's. -/
def specOutcome (sid : Nat) (bytes : Qpack.Bytes) (ls : List Qpack.FieldLine) :
    decoder.Outcome → Option Qpack.SectionOutcome
  | .Blocked ric base here => some (.blocked ⟨sid, ric.val, base.val, bytes.drop here.val⟩)
  | .Decoded ric => some (.decoded ric.val ls)
  | .Failed s => some (.error (scopeError s))
  | .TooLarge => none
  | .Full => none

theorem carrier_of_spec (stream : U64) :
    ∃ c, decoder.carrier_of stream = ok c ∧ isRequest c = Qpack.isRequestStream stream.val := by
  unfold decoder.carrier_of
  simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  have h4 : (4#u64).val = 4 := rfl
  rw [h4]
  by_cases h : stream.val % 4 = 0
  · have hb : (stream.val % 4 == 0) = true := by simp [h]
    simp only [hb, ↓reduceIte]
    exact ⟨_, rfl, by simp [isRequest, Qpack.isRequestStream, h]⟩
  · have hb : (stream.val % 4 == 0) = false := by simp [h]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [isRequest, Qpack.isRequestStream, h]⟩


theorem eraseDups_length_le (l : List Nat) : l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
  cases l with
  | nil => simp
  | cons a rest =>
    rw [List.eraseDups_cons, List.length_cons]
    have hf := List.length_filter_le (fun b => !b == a) rest
    have := ih _ (by simp at h; omega) (rest.filter fun b => !b == a) rfl
    simp at h ⊢; omega

omit so sr ss in
theorem rows_push (d : decoder.Decoder O R S H) (_h : HeldOk d) (hlt : d.held_count.val < (sh.view d.held).length)
    (x : decoder.Held) :
    ((sh.view d.held).set d.held_count x).val.take (d.held_count.val + 1) = rows d ++ [x] := by
  apply List.ext_getElem
  · have : (sh.view d.held).length = (sh.view d.held).val.length := rfl
    simp [rows]; omega
  · intro i h1 h2
    simp only [List.length_take, Slice.set_val_eq, List.length_set] at h1
    simp only [List.getElem_take, rows]
    by_cases hi : i = d.held_count.val
    · subst hi
      simp [List.getElem_append_right]
    · have : i < d.held_count.val := by omega
      rw [List.getElem_append_left (by have : (sh.view d.held).length = (sh.view d.held).val.length := rfl; simp; omega)]
      simp [Ne.symm hi]

/-- Named result of `decoder.Decoder.hold`. -/
structure HoldOut (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (stream : U64) (p : decoder.Prefix) (here : Usize) (rest : Qpack.Bytes) where
  o : decoder.Outcome
  d' : decoder.Decoder O R S H
  eq : decoder.Decoder.hold so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream p here = ok (o, d')
  limits : d'.limits = d.limits
  excess : d'.excess = d.excess
  outcome :
    let ic := st.table.insertCount
    let ids := Qpack.blockedStreamIds st.blocked ic
    let ids := if p.required.val > ic ∧ stream.val ∉ ids then stream.val :: ids else ids
    if ids.length > st.blockedStreams then o = .Failed .Connection ∧ d' = d
    else if st.blocked.length = (sh.view d.held).length then o = .Full ∧ d' = d
    else o = .Blocked p.required p.base here ∧ (sh.view d'.held).length = (sh.view d.held).length ∧
      DecoderHolds d' { st with blocked := st.blocked ++
        [⟨stream.val, p.required.val, p.base.val, rest⟩] }

/-- Section 2.2.1 and 2.1.2: holding a section on a blocked stream. -/
theorem hold_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (hd : DecoderHolds d st)
    (stream : U64) (p : decoder.Prefix) (hp : PrefixOk p) (here : Usize) (rest : Qpack.Bytes) :
    Nonempty (HoldOut d st stream p here rest) := by
  have hm := hd.rows
  obtain ⟨n, hn, hnv⟩ := blocked_count_spec d hd.held d.inserted
  rw [hd.inserted, ← blockedStreamIds_eq hm] at hnv
  have hlen := hm.length
  have hcount : (rows d).length = d.held_count.val := by
    simp [rows]; exact hd.held
  have hnle : n.val ≤ d.held_count.val := by
    rw [hnv, ← hcount, hlen]
    calc (Qpack.blockedStreamIds st.blocked st.table.insertCount).length
        ≤ (st.blocked.filter fun b => decide (b.ric > st.table.insertCount)).length := by
          simp only [Qpack.blockedStreamIds, Qpack.streamIds]
          exact (eraseDups_length_le _).trans (by simp)
      _ ≤ st.blocked.length := List.length_filter_le _ _
  have hroom := hd.held_room
  have hheld := hd.held
  -- the count of blocked streams the section would leave
  obtain ⟨m, hm1, hmv⟩ : ∃ m, (if p.required > d.inserted then (do
        let b ← decoder.Decoder.blocks so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream d.inserted
        if b then ok n else n + 1#usize) else ok n) = ok m ∧
      m.val = (if p.required.val > st.table.insertCount ∧
        stream.val ∉ Qpack.blockedStreamIds st.blocked st.table.insertCount
        then stream.val :: Qpack.blockedStreamIds st.blocked st.table.insertCount
        else Qpack.blockedStreamIds st.blocked st.table.insertCount).length := by
    by_cases hgt : p.required > d.inserted
    · have hgt' := (UScalar.lt_equiv _ _).mp hgt
      rw [hd.inserted] at hgt'
      simp only [hgt, ↓reduceIte, blocks_spec d hd.held, bind_ok]
      have hiff : ((rows d).any fun r => r.stream = stream &&
          decide (r.required.val > d.inserted.val)) = true ↔
          stream.val ∈ Qpack.blockedStreamIds st.blocked st.table.insertCount := by
        rw [hd.inserted]; exact blocks_iff hm stream _
      by_cases hb : ((rows d).any fun r => r.stream = stream &&
          decide (r.required.val > d.inserted.val)) = true
      · simp only [hb, ↓reduceIte]
        refine ⟨n, rfl, ?_⟩
        rw [ite_eq_right (by intro h; exact h.2 (hiff.mp hb)), hnv]
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have h1 := hd.held; have h2 := hd.held_room; simp only [HeldOk] at h1
        have one : (1#usize).val = 1 := rfl
        obtain ⟨m, hm2, hm2v⟩ := ok_of_spec (Usize.add_spec (x := n) (y := 1#usize)
          (by scalar_tac))
        refine ⟨m, hm2, ?_⟩
        have hnot : stream.val ∉ Qpack.blockedStreamIds st.blocked st.table.insertCount := by
          intro x; have := hiff.mpr x; rw [hb] at this; cases this
        rw [ite_eq_left ⟨hgt', hnot⟩, hm2v, hnv]
        simp
    · simp only [hgt, ↓reduceIte]
      refine ⟨n, rfl, ?_⟩
      have : ¬ p.required.val > st.table.insertCount := by
        rw [← hd.inserted]; exact fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
      rw [ite_eq_right (fun h => this h.1), hnv]
  by_cases hover : m > d.blocked_streams
  · have := (UScalar.lt_equiv _ _).mp hover
    exact ⟨{
      o := .Failed .Connection, d' := d,
      eq := by simp only [decoder.Decoder.hold, hn, bind_ok, hm1, hover, ↓reduceIte]
      limits := rfl, excess := rfl,
      outcome := by dsimp only; rw [← hmv, ite_eq_left (by rw [← hd.blocked]; exact this)]; exact ⟨rfl, rfl⟩ }⟩
  · have hover' : ¬ m.val > st.blockedStreams := by
      rw [← hd.blocked]; exact fun x => hover ((UScalar.lt_equiv _ _).mpr x)
    by_cases hfull : d.held_count >= Slice.len (sh.view d.held)
    · have := (UScalar.le_equiv _ _).mp hfull
      rw [Slice.len_val] at this
      have h1 := hd.held; simp only [HeldOk] at h1
      have e : (sh.view d.held).length = (sh.view d.held).val.length := rfl
      exact ⟨{
        o := .Full, d' := d,
        eq := by simp only [decoder.Decoder.hold, hn, bind_ok, hm1, hover, ↓reduceIte, sh.as_ref, hfull]
        limits := rfl, excess := rfl,
        outcome := by
          dsimp only
          rw [← hmv, ite_eq_right hover', ite_eq_left (by rw [← hlen, hcount]; omega)]
          exact ⟨rfl, rfl⟩ }⟩
    · have hlt : d.held_count.val < (sh.view d.held).length := by
        have : ¬ (sh.view d.held).length ≤ d.held_count.val := fun x =>
          hfull ((UScalar.le_equiv _ _).mpr (by rw [Slice.len_val]; exact x))
        omega
      obtain ⟨back, hmh, hback⟩ := sh.as_mut d.held
      let entry := decoder.Held.mk stream p.required p.base
      have hset := held_set d.held back hback d.held_count entry
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (Usize.add_spec (x := d.held_count) (y := 1#usize)
        (by scalar_tac))
      refine ⟨{
        o := .Blocked p.required p.base here
        d' := { d with held := back ((sh.view d.held).set d.held_count entry), held_count := c }
        eq := by
          have hupd := slice_update (sh.view d.held) d.held_count entry hlt
          simp only [entry] at hupd
          simp only [decoder.Decoder.hold, hn, bind_ok, hm1, hover, ↓reduceIte, sh.as_ref, hfull,
            hmh, uncurry_apply_pair, hupd, hc]
          rfl
        limits := rfl, excess := rfl, outcome := ?_ }⟩
      dsimp only
      rw [← hmv, ite_eq_right hover', ite_eq_right (by intro heq; rw [← hlen, hcount] at heq; have := hlt; omega)]
      refine ⟨rfl, by simp [hset], ?_⟩
      have hrows : ((sh.view d.held).set d.held_count entry).val.take c.val =
          rows d ++ [entry] := by
        rw [hcv]
        exact rows_push d hd.held hlt _
      have hl2 : ((sh.view d.held).set d.held_count entry).length =
          (sh.view d.held).length := by
        simp
      exact {
        table := hd.table
        room := hd.room
        scratch := hd.scratch
        max := hd.max
        capacity := hd.capacity
        capacity_le := hd.capacity_le
        size_le := hd.size_le
        inserted := hd.inserted
        inserted_lt := hd.inserted_lt
        live := hd.live
        blocked := hd.blocked
        held := by
          show c.val ≤ (sh.view (back ((sh.view d.held).set d.held_count entry))).length
          rw [hset, hl2, hcv]; have := hlt; have one : (1#usize).val = 1 := rfl; have e2 : (sh.view d.held).length = (sh.view d.held).val.length := rfl; omega
        rows := by
          show HeldMatch ((sh.view (back ((sh.view d.held).set d.held_count entry))).val.take c.val) _
          rw [hset, hrows]; exact hm.append rfl
        limits := hd.limits
        held_room := by
          show (sh.view (back ((sh.view d.held).set d.held_count entry))).length < _
          rw [hset, hl2]; exact hd.held_room
        held_bounds := by
          show ∀ r ∈ (sh.view (back ((sh.view d.held).set d.held_count entry))).val.take c.val, _
          rw [hset, hrows]
          intro r hr
          rcases List.mem_append.mp hr with h | h
          · exact hd.held_bounds r h
          · simp at h; subst h; exact hp }


/-- The spec state after an outcome the decoder holds a state for. -/
def SectionState (d : decoder.Decoder O R S H) (st : Qpack.DecoderState) (sid : Nat) (bytes : Qpack.Bytes)
    (ls : List Qpack.FieldLine) (o : decoder.Outcome) (d' : decoder.Decoder O R S H) : Prop :=
  match specOutcome sid bytes ls o with
  | some so => DecoderHolds d' (st.afterSection sid so)
  | none => d' = d

theorem afterSection_error (st : Qpack.DecoderState) (sid : Nat) (e : Qpack.QpackError) :
    st.afterSection sid (.error e) = st := rfl

/-- A decoded section on a stream that holds nothing leaves the held
sections as they are. -/
theorem holds_after_decoded (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (sid : Nat) (hnot : sid ∉ Qpack.streamIds st.blocked)
    (ric : Nat) (ls : List Qpack.FieldLine) :
    DecoderHolds d (st.afterSection sid (.decoded ric ls)) := by
  have he : st.blocked.eraseP (·.streamId == sid) = st.blocked := by
    apply List.eraseP_of_forall_not
    intro b hb hsid
    apply hnot
    simp only [Qpack.streamIds, List.mem_eraseDups, List.mem_map]
    exact ⟨b, hb, by simpa using hsid⟩
  simp only [Qpack.DecoderState.afterSection]
  split <;> exact { hd with rows := by simpa [he] using hd.rows }


theorem oct_and_128 (b : U8) : ((b &&& 128#u8) != 0#u8) = decide ((PrefixIntRefines.oct b).toNat ≥ 0x80) := by
  have hv : (PrefixIntRefines.oct b).toNat = b.val := PrefixIntRefines.oct_toNat b
  rw [hv]
  have hlt : b.val < 256 := by have := b.hmax; simp at this; omega
  have hand : (b &&& 128#u8).val = b.val &&& 128 := by simp
  by_cases h : b.val ≥ 128
  · have : b.val &&& 128 ≠ 0 := fun z => by
      have := (PrefixIntRefines.and128 b.val hlt).mp z; omega
    have hne : (b &&& 128#u8) ≠ 0#u8 := by
      intro x; have := congrArg UScalar.val x; rw [hand] at this; simp at this; omega
    simp [hne, h]
  · have : b.val &&& 128 = 0 := (PrefixIntRefines.and128 b.val hlt).mpr (by omega)
    have heq : (b &&& 128#u8) = 0#u8 := UScalar.val_eq_imp _ _ (by rw [hand, this]; rfl)
    simp [heq]; omega

/-- Section 4.5: one encoded field section on stream `stream`. -/
theorem decode_section_spec (d : decoder.Decoder O R S H) (st : Qpack.DecoderState)
    (hd : DecoderHolds d st) (stream : U64) (sec : Slice U8) (out : decoder.Lines LO LL)
    (hb : 2 * sec.val.length ≤ Usize.max) (hs : Storage out) :
    ∃ o d' out', decoder.Decoder.decode_section so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m lo.r lo.m ll.r ll.m d stream sec out = ok (o, d', out') ∧
      (d'.limits = d.limits ∧ d'.excess = d.excess) ∧ out'.budget = out.budget ∧
      ∃ ls, LinesHolds out' ls ∧
      SectionOutcome (limsOf d) (policyOf d.excess) st stream.val (octs sec.val) out.budget.val
        (sh.view d.held).length ls o ∧
      SectionState d st stream.val (octs sec.val) ls o d' := by
  unfold decoder.Decoder.decode_section
  obtain ⟨cl⟩ := clear_spec out hs
  let o1 := cl.out
  have hc := cl.eq
  have ho1 := cl.holds
  have hb1 := cl.budget
  have hs1 : Storage o1 := ho1.storage
  simp only [hc, bind_ok]
  obtain ⟨carrier, hcar, hcarv⟩ := carrier_of_spec stream
  simp only [hcar, bind_ok]
  have N8 : (8#u8).val = (⟨8, by decide, by decide⟩ : PrefixInt.PrefixSize).n := rfl
  have N7 : (7#u8).val = (⟨7, by decide, by decide⟩ : PrefixInt.PrefixSize).n := rfl
  obtain ⟨r, hr, hrv⟩ := read_int_spec d.limits hd.limits .requiredInsertCount sec 0#usize 8#u8
    _ N8 (by simp)
  simp only [hr, bind_ok]
  -- the spec reads the same prefix
  have dropped : octs (sec.val.drop (0#usize).val) = octs sec.val := by simp
  rw [dropped] at hrv
  cases r with
  | Err f =>
    obtain ⟨s, hs2, hsv⟩ := section_fail_spec f carrier
    simp only [hs2, bind_ok]
    exists .Failed s, d, o1
    refine ⟨rfl, ⟨rfl, rfl⟩, hb1, ?_⟩
    exists []
    refine ⟨ho1, ?_, hd⟩
    simp only [SectionOutcome]
    rw [hsv, hcarv]
    cases h : octs sec.val with
    | nil =>
      rw [h] at hrv
      simp only [readIntAt, Except.error.injEq] at hrv
      simp only [Qpack.decodeSection]
      cases f <;> simp [failOf] at hrv
      rfl
    | cons b0 r0 =>
      rw [h] at hrv
      simp only [readIntAt] at hrv
      simp only [Qpack.decodeSection, hrv]
  | Ok q =>
    obtain ⟨enc, i1⟩ := q
    obtain ⟨hread, hlt1, hle1⟩ := hrv
    have henc : enc.val ≤ 2 ^ 62 - 1 := readIntAt_le hread
    obtain ⟨b0, r0, hsplit⟩ : ∃ b0 r0, octs sec.val = b0 :: r0 := by
      cases h : octs sec.val with
      | nil => rw [h] at hread; cases hread
      | cons b0 r0 => exact ⟨b0, r0, rfl⟩
    rw [hsplit] at hread
    simp only [readIntAt] at hread
    obtain ⟨req, hreq, hreqv, hreqle⟩ := required_insert_count_spec d.max_capacity d.inserted enc
      (by rw [hd.inserted]; exact hd.inserted_lt) (by omega)
    simp only [uncurry_apply_pair, hreq, bind_ok]
    have hdec : Qpack.decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc.val =
        req.map (fun v => v.val) := by rw [hreqv, hd.max, hd.inserted]
    cases req with
    | none =>
      exists .Failed .Connection, d, o1
      refine ⟨rfl, ⟨rfl, rfl⟩, hb1, ?_⟩
      exists []
      refine ⟨ho1, ?_, hd⟩
      simp only [SectionOutcome, Qpack.decodeSection, hsplit, hread, hdec, Option.map_none]
      rfl
    | some required =>
      have hrle := hreqle required rfl
      obtain ⟨r1, hr1, hr1v⟩ := read_int_spec d.limits hd.limits .deltaBase sec i1 7#u8 _ N7
        hle1
      simp only [hr1, bind_ok]
      cases r1 with
      | Err f =>
        obtain ⟨s, hs2, hsv⟩ := section_fail_spec f carrier
        simp only [hs2, bind_ok]
        exists .Failed s, d, o1
        refine ⟨rfl, ⟨rfl, rfl⟩, hb1, ?_⟩
        exists []
        refine ⟨ho1, ?_, hd⟩
        simp only [SectionOutcome, Qpack.decodeSection, hsplit, hread, hdec, Option.map_some]
        rw [hsv, hcarv]
        cases h1 : octs (sec.val.drop i1.val) with
        | nil =>
          rw [h1] at hr1v
          simp only [readIntAt, Except.error.injEq] at hr1v
          cases f <;> simp [failOf] at hr1v
          rfl
        | cons b1 r2 =>
          rw [h1] at hr1v
          simp only [readIntAt] at hr1v
          simp only [hr1v]
      | Ok q1 =>
        obtain ⟨delta, i5⟩ := q1
        obtain ⟨hread1, hlt5, hle5⟩ := hr1v
        have hdelta : delta.val ≤ 2 ^ 62 - 1 := readIntAt_le hread1
        have hi1 : i1.val < sec.val.length := by omega
        obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec sec i1 (by simpa using hi1))
        simp only [hx, bind_ok, lift, uncurry_apply_pair]
        obtain ⟨b1, r2, h1, hb1v⟩ : ∃ b1 r2, octs (sec.val.drop i1.val) = b1 :: r2 ∧ b1 = PrefixIntRefines.oct x := by
          refine ⟨PrefixIntRefines.oct x, octs (sec.val.drop (i1.val + 1)), ?_, rfl⟩
          rw [List.drop_eq_getElem_cons hi1, hxv]
          rfl
        rw [h1] at hread1
        simp only [readIntAt] at hread1
        have hneg := oct_and_128 x
        rw [← hb1v] at hneg
        have hreq63 : required.val < 2 ^ 63 := by
          have := d.max_capacity.hmax
          have : d.max_capacity.val / 32 < 2 ^ 59 := by
            have := usize_lt d.max_capacity; omega
          have := hd.inserted_lt; rw [← hd.inserted] at this
          simp only [insertedMax] at this; omega
        obtain ⟨bo, hbo, hbov⟩ := base_of_spec required delta ((x &&& 128#u8) != 0#u8) hreq63
          (by omega)
        simp only [hbo, bind_ok]
        rw [hneg] at hbov
        cases bo with
        | none =>
          exists .Failed .Either, d, o1
          refine ⟨rfl, ⟨rfl, rfl⟩, hb1, ?_⟩
          exists []
          refine ⟨ho1, ?_, hd⟩
          simp only [SectionOutcome, Qpack.decodeSection, hsplit, hread, hdec, Option.map_some, h1, hread1]
          rw [← hbov]
          rfl
        | some base =>
          have hbase := hbov
          simp only [Option.map_some] at hbase
          have hp : PrefixOk (decoder.Prefix.mk required base) := by
            refine ⟨hreq63, ?_⟩
            simp only [Qpack.decodeBase] at hbase
            split at hbase
            · split at hbase
              · cases hbase
              · injection hbase with hbase; show base.val < _; omega
            · injection hbase with hbase; show base.val < _; omega
          have hrest : octs (sec.val.drop i5.val) = (octs sec.val).drop i5.val := octs_drop _ _
          have hspec : Qpack.decodeSection (limsOf d) (policyOf d.excess) st stream.val (octs sec.val) =
              (if required.val > st.table.insertCount ∨ stream.val ∈ Qpack.streamIds st.blocked then
                (if (if required.val > st.table.insertCount ∧
                      stream.val ∉ Qpack.blockedStreamIds st.blocked st.table.insertCount
                    then stream.val :: Qpack.blockedStreamIds st.blocked st.table.insertCount
                    else Qpack.blockedStreamIds st.blocked st.table.insertCount).length >
                    st.blockedStreams then .error Qpack.dfConnection
                 else .blocked ⟨stream.val, required.val, base.val, octs (sec.val.drop i5.val)⟩)
              else Qpack.decodeBody (limsOf d) (policyOf d.excess) st.table required.val base.val
                (octs (sec.val.drop i5.val)) (Qpack.isRequestStream stream.val)) := by
            simp only [Qpack.decodeSection, hsplit, hread, hdec, Option.map_some, h1, hread1, ← hbase]
          have hgo : (required.val > st.table.insertCount ∨ stream.val ∈ Qpack.streamIds st.blocked) →
              ∃ o d' out', (do
                  let (o2, self1) ← decoder.Decoder.hold so.r so.m sr.r sr.m ss.r ss.m sh.r sh.m d stream (decoder.Prefix.mk required base) i5
                  ok (o2, self1, o1)) = ok (o, d', out') ∧
                (d'.limits = d.limits ∧ d'.excess = d.excess) ∧ out'.budget = out.budget ∧
                ∃ ls, LinesHolds out' ls ∧
                SectionOutcome (limsOf d) (policyOf d.excess) st stream.val (octs sec.val)
                  out.budget.val (sh.view d.held).length ls o ∧
                SectionState d st stream.val (octs sec.val) ls o d' := by
            intro hcond
            obtain ⟨ho⟩ := hold_spec d st hd stream (decoder.Prefix.mk required base) hp i5
              (octs (sec.val.drop i5.val))
            exists ho.o, ho.d', o1
            refine ⟨by rw [ho.eq]; simp only [bind_ok, uncurry_apply_pair], ⟨ho.limits, ho.excess⟩, hb1, ?_⟩
            exists []
            refine ⟨ho1, ?_⟩
            have hv3 := ho.outcome
            dsimp only at hv3
            by_cases hover : (if required.val > st.table.insertCount ∧
                stream.val ∉ Qpack.blockedStreamIds st.blocked st.table.insertCount
                then stream.val :: Qpack.blockedStreamIds st.blocked st.table.insertCount
                else Qpack.blockedStreamIds st.blocked st.table.insertCount).length > st.blockedStreams
            · rw [ite_eq_left hover] at hv3
              obtain ⟨ho_eq, hd_eq⟩ := hv3
              rw [ho_eq, hd_eq]
              refine ⟨?_, hd⟩
              simp only [SectionOutcome]
              rw [hspec, ite_eq_left hcond, ite_eq_left hover]; rfl
            · rw [ite_eq_right hover] at hv3
              by_cases hfull : st.blocked.length = (sh.view d.held).length
              · rw [ite_eq_left hfull] at hv3
                obtain ⟨ho_eq, hd_eq⟩ := hv3
                rw [ho_eq, hd_eq]
                refine ⟨⟨⟨⟨stream.val, required.val, base.val, octs (sec.val.drop i5.val)⟩, ?_⟩, hfull⟩, rfl⟩
                rw [hspec, ite_eq_left hcond, ite_eq_right hover]
              · rw [ite_eq_right hfull] at hv3
                obtain ⟨ho_eq, _, hh'⟩ := hv3
                rw [ho_eq]
                refine ⟨?_, ?_⟩
                · simp only [SectionOutcome]
                  rw [hspec, ite_eq_left hcond, ite_eq_right hover, hrest]
                · simp only [SectionState, specOutcome, Qpack.DecoderState.afterSection]
                  rw [← hrest]
                  exact hh'
          by_cases hgt : required > d.inserted
          · simp only [hgt, ↓reduceIte]
            exact hgo (Or.inl (by rw [← hd.inserted]; exact (UScalar.lt_equiv _ _).mp hgt))
          · simp only [hgt, ↓reduceIte, holds_spec d hd.held, bind_ok]
            have hgt' : ¬ required.val > st.table.insertCount := by
              rw [← hd.inserted]; exact fun x => hgt ((UScalar.lt_equiv _ _).mpr x)
            by_cases hh : ((rows d).any fun r => r.stream = stream) = true
            · simp only [hh, ↓reduceIte]
              exact hgo (Or.inr ((holds_iff hd.rows stream).mp hh))
            · simp only [hh, Bool.false_eq_true, ↓reduceIte]
              have hnin : stream.val ∉ Qpack.streamIds st.blocked := fun x =>
                hh ((holds_iff hd.rows stream).mpr x)
              have hnot : ¬ (required.val > st.table.insertCount ∨
                  stream.val ∈ Qpack.streamIds st.blocked) := by
                rintro (x | x); exact hgt' x; exact hnin x
              rw [ite_eq_right hnot] at hspec
              obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
                (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
                  { start := i5 } sec (by show i5.val ≤ sec.val.length; omega))
              simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs, bind_ok]
              have hsb : 2 * s.val.length ≤ Usize.max := by rw [hsv]; simp; omega
              obtain ⟨db⟩ := decode_body_spec d st hd s hsb
                (decoder.Prefix.mk required base) hp carrier o1 hs1
              have hdb_eq := db.eq
              simp only [o1] at hdb_eq
              simp only [hdb_eq, bind_ok, uncurry_apply_pair]
              have hso : octs s.val = octs (sec.val.drop i5.val) := by rw [hsv]
              have hbo := db.outcome
              rw [hso, hcarv] at hbo
              exists db.o, d, db.out'
              refine ⟨rfl, ⟨rfl, rfl⟩, by rw [db.budget, hb1], ?_⟩
              exists db.ls
              refine ⟨db.holds, ?_⟩
              cases ho_eq : db.o with
              | Decoded r =>
                rw [ho_eq] at hbo
                obtain ⟨hr, hdb, hfit⟩ := hbo
                refine ⟨⟨by rw [hspec, hdb, hr], by rw [← hb1]; exact hfit⟩, ?_⟩
                exact holds_after_decoded d st hd _ hnin _ _
              | Failed sc =>
                rw [ho_eq] at hbo
                exact ⟨by simp only [SectionOutcome]; rw [hspec, hbo], hd⟩
              | TooLarge =>
                rw [ho_eq] at hbo
                exact ⟨⟨{
                  ric := required.val, base := base.val, here := i5.val
                  decodeEq := by rw [hspec, ← hrest]
                  exceeds := by rw [← hrest, ← hb1]; exact hbo
                  prefixRead := {
                    b0 := b0, r0 := r0, enc := enc.val, b1 := b1, r2 := r2, delta := delta.val,
                    split := hsplit, readRic := by rw [hread, h1], decRic := by rw [hdec]; rfl,
                    readDelta := by rw [hread1, hrest, hsplit], decBase := hbase.symm }
                }⟩, rfl⟩
              | Blocked a b c => rw [ho_eq] at hbo; exact absurd hbo id
              | Full => rw [ho_eq] at hbo; exact absurd hbo id


end QpackRefines
