import TcpLayerTopHandshakeSynRecvTake
import TcpLayerTier1

/-! # Phase 1 (`Handshake`): `Tcp.take_general` for a LISTEN or SYN-SENT row

`TcpLayerTopHandshakeSynRecvTake.take_general_synReceived_spec` states
`Tcp.take_general` past `find_for` for a SYN-RECEIVED row, the only state
whose arrival can end in `settle_listen` (lib.rs `take_general`:
`was_syn_recv & matches!(st, State::Listen)`). For a row that is not
SYN-RECEIVED before the arrival there is no settling: the host after the
arrival is the row written back, with the row's report flag.

* `take_general_listen_spec`: the row was LISTEN.
* `take_general_synSent_spec`: the row was SYN-SENT.

Each is the only place `Tcp.take_general`'s body is unfolded for its state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTakeRow

theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r := by
  subst h
  cases r with
  | mk row => cases row; rfl

/-- What `Tcp.take_general` does with a segment `find_for` sends to slot
`at_`, once `tick_row_for_take` left the slot open (`false`) as `s2` holding
`row2`, for a row whose state before the arrival is `st0` (LISTEN or
SYN-SENT: no settling). -/
def TakeOut {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32) : Prop :=
  ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    Tcp.take_general mem s net bytes sy ce now = ok (.Untaken, s2)) ∧
  (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (r1, row') →
      ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
      (r1 = .None →
        Tcp.take_general mem s net bytes sy ce now =
          ok (.Row at_, { s2 with rows := back (some row'),
                                  reports_owed := row'.reports.pending || s2.reports_owed })) ∧
      (∀ s4, r1 ≠ .None →
        Tcp.owe_with_ts mem { s2 with rows := back (some row'),
                                      reports_owed := row'.reports.pending || s2.reports_owed }
          ends r1 tos hop present 0#u32 ecr = ok s4 →
        Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s4)))

theorem no_opening_reset {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn)
    (writeBack : Option (conn.Conn Bf Rn) → Rw) (sg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ =
      ok (some row, writeBack))
    (notListen : row.state ≠ .Listen) (notTimeWait : row.state ≠ .TimeWait) :
    Tcp.listen_syn_would_owe_reset mem s at_ sg mss = ok false := by
  obtain ⟨opt, back, read, write⟩ := laws.rows.1 s.rows at_
  rw [selected] at write
  have readSelected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read
  rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem s at_ row sg mss readSelected]
  cases state : row.incarnation.state <;>
    first
    | exact absurd state notListen
    | exact absurd state notTimeWait
    | simp only [Bool.and_false]

set_option hygiene false in
macro "read_general_take" : tactic => `(tactic| (
  unfold Tcp.take_general
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg, bind_ok, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hmarks with ⟨hst, rfl, rfl⟩ | ⟨e, hst, rfl⟩ <;>
    simp only [hst, bind_ok, uncurry_apply_pair] <;>
    first
    | rw [seg_stamps_none sg hst]
    | rw [seg_stamps_some sg _ hst]))

-- The shared writeback proof for the selected state.
set_option hygiene false in
macro "take_selected_row" hst2:ident opening:ident "after" dispatch:tacticSeq : tactic => `(tactic| (
  unfold TakeOut
  read_general_take
  all_goals
    ($dispatch:tacticSeq)
    rw [(owedLaw laws).as_ref, bind_ok]
    refine ⟨fun ⟨hfull, hwr⟩ => ?_, fun hnot r1 row' tos hop harr hm => ?_⟩
    · simp only [eq_true hfull, ↓reduceIte]; rw [hrw hfull, bind_ok, hwr]
      simp only [↓reduceIte]
    · obtain ⟨hm1, hm2⟩ := hm
      by_cases hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)
      all_goals first
        | (have hwr : wr = false := by
             cases wr with
             | false => rfl
             | true => exact absurd ⟨hfull, rfl⟩ hnot
           simp only [eq_true hfull, ↓reduceIte]; rw [hrw hfull, bind_ok, hwr]
           simp only [Bool.false_eq_true, ↓reduceIte]
           rw [$opening:ident hfull, bind_ok]
           simp only [Bool.false_eq_true, ↓reduceIte])
        | simp only [eq_false hfull, ↓reduceIte]
      all_goals
        rw [hmut, bind_ok]
        simp only [uncurry_apply_pair]
        have typedState : row2.incarnation.state = _ := $hst2:ident
        simp only [typedState, bind_ok, uncurry_apply_pair]
        rw [with_state_self row2 _ $hst2:ident, harr, bind_ok]
        simp only [uncurry_apply_pair]
        by_cases hc : row'.state = .Closed ∨ row'.state = .Listen
        all_goals first
          | (obtain ⟨rfl, rfl⟩ := hm1 hc
             rcases hc with hs | hs <;>
               simp only [hs, bind_ok, ↓reduceIte, uncurry_apply_pair, Bool.true_and,
                 Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_eq_true])
          | (have hc' : row'.state ≠ .Closed ∧ row'.state ≠ .Listen :=
               ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
             obtain ⟨htos, rfl⟩ := hm2 hc'
             cases hs : row'.incarnation.state <;>
               first
               | exact absurd hs hc'.1
               | exact absurd hs hc'.2
               | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, htos,
                   Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false])
        all_goals
          cases r1 with
          | None =>
            refine ⟨fun _ => ?_, fun s4 hne _ => absurd rfl hne⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_or,
                Bool.false_or]
          | Reset q =>
            refine ⟨fun h => (by cases h), fun s4 _ howe => ?_⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, Bool.true_or, Bool.false_or] at howe <;>
              simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
              erw [howe, bind_ok]
          | ResetAck q =>
            refine ⟨fun h => (by cases h), fun s4 _ howe => ?_⟩
            cases hpend : row'.reports.pending <;>
              simp only [hpend, Bool.true_or, Bool.false_or] at howe <;>
              simp only [hpend, bind_ok, Bool.false_eq_true, ↓reduceIte, hends] <;>
              erw [howe, bind_ok]))

set_option hygiene false in
macro "take_row_proof" hst2:ident opening:ident : tactic => `(tactic| (
  take_selected_row $hst2:ident $opening:ident after
    rw [hfind, bind_ok]
    dsimp only
    rw [htick, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]))

set_option hygiene false in
macro "take_row_proof" hst2:ident : tactic => `(tactic| (
  have opening (_ : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :=
    TcpLayerTopHandshakeTakeRow.no_opening_reset mem laws s2 at_ row2 back sg decoded.options.mss hmut
      (by rw [$hst2:ident]; exact conn.State.noConfusion)
      (by rw [$hst2:ident]; exact conn.State.noConfusion)
  take_row_proof $hst2:ident opening))

/-- `Tcp.take_general` for a segment `find_for` sends to a LISTEN row. -/
theorem take_general_listen_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .Listen)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2 opening

/-- After a closing tick, the real receive selects the listener with a
second lookup and uses the already computed arrival time. -/
theorem take_general_after_tick_listen_room_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (true, s2))
    (next : Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .Listen)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wr : Bool) (room : s2.owed_len ≠ Slice.len ((owedLaw laws).view s2.owed)) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  have hrw (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := (room full).elim
  have opening (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false := (room full).elim
  take_selected_row hst2 opening after
    rw [hfind, bind_ok]
    dsimp only
    rw [htick, bind_ok]
    simp only [uncurry_apply_pair, ↓reduceIte]
    rw [next, bind_ok]
    dsimp only

/-- A listener found after expiry checks both reset gates before mutation.
With space available it takes the same selected listener directly. -/
theorem take_general_after_tick_listen_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (true, s2))
    (next : Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .Listen)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wr opening : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hopening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok opening) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends
      (wr || opening) present ecr := by
  cases opening
  · simp only [Bool.or_false]
    take_selected_row hst2 hopening after
      rw [hfind, bind_ok]
      dsimp only
      rw [htick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [next, bind_ok]
      dsimp only
  · simp only [Bool.or_true]
    constructor
    · rintro ⟨full, _⟩
      read_general_take
      all_goals
        rw [hfind, bind_ok]
        dsimp only
        rw [htick, bind_ok]
        simp only [uncurry_apply_pair, ↓reduceIte]
        rw [next, bind_ok]
        dsimp only
        rw [(owedLaw laws).as_ref, bind_ok]
        simp only [full, ↓reduceIte]
        rw [hrw full, bind_ok]
        cases wr
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hopening full, bind_ok]
          rfl
        · rfl
    · intro canTake
      have room : s2.owed_len ≠ Slice.len ((owedLaw laws).view s2.owed) :=
        fun full => canTake ⟨full, rfl⟩
      exact (take_general_after_tick_listen_room_spec mem laws s net bytes sy ce now now1 decoded sg
        initial at_ clocked s2 row2 back ends present ecr hclk hdec hseg hign hmarks hfind htick
        next hmut hst2 hends true room).2 canTake

/-- `Tcp.take_general` for a segment `find_for` sends to a SYN-SENT row. -/
theorem take_general_synSent_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .SynSent)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

/-- `Tcp.take_general` for a segment selecting a LAST-ACK row. -/
theorem take_general_lastAck_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .LastAck)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2


#print axioms take_general_lastAck_spec

#print axioms take_general_listen_spec
#print axioms take_general_after_tick_listen_room_spec
#print axioms take_general_after_tick_listen_spec
#print axioms take_general_synSent_spec

end TcpLayerTopHandshakeTakeRow
