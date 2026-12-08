import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::take_general`, the one place proofs read it

`take_general` is the general arrival path: it steps the host clock, decodes
the segment, drops a SYN the host ignores, finds the row the segment is for
(ticking that row's timers first, and finding again if the tick closed it),
checks for a TIME-WAIT hand-off to a listener (`time_wait_handoff`), refuses
the segment when the reset ring is full and the target row (or listener SYN)
would owe a reset, closes a handing-off TIME-WAIT row (`end_time_wait`), then
runs the target row's arrival (`arrive_row_with`), seats any inherited
TIME-WAIT hand-off state on `SYN-RECEIVED`, and owes any reply it gives.

`take_general_effect` states what a run of it does as `Run`: one constructor
per outcome, each naming the calls the run made and what they answered. It
is the only proof that unfolds `Tcp.take_general`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The TSval of the segment's TSopt, which a reset it causes echoes (`0`
without one, RFC 7323 §4.2). -/
def stampEcr (sg : arrive.Seg) : U32 :=
  match sg.stamps with
  | none => 0#u32
  | some (v, _) => v

/-- Target slot for the arrival and full-ring reset check: the handed-off
listener when `handed = some listener`, else the matched row `at_`. -/
def handoffSlot (handed : Option Usize) (at_ : Usize) : Usize :=
  match handed with
  | none => at_
  | some listener => listener

/-- The marks of the reset a row owes after an arrival: none for a row left
`CLOSED` or `LISTEN`, else the row's TOS, hop limit and TSval. -/
inductive ResetFields (row : conn.Conn Bf Rn) : U8 → Option U8 → U32 → Prop
  | quiet (state : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) :
      ResetFields row 0#u8 none 0#u32
  | live {tos : U8} {tsVal : U32}
      (closed : row.incarnation.state ≠ .Closed) (listen : row.incarnation.state ≠ .Listen)
      (readTos : conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 0#u64 arrive.RST = ok tos)
      (readTsVal : conn.Conn.reset_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok tsVal) :
      ResetFields row tos row.settings.hop_limit tsVal

/-- Closing the matched TIME-WAIT row on hand-off (`end_time_wait`), or writing
it back unchanged when no hand-off happens (or the slot is empty). -/
inductive HandOff (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (handed : Option Usize) :
    Tcp M Bf Rn Rw Ow → Option U64 → Prop
  | none (noHand : handed = none) :
      HandOff s at_ handed s none
  | vacant {listener : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
      (hand : handed = some listener)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back)) :
      HandOff s at_ handed { s with rows := back none } none
  | live {listener : Usize} {twRow twRow1 : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw}
      (hand : handed = some listener)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some twRow, back))
      (ended : conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst twRow = ok twRow1) :
      HandOff s at_ handed { s with rows := back (some twRow1), reports_owed := true }
        (some twRow.incarnation.send.max)

/-- Recording the inherited `send.max` floor on the new `SYN-RECEIVED` row
when handing off from TIME-WAIT (`refresh_cold_mask`). -/
inductive FinishHandoff (prevMax : Option U64) (row1 : conn.Conn Bf Rn) :
    conn.Conn Bf Rn → Prop
  | none (isNone : prevMax = none) :
      FinishHandoff prevMax row1 row1
  | other (pm : U64) (isSome : prevMax = some pm)
      (notSynRecv : row1.incarnation.state ≠ .SynReceived) :
      FinishHandoff prevMax row1 row1
  | synRecv (pm : U64) {row2 : conn.Conn Bf Rn} (isSome : prevMax = some pm)
      (synRecv : row1.incarnation.state = .SynReceived)
      (refresh : conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row1 with reopen := { from_tw := true, prev_max := pm } } = ok row2) :
      FinishHandoff prevMax row1 row2

/-- The reply the row gave is owed: nothing for no reply, else the reset is
pushed with `owe_with_ts`. -/
inductive Owe (h : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (tsVal : U32) : Tcp M Bf Rn Rw Ow → Prop
  | none (noReply : reply = .None) : Owe h network decoded sg reply tos hop tsVal h
  | reset {ends : conn.Ends} {h' : Tcp M Bf Rn Rw Ow} (replied : reply ≠ .None)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (owe : Tcp.owe_with_ts mem h ends reply tos hop sg.stamps.isSome tsVal (stampEcr sg) = ok h') :
      Owe h network decoded sg reply tos hop tsVal h'

/-- The target row at `at1` takes the segment: `arrive_row_with` on it (with
`twOffers`), any inherited `prevMax` seated on `SYN-RECEIVED`, the row written
back, its report flag raised, and its reply owed. -/
inductive Arrive (h : Tcp M Bf Rn Rw Ow) (at1 : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool) (eff : U64)
    (twOffers : Bool) (prevMax : Option U64) : Tcp M Bf Rn Rw Ow → Prop
  | vacant {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at1 = ok (none, back)) :
      Arrive h at1 network bytes decoded sg ce eff twOffers prevMax { h with rows := back none }
  | live {row row1 row2 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {reply : arrive.Reply} {tos : U8} {hop : Option U8} {tsVal : U32}
      {owed : Tcp M Bf Rn Rw Ow}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at1 = ok (some row, back))
      (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key decoded sg bytes network
        decoded.fields.source_port decoded.fields.destination_port ce twOffers eff = ok (reply, row1))
      (finish : FinishHandoff mem prevMax row1 row2)
      (fields : ResetFields mem row2 tos hop tsVal)
      (owe : Owe mem (if row2.reports.pending
          then { h with rows := back (some row2), reports_owed := true }
          else { h with rows := back (some row2) })
        network decoded sg reply tos hop tsVal owed) :
      Arrive h at1 network bytes decoded sg ce eff twOffers prevMax owed

/-- The segment at the row `at_` the host found for it: checks `time_wait_handoff`,
keeps the old row when the candidate listener has no send room, refuses a
reset when its ring is full, and otherwise takes on the selected row. -/
inductive AtRow (h : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool) (eff : U64) :
    Arrived → Tcp M Bf Rn Rw Ow → Prop
  | noSendRoom
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss 0#u32 =
          ok (core.result.Result.Err ())) :
      AtRow h at_ network bytes decoded sg ce eff (.Row at_) h
  | refused {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss 0#u32 =
          ok (core.result.Result.Ok (twOffers, handed)))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (wouldReset : Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok true) :
      AtRow h at_ network bytes decoded sg ce eff .Untaken h
  | refusedSyn {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss 0#u32 =
          ok (core.result.Result.Ok (twOffers, handed)))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (noRowReset : Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok false)
      (wouldReset : Tcp.listen_syn_would_owe_reset mem h (handoffSlot handed at_) sg
        decoded.options.mss = ok true) :
      AtRow h at_ network bytes decoded sg ce eff .Untaken h
  | taken {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      {h1 h' : Tcp M Bf Rn Rw Ow} {prevMax : Option U64}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss 0#u32 =
          ok (core.result.Result.Ok (twOffers, handed)))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (room : h.owed_len = Slice.len owed →
        Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok false ∧
        Tcp.listen_syn_would_owe_reset mem h (handoffSlot handed at_) sg
          decoded.options.mss = ok false)
      (hand : HandOff mem h at_ handed h1 prevMax)
      (arrive : Arrive mem h1 (handoffSlot handed at_) network bytes decoded sg ce eff
        twOffers prevMax h') :
      AtRow h at_ network bytes decoded sg ce eff (.Row (handoffSlot handed at_)) h'

/-- The decoded segment on the host `s1` (clock stepped to `eff`): no row,
so `Untaken` or a reset owed; or the row `find_for` names, after its tick,
or the row found again when the tick closed it. -/
inductive Found (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (ce : Bool) (eff : U64) : Arrived → Tcp M Bf Rn Rw Ow → Prop
  | untaken {owed : Slice Owed}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok owed)
      (full : s1.owed_len = Slice.len owed) :
      Found s1 network bytes decoded sg ce eff .Untaken s1
  | closed {owed : Slice Owed} {ends : conn.Ends} {reply : arrive.Reply} {s2 : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok owed)
      (room : s1.owed_len ≠ Slice.len owed)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s1 ends reply 0#u8 none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s2) :
      Found s1 network bytes decoded sg ce eff .Closed s2
  | row {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
      (atRow : AtRow mem s2 at_ network bytes decoded sg ce eff r s') :
      Found s1 network bytes decoded sg ce eff r s'
  | gone {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (full : s2.owed_len = Slice.len owed) (noRst : rst = false) :
      Found s1 network bytes decoded sg ce eff .Untaken s2
  | goneClosed {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      {ends : conn.Ends} {reply : arrive.Reply} {s3 : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (room : ¬ (s2.owed_len = Slice.len owed ∧ rst = false))
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s2 ends reply 0#u8 none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s3) :
      Found s1 network bytes decoded sg ce eff .Closed s3
  | moved {at_ at2 : Usize} {s2 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : Tcp.find_for mem s1 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at2))
      (atRow : AtRow mem s2 at2 network bytes decoded sg ce eff r s') :
      Found s1 network bytes decoded sg ce eff r s'

/-- What a run of `take_general` on the host `s` at `now` answered: the host
clock stepped (`step_clock`), then a segment that does not decode is dropped,
a SYN the host ignores is ignored, and any other segment goes to `Found`. -/
inductive Run (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) : Arrived → Tcp M Bf Rn Rw Ow → Prop
  | dropped {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {err : fictionet_proto_tcp.segment.DecodeError}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Err err)) :
      Run s network bytes syns ce now .Dropped s1
  | ignored {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (ignore : syn_ignored sg.flags syns network = ok true) :
      Run s network bytes syns ce now .Ignored s1
  | kept {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (keep : syn_ignored sg.flags syns network = ok false)
      (found : Found mem s1 network bytes decoded sg ce eff r s') :
      Run s network bytes syns ce now r s'

private theorem tuple6 {A B C D E F : Type} {a a' : A} {b b' : B} {c c' : C} {d d' : D} {e e' : E}
    {f f' : F} (h : (ok (a, b, c, d, e, f) : Result _) = ok (a', b', c', d', e', f')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  exact this

private theorem tuple4 {A B C D : Type} {a a' : A} {b b' : B} {c c' : C} {d d' : D}
    (h : (ok (a, b, c, d) : Result _) = ok (a', b', c', d')) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  exact this

private theorem tuple3 {A B C : Type} {a a' : A} {b b' : B} {c c' : C}
    (h : (ok (a, b, c) : Result _) = ok (a', b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  exact this

private theorem pair_ok {α β : Type} {a c : α} {b d : β} (h : (ok (a, b) : Result (α × β)) = ok (c, d)) :
    a = c ∧ b = d := Prod.mk.inj (Result.ok_injective h)

private theorem state_eta (row : conn.Conn Bf Rn) :
    ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
      conn.Conn Bf Rn) = row := rfl

private theorem state_synRecv_eta (row : conn.Conn Bf Rn) (h : row.incarnation.state = .SynReceived)
    (r : conn.ReopenState) :
    ({ row with incarnation := { row.incarnation with state := .SynReceived }, reopen := r } :
      conn.Conn Bf Rn) = { row with reopen := r } :=
  congrArg (fun st => ({ row with incarnation := { row.incarnation with state := st }, reopen := r } :
    conn.Conn Bf Rn)) h.symm

private theorem state_other_eta (row : conn.Conn Bf Rn) (s : conn.State)
    (h : row.incarnation.state = s) :
    ({ row with incarnation := { row.incarnation with state := s } } : conn.Conn Bf Rn) = row :=
  congrArg (fun st => ({ row with incarnation := { row.incarnation with state := st } } :
    conn.Conn Bf Rn)) h.symm

private theorem handoff_step_synRecv (row1 : conn.Conn Bf Rn)
    (h : row1.incarnation.state = .SynReceived) (pm : U64) :
    (do
      let (s1, b5) ← match row1.incarnation.state with
        | .Closed => ok (conn.State.Closed, false)
        | .Listen => ok (conn.State.Listen, false)
        | .SynSent => ok (conn.State.SynSent, false)
        | .SynReceived => ok (conn.State.SynReceived, true)
        | .Established => ok (conn.State.Established, false)
        | .FinWait1 => ok (conn.State.FinWait1, false)
        | .FinWait2 => ok (conn.State.FinWait2, false)
        | .CloseWait => ok (conn.State.CloseWait, false)
        | .Closing => ok (conn.State.Closing, false)
        | .LastAck => ok (conn.State.LastAck, false)
        | .TimeWait => ok (conn.State.TimeWait, false)
      if b5 then
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          ({ row1 with
              incarnation := { row1.incarnation with state := s1 },
              reopen := { from_tw := true, prev_max := pm } } : conn.Conn Bf Rn)
      else ok ({ row1 with incarnation := { row1.incarnation with state := s1 } } : conn.Conn Bf Rn)) =
    conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row1 with reopen := { from_tw := true, prev_max := pm } } := by
  have hr :
      ({ row1 with
          incarnation := { row1.incarnation with state := conn.State.SynReceived },
          reopen := { from_tw := true, prev_max := pm } } : conn.Conn Bf Rn) =
        { row1 with reopen := { from_tw := true, prev_max := pm } } :=
    state_synRecv_eta row1 h _
  rw [h]
  simp only [bind_ok]
  exact congrArg
    (conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) hr

private theorem handoff_step_other (row1 : conn.Conn Bf Rn)
    (h : row1.incarnation.state ≠ .SynReceived) (pm : U64) :
    (do
      let (s1, b5) ← match row1.incarnation.state with
        | .Closed => ok (conn.State.Closed, false)
        | .Listen => ok (conn.State.Listen, false)
        | .SynSent => ok (conn.State.SynSent, false)
        | .SynReceived => ok (conn.State.SynReceived, true)
        | .Established => ok (conn.State.Established, false)
        | .FinWait1 => ok (conn.State.FinWait1, false)
        | .FinWait2 => ok (conn.State.FinWait2, false)
        | .CloseWait => ok (conn.State.CloseWait, false)
        | .Closing => ok (conn.State.Closing, false)
        | .LastAck => ok (conn.State.LastAck, false)
        | .TimeWait => ok (conn.State.TimeWait, false)
      if b5 then
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          ({ row1 with
              incarnation := { row1.incarnation with state := s1 },
              reopen := { from_tw := true, prev_max := pm } } : conn.Conn Bf Rn)
      else ok ({ row1 with incarnation := { row1.incarnation with state := s1 } } : conn.Conn Bf Rn)) =
    ok row1 := by
  cases hs : row1.incarnation.state with
  | SynReceived => exact absurd hs h
  | Closed | Listen | SynSent | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp only [bind_ok]
    exact congrArg ok (state_other_eta row1 _ hs)

private theorem bind_bind_eq_of_ok {α β γ : Type}
    {m : Result α} {f : α → Result β} {g : β → Result γ} {a : α} {res : Result γ}
    (hm : m = ok a) (hf : Std.bind (f a) g = res) :
    Std.bind (Std.bind m f) g = res := by
  rw [hm, bind_ok, hf]

private theorem tcp_reports_owed_eta (h : Tcp M Bf Rn Rw Ow) (r : Rw) :
    ({ h with rows := r, reports_owed := h.reports_owed } : Tcp M Bf Rn Rw Ow) =
      { h with rows := r } := by
  cases h; rfl

set_option hygiene false in
/-- The end of the row arrival: the report flag raised, then the reply owed. -/
local macro "owe_mpr" curRow:ident : tactic => `(tactic| (
    cases pending : (conn.Conn.reports $curRow).pending <;>
      (try simp only [pending, Bool.false_eq_true, ↓reduceIte, bind_ok] at owe ⊢) <;>
      cases owe with
      | none noReply =>
        subst noReply
        try simp only [bind_ok, ↓reduceIte, tcp_reports_owed_eta]
      | reset replied readEnds owe =>
        cases reply with
        | None => exact absurd rfl replied
        | _ =>
          try dsimp only at owe
          try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          rw [readEnds, bind_ok]
          try rw [tcp_reports_owed_eta]
          try simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
          rw [owe, bind_ok]))

set_option hygiene false in
/-- From `Fields` and `Owe`, the row arrival tail answers its host. -/
local macro "arrive_fields_tail" curRow:ident : tactic => `(tactic| (
    cases fields with
    | quiet state =>
      rcases state with state | state <;>
        (try simp only [state, bind_ok, ↓reduceIte, uncurry_apply_pair]) <;>
        owe_mpr $curRow
    | live closed listen readTos readTsVal =>
      cases hst : (conn.Conn.incarnation $curRow).state <;> rw [hst] at closed listen
      all_goals first
        | exact absurd rfl closed
        | exact absurd rfl listen
        | (try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
           rw [readTos, bind_ok, readTsVal, bind_ok]
           try simp only [uncurry_apply_pair, bind_ok]
           owe_mpr $curRow)))

set_option hygiene false in
/-- From an `Arrive`, the translation's row arrival answers its host. -/
local macro "arrive_mpr" : tactic => `(tactic| (
    cases arrive with
    | vacant slot =>
      rw [slot, bind_ok]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | @live row row1 row2 back reply tos hop tsVal owed slot arrived finish fields owe =>
      rw [slot, bind_ok]
      simp only [uncurry_apply_pair]
      rw [arrived, bind_ok]
      simp only [uncurry_apply_pair, bind_ok]
      cases finish with
      | none isNone =>
        cases isNone <;>
          (try simp only [bind_ok]
           arrive_fields_tail row1)
      | other pm isSome notSynRecv =>
        first
          | (have hn : (none : Option U64) = some pm := isSome; cases hn)
          | (rw [Option.some.inj isSome]
             refine bind_bind_eq_of_ok (a := row1) ?_ ?_
             · cases hs1 : row1.incarnation.state with
               | SynReceived => exact absurd hs1 notSynRecv
               | Closed | Listen | SynSent | Established | FinWait1 | FinWait2
               | CloseWait | Closing | LastAck | TimeWait =>
                 simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
                 have h := state_other_eta row1 _ hs1
                 dsimp only at h
                 exact congrArg ok h
             · arrive_fields_tail row1)
      | synRecv pm isSome synRecv refresh =>
        first
          | (have hn : (none : Option U64) = some pm := isSome; cases hn)
          | (rw [Option.some.inj isSome]
             refine bind_bind_eq_of_ok (a := row2) ?_ ?_
             · rw [synRecv]
               simp only [bind_ok]
               try simp only [uncurry_apply_pair]
               try dsimp only
               try simp only [↓reduceIte]
               have h := state_synRecv_eta row1 synRecv { from_tw := true, prev_max := pm }
               dsimp only at h
               rw [h]
               exact refresh
             · arrive_fields_tail row2)))

set_option hygiene false in
/-- From `HandOff`, when `handed = none`. -/
local macro "hand_off_none_mpr" : tactic => `(tactic| (
    cases hand with
    | none _ =>
      simp only [bind_ok, uncurry_apply_pair]
      arrive_mpr
    | vacant handH _ => cases handH
    | live handH _ _ => cases handH))

set_option hygiene false in
/-- From `HandOff`, when `handed = some listener`. -/
local macro "hand_off_some_mpr" : tactic => `(tactic| (
    cases hand with
    | none noHand => cases noHand
    | vacant _ slotH =>
      rw [slotH, bind_ok]
      simp only [uncurry_apply_pair, bind_ok]
      arrive_mpr
    | live _ slotH ended =>
      rw [slotH, bind_ok]
      simp only [uncurry_apply_pair, ended, bind_ok]
      arrive_mpr))

set_option hygiene false in
/-- From an `AtRow`, the translation's hand-off, reset-ring check, and arrival answer. -/
local macro "at_row_mpr" : tactic => `(tactic| (
    cases atRow with
    | noSendRoom handoff => rw [handoff, bind_ok]
    | @refused twOffers handed owed handoff view full wouldReset =>
      rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
      cases handed <;> simp only [handoffSlot, bind_ok] at wouldReset ⊢ <;>
        (rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [wouldReset, bind_ok]; simp only [↓reduceIte])
    | @refusedSyn twOffers handed owed handoff view full noRowReset wouldReset =>
      rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
      cases handed <;> simp only [handoffSlot, bind_ok] at noRowReset wouldReset ⊢ <;>
        (rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]; rw [noRowReset, bind_ok]
         simp only [Bool.false_eq_true, ↓reduceIte]; rw [wouldReset, bind_ok]; simp only [↓reduceIte])
    | @taken twOffers handed owed h1 h' prevMax handoff view room hand arrive =>
      rw [handoff, bind_ok]; simp only [uncurry_apply_pair]
      cases handed <;> simp only [handoffSlot, bind_ok] at room hand arrive ⊢
      · rw [view, bind_ok]
        by_cases full : s2.owed_len = Slice.len owed
        · obtain ⟨noRow, noSyn⟩ := room full
          simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          hand_off_none_mpr
        · simp only [eq_false full, ↓reduceIte]
          hand_off_none_mpr
      · rw [view, bind_ok]
        by_cases full : s2.owed_len = Slice.len owed
        · obtain ⟨noRow, noSyn⟩ := room full
          simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          hand_off_some_mpr
        · simp only [eq_false full, ↓reduceIte]
          hand_off_some_mpr))

set_option hygiene false in
/-- From a `Found`, the translation past the segment's timestamps answers. -/
local macro "found_mpr" : tactic => `(tactic| (
    cases found with
    | untaken find view full =>
      rw [find, bind_ok]; simp only []; rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]
    | closed find view room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [view, bind_ok]
      simp only [eq_false room, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | @row at_ s2 r s' find tick atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      at_row_mpr
    | gone find tick findAgain view readRst full noRst =>
      subst noRst
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [view, bind_ok, readRst, bind_ok]
      simp only [full, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
        not_false_eq_true, decide_not, ↓reduceIte]
    | @goneClosed at_ s2 owed rst ends reply s3 find tick findAgain view readRst room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [view, bind_ok, readRst, bind_ok]
      have refuse : (decide (s2.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
        revert room; cases rst <;> by_cases h : s2.owed_len = Slice.len owed <;> simp [h]
      simp only [refuse, Bool.false_eq_true, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, owe, bind_ok]
    | @moved at_ at2 s2 r s' find tick findAgain atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []
      at_row_mpr))

/-- A `Run` is a run of `take_general`. -/
theorem of_run {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (run : Run mem s network bytes syns ce now r s') :
    Tcp.take_general mem s network bytes syns ce now = ok (r, s') := by
  unfold Tcp.take_general Tcp.take_general_with_mtu
  simp only [↓reduceIte]
  cases run with
  | dropped clock decode => simp only [clock, decode, bind_ok]; rfl
  | ignored clock decode seg ignore => simp only [clock, decode, seg, ignore, bind_ok, ↓reduceIte]; rfl
  | @kept eff s1 decoded sg r s' clock decode seg keep found =>
    simp only [clock, decode, seg, keep, bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
    cases sst with
    | none =>
      simp only [bind_ok, uncurry_apply_pair]
      found_mpr
    | some p =>
      obtain ⟨v, e⟩ := p
      simp only [bind_ok, uncurry_apply_pair]
      found_mpr

set_option hygiene false in
/-- A run's hand-off step read back into `HandOff`. -/
local macro "hand_off_mp" targetSlot:ident : tactic => `(tactic| (
    obtain ⟨⟨t, b4, prevMax⟩, handInner, h⟩ := Library.bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    have handRes : ∃ (h1 : Tcp M Bf Rn Rw Ow),
        t = h1.rows ∧ b4 = h1.reports_owed ∧ h1.key = s2.key ∧ HandOff mem s2 $targetSlot handed h1 prevMax ∧
          (∀ r rep, ({ s2 with rows := r, reports_owed := rep } : Tcp M Bf Rn Rw Ow) =
            { h1 with rows := r, reports_owed := rep }) := by
      cases handed with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := tuple3 handInner
        exact ⟨s2, rfl, rfl, rfl, .none rfl, fun _ _ => rfl⟩
      | some listener =>
        obtain ⟨⟨o3, back0⟩, slotH, handInner⟩ := Library.bind_ok_inv handInner
        try simp only [uncurry_apply_pair] at handInner
        cases o3 with
        | none =>
          obtain ⟨rfl, rfl, rfl⟩ := tuple3 handInner
          exact ⟨{ s2 with rows := back0 none }, rfl, rfl, rfl, .vacant rfl slotH, fun _ _ => rfl⟩
        | some twRow =>
          obtain ⟨twRow1, ended, handInner⟩ := Library.bind_ok_inv handInner
          obtain ⟨rfl, rfl, rfl⟩ := tuple3 handInner
          exact ⟨{ s2 with rows := back0 (some twRow1), reports_owed := true }, rfl, rfl, rfl,
            .live rfl slotH ended, fun _ _ => rfl⟩
    obtain ⟨h1, rfl, rfl, h1_key, handProof, h1_upd⟩ := handRes))

private theorem finish_handoff_of_run {α : Type} (prevMax : Option U64) (row1 : conn.Conn Bf Rn)
    (k : conn.Conn Bf Rn → Result α) (y : α)
    (h : Std.bind (match prevMax with
         | none => ok row1
         | some pm => do
           let (s1, b5) ← match row1.incarnation.state with
             | .Closed => ok (conn.State.Closed, false)
             | .Listen => ok (conn.State.Listen, false)
             | .SynSent => ok (conn.State.SynSent, false)
             | .SynReceived => ok (conn.State.SynReceived, true)
             | .Established => ok (conn.State.Established, false)
             | .FinWait1 => ok (conn.State.FinWait1, false)
             | .FinWait2 => ok (conn.State.FinWait2, false)
             | .CloseWait => ok (conn.State.CloseWait, false)
             | .Closing => ok (conn.State.Closing, false)
             | .LastAck => ok (conn.State.LastAck, false)
             | .TimeWait => ok (conn.State.TimeWait, false)
           if b5 then
             conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
               mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
               mem.coreconvertAsMutSelf_RunsSliceRunInst
               ({ row1 with
                   incarnation := { row1.incarnation with state := s1 },
                   reopen := { from_tw := true, prev_max := pm } } : conn.Conn Bf Rn)
           else ok ({ row1 with incarnation := { row1.incarnation with state := s1 } } : conn.Conn Bf Rn)) k = ok y) :
    ∃ row2, FinishHandoff mem prevMax row1 row2 ∧ k row2 = ok y := by
  cases prevMax with
  | none =>
    dsimp only at h
    rw [bind_ok] at h
    exact ⟨row1, .none rfl, h⟩
  | some pm =>
    dsimp only at h
    by_cases hst1 : row1.incarnation.state = .SynReceived
    · have step := handoff_step_synRecv mem row1 hst1 pm
      simp only [step] at h
      obtain ⟨row2, refresh, rest⟩ := Library.bind_ok_inv h
      exact ⟨row2, .synRecv pm rfl hst1 refresh, rest⟩
    · have step := handoff_step_other mem row1 hst1 pm
      simp only [step, bind_ok] at h
      exact ⟨row1, .other pm rfl hst1, h⟩

set_option hygiene false in
/-- A run's `FinishHandoff` step read back into `FinishHandoff`. -/
local macro "finish_mp" : tactic => `(tactic| (
    obtain ⟨row2, finishProof, inner⟩ := finish_handoff_of_run mem prevMax row1 _ _ inner))

set_option hygiene false in
/-- A run's report flag and reply owed, read back into `Owe`, and the row's `Arrive`. -/
local macro "owe_mp" targetSlot:ident : tactic => `(tactic| (
    have rflAt1 : at1 = handoffSlot handed $targetSlot := hat1_eq
    subst rflAt1
    cases pending : row2.reports.pending <;>
      (try simp only [pending, Bool.false_eq_true, ↓reduceIte, bind_ok, h1_upd, tcp_reports_owed_eta] at h) <;>
      cases r1 with
      | None =>
        try simp only [bind_ok, ↓reduceIte, h1_upd, tcp_reports_owed_eta] at h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .taken handoff view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full)
          handProof (.live slot arrived finishProof fields (by
            simp only [pending, Bool.false_eq_true, ↓reduceIte]
            exact .none rfl))
      | _ =>
        try simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h1_upd, tcp_reports_owed_eta] at h
        obtain ⟨ends, readEnds, h⟩ := Library.bind_ok_inv h
        obtain ⟨owed', oweRun, h⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .taken handoff view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full)
          handProof (.live slot arrived finishProof fields (by
            simp only [pending, Bool.false_eq_true, ↓reduceIte]
            exact .reset (fun e => by cases e) readEnds (by simpa [stampEcr] using oweRun)))))

set_option hygiene false in
/-- A run's row arrival, read back into `Arrive`; closes `AtRow.taken`. -/
local macro "arrive_mp" targetSlot:ident : tactic => `(tactic| (
    hand_off_mp $targetSlot
    obtain ⟨⟨o4, back1⟩, slot, h⟩ := Library.bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨t', reply', reported, tos, hop, tsVal⟩, inner, h⟩ := Library.bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    cases o4 with
    | none =>
      try simp only [] at inner
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple6 inner
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, h1_upd] at h
      obtain ⟨rfl, rfl⟩ := pair_ok h
      have := hat1_eq; subst this
      exact .taken handoff view (by first | exact fun _ => ⟨wouldRun, synRun⟩ | exact fun hf => absurd hf full)
        handProof (.vacant slot)
    | some row =>
      try simp only [] at inner
      obtain ⟨⟨row1, r1⟩, swapped, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨reply, next⟩, arrived, hswap⟩ := Library.bind_ok_inv swapped
      try simp only [uncurry_apply_pair] at hswap
      obtain ⟨sameRow, sameReply⟩ := pair_ok hswap
      subst next
      subst reply
      rw [← h1_key] at arrived
      try simp only [uncurry_apply_pair] at inner
      finish_mp
      obtain ⟨quiet, quietRun, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨t2, tos', hop', tsVal'⟩, marks, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple6 inner
      cases quiet
      · try simp only [Bool.false_eq_true, ↓reduceIte] at marks
        obtain ⟨i2, readTos, marks⟩ := Library.bind_ok_inv marks
        obtain ⟨i3, readTsVal, marks⟩ := Library.bind_ok_inv marks
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 marks
        have fields := ResetFields.live (mem := mem) (row := row2)
          (fun e => by rw [e] at quietRun; simp at quietRun)
          (fun e => by rw [e] at quietRun; simp at quietRun) readTos readTsVal
        owe_mp $targetSlot
      · try simp only [↓reduceIte] at marks
        obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 marks
        have fields := ResetFields.quiet (mem := mem) (row := row2) (by
          cases hs : row2.incarnation.state <;> rw [hs] at quietRun <;> simp at quietRun ⊢)
        owe_mp $targetSlot))

set_option hygiene false in
/-- A run past the row `find_for` named, read back into `AtRow`. -/
local macro "at_row_mp" targetSlot:ident : tactic => `(tactic| (
    obtain ⟨decision, handoff, h⟩ := Library.bind_ok_inv h
    cases decision with
    | Err reason =>
      cases reason
      obtain ⟨rfl, rfl⟩ := pair_ok h
      exact .noSendRoom handoff
    | Ok receipt =>
      obtain ⟨twOffers, handed⟩ := receipt
      try simp only [uncurry_apply_pair] at h
      obtain ⟨at1, hat1, h⟩ := Library.bind_ok_inv h
      have hat1_eq : at1 = handoffSlot handed $targetSlot := by
        cases handed <;> simp only [handoffSlot, Option.some.injEq] at hat1 ⊢ <;> exact (Result.ok_injective hat1).symm
      obtain ⟨owed, view, h⟩ := Library.bind_ok_inv h
      by_cases full : s2.owed_len = Slice.len owed
      · try simp only [eq_true full, ↓reduceIte] at h
        obtain ⟨would, wouldRun, h⟩ := Library.bind_ok_inv h
        cases would with
        | true =>
          try simp only [↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := pair_ok h
          rw [hat1_eq] at wouldRun
          exact .refused handoff view full wouldRun
        | false =>
          try simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨synWould, synRun, h⟩ := Library.bind_ok_inv h
          cases synWould with
          | true =>
            try simp only [↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := pair_ok h
            rw [hat1_eq] at wouldRun synRun
            exact .refusedSyn handoff view full wouldRun synRun
          | false =>
            try simp only [Bool.false_eq_true, ↓reduceIte] at h
            arrive_mp $targetSlot
      · try simp only [eq_false full, ↓reduceIte] at h
        arrive_mp $targetSlot))

set_option hygiene false in
/-- A run past the segment's timestamps, read back into `Found`. -/
local macro "found_mp" : tactic => `(tactic| (
    obtain ⟨o1, find, h⟩ := Library.bind_ok_inv h
    cases o1 with
    | none =>
      try simp only [] at h
      obtain ⟨owed, view, h⟩ := Library.bind_ok_inv h
      by_cases full : s1.owed_len = Slice.len owed
      · try simp only [eq_true full, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .untaken find view full
      · try simp only [eq_false full, ↓reduceIte] at h
        obtain ⟨ends, readEnds, h⟩ := Library.bind_ok_inv h
        obtain ⟨reply, resetFor, h⟩ := Library.bind_ok_inv h
        obtain ⟨s2, oweRun, h⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := pair_ok h
        exact .closed find view full readEnds resetFor (by simpa [stampEcr] using oweRun)
    | some atCur =>
      try simp only [] at h
      obtain ⟨⟨closed, s2⟩, tick, h⟩ := Library.bind_ok_inv h
      try simp only [uncurry_apply_pair] at h
      cases closed with
      | false =>
        try simp only [Bool.false_eq_true, ↓reduceIte] at h
        refine .row find tick ?_
        at_row_mp atCur
      | true =>
        try simp only [↓reduceIte] at h
        obtain ⟨o2, findAgain, h⟩ := Library.bind_ok_inv h
        cases o2 with
        | none =>
          try simp only [] at h
          obtain ⟨owed, view, h⟩ := Library.bind_ok_inv h
          obtain ⟨rst, readRst, h⟩ := Library.bind_ok_inv h
          by_cases refuse : s2.owed_len = Slice.len owed ∧ rst = false
          · obtain ⟨full, noRst⟩ := refuse
            subst noRst
            try simp only [full, decide_true, decide_false, Bool.not_false, Bool.true_and,
              Bool.false_eq_true, not_false_eq_true, decide_not, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := pair_ok h
            exact .gone find tick findAgain view readRst full rfl
          · have flag : (decide (s2.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
              revert refuse; cases rst <;> by_cases e : s2.owed_len = Slice.len owed <;> simp [e]
            try simp only [flag, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨ends, readEnds, h⟩ := Library.bind_ok_inv h
            obtain ⟨reply, resetFor, h⟩ := Library.bind_ok_inv h
            obtain ⟨s3, oweRun, h⟩ := Library.bind_ok_inv h
            obtain ⟨rfl, rfl⟩ := pair_ok h
            exact .goneClosed find tick findAgain view readRst refuse readEnds resetFor
              (by simpa [stampEcr] using oweRun)
        | some at2 =>
          try simp only [] at h
          refine .moved find tick findAgain ?_
          at_row_mp at2))

/-- A run of `take_general` is a `Run`. -/
theorem to_run {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_general mem s network bytes syns ce now = ok (r, s')) :
    Run mem s network bytes syns ce now r s' := by
  unfold Tcp.take_general Tcp.take_general_with_mtu at h
  simp only [↓reduceIte] at h
  obtain ⟨⟨eff, s1⟩, clock, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨dec, decode, h⟩ := Library.bind_ok_inv h
  cases dec with
  | Err err =>
    try simp only [] at h
    obtain ⟨rfl, rfl⟩ := pair_ok h
    exact .dropped clock decode
  | Ok decoded =>
    try simp only [] at h
    obtain ⟨sg, seg, h⟩ := Library.bind_ok_inv h
    obtain ⟨ignored, ignore, h⟩ := Library.bind_ok_inv h
    cases ignored with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := pair_ok h
      exact .ignored clock decode seg ignore
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine .kept clock decode seg ignore ?_
      obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
      cases sst with
      | none =>
        simp only [bind_ok, uncurry_apply_pair] at h
        found_mp
      | some p =>
        obtain ⟨v, e⟩ := p
        simp only [bind_ok, uncurry_apply_pair] at h
        found_mp

/-- `take_general`, stated once: a run answers `(r, s')` exactly when `Run` says so. -/
theorem take_general_effect (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) (r : Arrived) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.take_general mem s network bytes syns ce now = ok (r, s') ↔
      Run mem s network bytes syns ce now r s' :=
  ⟨to_run mem, of_run mem⟩

/-- `take_general` reads `now` only through its first `step_clock`: a call at `now` is the call
at the clock that step answers, on the host that step leaves. -/
theorem take_general_step (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) :
    Tcp.take_general mem s network bytes syns ce now =
      Tcp.take_general mem { s with clock := TcpLayerStepClock.effNow s now } network bytes syns ce (TcpLayerStepClock.effNow s now) := by
  rw [← TcpLayerStepClock.stepped_eq]
  unfold Tcp.take_general Tcp.take_general_with_mtu
  simp only [↓reduceIte]
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.step_clock_stepped_eff]

/-- After the found row's tick closes it and the second lookup finds none, a
take of a segment that is not a RST, or with room in the reset ring, is the
take on the ticked host at the clock the first step answered:
both answer the closed port the same way, failures included. -/
theorem take_general_after_tick_no_match_eq
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (slot : Usize) (owed : Slice Owed) (rst : Bool)
    (clock : Tcp.step_clock mem s now = ok (eff, clocked))
    (clockTicked : Tcp.step_clock mem ticked eff = ok (eff, ticked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (selected : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (true, ticked))
    (noMatch : Tcp.find_for mem ticked net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref ticked.owed = ok owed)
    (readRst : arrive.has seg.flags arrive.RST = ok rst)
    (guard : rst = false ∨ ticked.owed_len ≠ Slice.len owed) :
    Tcp.take_general mem s net bytes syns ce now =
      Tcp.take_general mem ticked net bytes syns ce eff := by
  unfold Tcp.take_general Tcp.take_general_with_mtu
  simp only [↓reduceIte]
  simp only [clock, clockTicked, bind_ok, uncurry_apply_pair, decode, segment, keep,
    Bool.false_eq_true, ↓reduceIte, selected, tick, noMatch, view, readRst]
  rcases guard with hRst | hSpace
  · simp [hRst]
  · simp [hSpace]

/-- The host after the target row's arrival is written back and its report flag raised. -/
def written (s2 : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw) (row' : conn.Conn Bf Rn) :
    Tcp M Bf Rn Rw Ow :=
  if row'.reports.pending then { s2 with rows := back (some row'), reports_owed := true }
  else { s2 with rows := back (some row') }

set_option hygiene false in
/-- The row arrival's tail in `take_general_row_eq`: the report flag, then the reply owed. -/
local macro "row_eq_owe" : tactic => `(tactic| (
    cases pending : row'.reports.pending <;> cases repOwed : s2.reports_owed <;> cases reply <;>
      simp only [written, pending, repOwed, stampEcr, bind_ok, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none, Option.isSome_some] <;>
      rfl))

set_option hygiene false in
/-- The row arrival's tail in `take_general_row_eq`, after the reset-ring check. -/
local macro "row_eq_tail" : tactic => `(tactic| (
    rw [slot, bind_ok]
    try simp only [uncurry_apply_pair, bind_ok]
    conv_lhs => rw [arrived, bind_ok]
    try simp only [uncurry_apply_pair, bind_ok]
    cases fields with
    | quiet state =>
      rcases state with state | state <;>
        simp only [state, bind_ok, ↓reduceIte, uncurry_apply_pair] <;>
        row_eq_owe
    | live closed listen readTos readTsVal =>
      cases hst : row'.incarnation.state <;> rw [hst] at closed listen
      all_goals first
        | exact absurd rfl closed
        | exact absurd rfl listen
        | (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
           rw [readTos, bind_ok, readTsVal, bind_ok]
           simp only [uncurry_apply_pair, bind_ok]
           row_eq_owe)))

/-- A take without TIME-WAIT hand-off whose found row stays after its tick and
takes the segment (no reset refused): the whole result, failures included, is
the row written back, its report flag raised, then its reply owed. -/
theorem take_general_row_eq
    (s s1 s2 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now eff : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (at_ : Usize)
    (twOffers : Bool) (owed : Slice Owed)
    (row row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (reply : arrive.Reply) (tos : U8) (hop : Option U8) (tsVal : U32)
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
    (handoff : Tcp.time_wait_handoff mem s2 at_ network decoded.fields.source_port
      decoded.fields.destination_port sg decoded.options.mss 0#u32 =
        ok (core.result.Result.Ok (twOffers, none)))
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
    (room : s2.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
      Tcp.listen_syn_would_owe_reset mem s2 at_ sg decoded.options.mss = ok false)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
      ok (some row, back))
    (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s2.key decoded sg bytes network
      decoded.fields.source_port decoded.fields.destination_port ce twOffers eff = ok (reply, row'))
    (fields : ResetFields mem row' tos hop tsVal) :
    Tcp.take_general mem s network bytes syns ce now =
      (match reply with
      | .None =>
        ok (.Row at_, written s2 back row')
      | _ => do
        let ends : conn.Ends ← ends_of network decoded.fields.source_port
          decoded.fields.destination_port
        let h5 : Tcp M Bf Rn Rw Ow ← Tcp.owe_with_ts mem (written s2 back row')
          ends reply tos hop sg.stamps.isSome tsVal (stampEcr sg)
        ok (.Row at_, h5)) := by
  unfold Tcp.take_general Tcp.take_general_with_mtu
  simp only [↓reduceIte]
  simp only [clock, decode, seg, keep, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  obtain ⟨sq, sa, sf, sw, su, sat, stx, sst⟩ := sg
  cases sst
  case' some p => obtain ⟨v, e⟩ := p
  all_goals
    simp only [bind_ok, uncurry_apply_pair, find, tick, handoff, view, Bool.false_eq_true, ↓reduceIte]
    by_cases full : s2.owed_len = Slice.len owed
    · obtain ⟨noRow, noSyn⟩ := room full
      simp only [eq_true full, ↓reduceIte]; rw [noRow, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [noSyn, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      row_eq_tail
    · simp only [eq_false full, ↓reduceIte]
      row_eq_tail

end TcpLayerTakeGeneral
