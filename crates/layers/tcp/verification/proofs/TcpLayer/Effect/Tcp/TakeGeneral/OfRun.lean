import Library
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.CeOf
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.SettleTakenSyn
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Cookie.OpenCookieListener

/-! # `takeGeneral`, the one place proofs read it

`takeGeneral` is the general arrival path: it steps the host clock, decodes
the segment, drops a SYN the host ignores, finds the row the segment is for
(ticking that row's timers first, and finding again if the tick closed it).
With no row, a port kept by SYN cookies answers first (`cookie_overflow`: a
cookie SYN,ACK queued, a confirmation held, or the owed ring full); when that
gives no answer the segment is `Untaken` or owed a reset. With a row, a cookie
confirmation for a listening row is seated on it first
(`cookie.Tcp.confirm_cookie`: `open_cookie_listener` when the host has a key and
the segment is an ACK without SYN or RST); then the call
checks for a TIME-WAIT hand-off to a listener (`time_wait_handoff`), refuses
the segment when the reset ring is full and the target row (or listener SYN)
would owe a reset, closes a handing-off TIME-WAIT row (`end_time_wait`), then
runs the target row's arrival (`arrive_row_with_mtu`), seats any inherited
TIME-WAIT hand-off state on `SYN-RECEIVED`, and owes any reply it gives.

`take_general_effect` states what a run of it does as `Run`: one constructor
per outcome, each naming the calls the run made and what they answered. It
is the only proof that unfolds `TcpEffect.takeGeneral`.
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

/-- The arrival gave no reply. -/
def replyNone : arrive.Reply → Bool
  | .None => true
  | _ => false

/-- The row is `CLOSED` or `LISTEN`. -/
def stateQuiet (row : conn.Conn Bf Rn) : Bool :=
  match row.incarnation.state with
  | .Closed | .Listen => true
  | _ => false

/-- The marks of the reset a row owes after an arrival with the traffic class
`traffic` that gave `reply`: the segment's type of service when the arrival gave
no reply or found the row `before` it `CLOSED` or `LISTEN`, else the row's TOS,
hop limit and TSval. -/
inductive ResetFields (before row : conn.Conn Bf Rn) (traffic : U8) (reply : arrive.Reply) :
    U8 → Option U8 → U32 → Prop
  | quiet (state : reply = .None ∨ before.incarnation.state = .Closed ∨
        before.incarnation.state = .Listen) :
      ResetFields before row traffic reply (traffic &&& 252#u8) none 0#u32
  | live {tos : U8} {tsVal : U32} (replied : reply ≠ .None)
      (closed : before.incarnation.state ≠ .Closed) (listen : before.incarnation.state ≠ .Listen)
      (readTos : conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 0#u64 arrive.RST = ok tos)
      (readTsVal : conn.Conn.reset_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok tsVal) :
      ResetFields before row traffic reply tos row.settings.hop_limit tsVal

/-- Whether the reset marks are left out, as the translation reads it. -/
theorem resetFields_quiet_iff (row : conn.Conn Bf Rn) (reply : arrive.Reply) :
    (replyNone reply || stateQuiet row) = true ↔
      (reply = .None ∨ row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) := by
  unfold replyNone stateQuiet
  cases reply <;> cases row.incarnation.state <;> simp

/-- The translation reads these marks, next to the rows it wrote back. -/
theorem resetFields_iff {before row : conn.Conn Bf Rn} {traffic : U8} {reply : arrive.Reply} {tos : U8}
    {hop : Option U8} {tsVal : U32} {rows written : Rw} :
    (if (replyNone reply || stateQuiet before) = true then do
        let tos ← lift (traffic &&& 252#u8)
        ok (rows, tos, none, 0#u32)
      else do
        let tos ← conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 0#u64 arrive.RST
        let tsVal ← conn.Conn.reset_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row
        ok (rows, tos, row.settings.hop_limit, tsVal)) = ok (written, tos, hop, tsVal) ↔
      rows = written ∧ ResetFields mem before row traffic reply tos hop tsVal := by
  have quiet_iff := resetFields_quiet_iff before reply
  constructor
  · intro run
    by_cases quiet : (replyNone reply || stateQuiet before) = true
    · rw [ite_eq_left quiet, lift, bind_ok] at run
      cases Library.ok_inj run
      exact ⟨rfl, .quiet (quiet_iff.mp quiet)⟩
    · rw [ite_eq_right quiet] at run
      obtain ⟨_, readTos, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, readTsVal, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have loud := quiet ∘ quiet_iff.mpr
      exact ⟨rfl, .live (loud ∘ .inl) (loud ∘ .inr ∘ .inl) (loud ∘ .inr ∘ .inr) readTos readTsVal⟩
  · rintro ⟨rfl, fields⟩
    cases fields with
    | quiet state => rw [ite_eq_left (quiet_iff.mpr state), lift, bind_ok]
    | live replied closed listen readTos readTsVal =>
      have loud := fun quiet => (quiet_iff.mp quiet).elim replied (·.elim closed listen)
      rw [ite_eq_right loud, readTos, bind_ok, readTsVal, bind_ok]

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

/-- The target row at `at1` takes the segment: `arrive_row_with_mtu` on it (with
`twOffers`), what a taken SYN leaves to settle (`settle_taken_syn`), the row written
back, its report flag raised, and its reply owed. -/
inductive Arrive (h : Tcp M Bf Rn Rw Ow) (at1 : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (traffic : U8) (eff : U64)
    (mtu : U32) (twOffers : Bool) (prevMax : Option U64) : Tcp M Bf Rn Rw Ow → Prop
  | vacant {back : Option (conn.Conn Bf Rn) → Rw}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at1 = ok (none, back)) :
      Arrive h at1 network bytes decoded sg traffic eff mtu twOffers prevMax { h with rows := back none }
  | live {row row1 row2 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {reply : arrive.Reply} {tos : U8} {hop : Option U8} {tsVal : U32}
      {owed : Tcp M Bf Rn Rw Ow}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows at1 = ok (some row, back))
      (arrived : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row h.key h.micros decoded sg bytes network
        decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic) twOffers eff mtu =
          ok (reply, row1))
      (settle : settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row1 row.incarnation.state prevMax h.key h.micros eff = ok row2)
      (fields : ResetFields mem row row2 traffic reply tos hop tsVal)
      (owe : Owe mem (if row2.reports.pending
          then { h with rows := back (some row2), reports_owed := true }
          else { h with rows := back (some row2) })
        network decoded sg reply tos hop tsVal owed) :
      Arrive h at1 network bytes decoded sg traffic eff mtu twOffers prevMax owed

/-- The segment at the row `at_` the host found for it: checks `time_wait_handoff`,
keeps the old row when the candidate listener has no send room, refuses a
reset when its ring is full, and otherwise takes on the selected row. -/
inductive AtRow (h : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (traffic : U8) (eff : U64)
    (mtu : U32) : Arrived → Tcp M Bf Rn Rw Ow → Prop
  | refused {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu =
          ok (twOffers, handed))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (wouldReset : Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok true) :
      AtRow h at_ network bytes decoded sg traffic eff mtu .Untaken h
  | refusedSyn {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu =
          ok (twOffers, handed))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (full : h.owed_len = Slice.len owed)
      (noRowReset : Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok false)
      (wouldReset : Tcp.syn_would_owe_reset mem h (handoffSlot handed at_) sg
        decoded.options.mss network mtu = ok true) :
      AtRow h at_ network bytes decoded sg traffic eff mtu .Untaken h
  | taken {twOffers : Bool} {handed : Option Usize} {owed : Slice Owed}
      {h1 h' : Tcp M Bf Rn Rw Ow} {prevMax : Option U64}
      (handoff : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu =
          ok (twOffers, handed))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref h.owed = ok owed)
      (room : h.owed_len = Slice.len owed →
        Tcp.row_would_owe_reset mem h (handoffSlot handed at_) sg = ok false ∧
        Tcp.syn_would_owe_reset mem h (handoffSlot handed at_) sg
          decoded.options.mss network mtu = ok false)
      (hand : HandOff mem h at_ handed h1 prevMax)
      (arrive : Arrive mem h1 (handoffSlot handed at_) network bytes decoded sg traffic eff mtu
        twOffers prevMax h') :
      AtRow h at_ network bytes decoded sg traffic eff mtu (.Row (handoffSlot handed at_)) h'

/-- The decoded segment on the host `s1` (clock stepped to `eff`). No row:
what `cookie_overflow` answered (`cookie`), or with no answer from it
`Untaken` or a reset owed. A row `find_for` names, after its tick, or the row
found again when the tick closed it: `open_cookie_listener` first, then
`AtRow` on the host it left. -/
inductive Found (s1 : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (syns : Syns) (traffic : U8) (eff : U64) (mtu : U32) (look : Result (Option Usize)) :
    Arrived → Tcp M Bf Rn Rw Ow → Prop
  | untaken {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed}
      (find : look = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu = ok (none, s2))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (full : s2.owed_len = Slice.len owed) :
      Found s1 network bytes decoded sg syns traffic eff mtu look .Untaken s2
  | closed {s2 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {ends : conn.Ends} {reply : arrive.Reply}
      {s3 : Tcp M Bf Rn Rw Ow}
      (find : look = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu = ok (none, s2))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
      (room : s2.owed_len ≠ Slice.len owed)
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s2 ends reply (traffic &&& 252#u8) none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s3) :
      Found s1 network bytes decoded sg syns traffic eff mtu look .Closed s3
  /-- No row, and the port is kept by SYN cookies: the call answers what
  `cookie_overflow` answered (`Cookie`: a cookie SYN,ACK queued; `Dropped`: a
  confirmation held; `Untaken`: the owed ring full at a cookie). -/
  | cookie {s2 : Tcp M Bf Rn Rw Ow} {answer : Arrived}
      (find : look = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu =
        ok (some answer, s2)) :
      Found s1 network bytes decoded sg syns traffic eff mtu look answer s2
  | row {at_ : Usize} {s2 s3 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : look = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
      (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at_ network decoded sg syns eff mtu = ok s3)
      (atRow : AtRow mem s3 at_ network bytes decoded sg traffic eff mtu r s') :
      Found s1 network bytes decoded sg syns traffic eff mtu look r s'
  | gone {at_ : Usize} {s2 s3 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      (find : look = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s2 network decoded sg eff mtu = ok (none, s3))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (full : s3.owed_len = Slice.len owed) (noRst : rst = false) :
      Found s1 network bytes decoded sg syns traffic eff mtu look .Untaken s3
  | goneClosed {at_ : Usize} {s2 s3 : Tcp M Bf Rn Rw Ow} {owed : Slice Owed} {rst : Bool}
      {ends : conn.Ends} {reply : arrive.Reply} {s4 : Tcp M Bf Rn Rw Ow}
      (find : look = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s2 network decoded sg eff mtu = ok (none, s3))
      (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed = ok owed)
      (readRst : arrive.has sg.flags arrive.RST = ok rst)
      (room : ¬ (s3.owed_len = Slice.len owed ∧ rst = false))
      (readEnds : ends_of network decoded.fields.source_port
        decoded.fields.destination_port = ok ends)
      (resetFor : arrive.reset_for sg = ok reply)
      (owe : Tcp.owe_with_ts mem s3 ends reply (traffic &&& 252#u8) none sg.stamps.isSome 0#u32 (stampEcr sg) =
        ok s4) :
      Found s1 network bytes decoded sg syns traffic eff mtu look .Closed s4
  /-- The tick closed the found row, no row matches after it, and the port is
  kept by SYN cookies: the call answers what `cookie_overflow` answered. -/
  | goneCookie {at_ : Usize} {s2 s3 : Tcp M Bf Rn Rw Ow} {answer : Arrived}
      (find : look = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok none)
      (overflow : cookie.Tcp.cookie_overflow mem s2 network decoded sg eff mtu =
        ok (some answer, s3)) :
      Found s1 network bytes decoded sg syns traffic eff mtu look answer s3
  | moved {at_ at2 : Usize} {s2 s3 : Tcp M Bf Rn Rw Ow} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (find : look = ok (some at_))
      (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, s2))
      (findAgain : Tcp.find_for mem s2 network decoded.fields.source_port
        decoded.fields.destination_port = ok (some at2))
      (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s2 at2 network decoded sg syns eff mtu = ok s3)
      (atRow : AtRow mem s3 at2 network bytes decoded sg traffic eff mtu r s') :
      Found s1 network bytes decoded sg syns traffic eff mtu look r s'

/-- What a run of `takeGeneral` on the host `s` at `now` answered: the host
clock stepped (`step_clock`), then a segment that does not decode is dropped,
a SYN the host ignores is ignored, and any other segment goes to `Found`. -/
inductive Run (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) (mtu : U32) :
    Arrived → Tcp M Bf Rn Rw Ow → Prop
  | dropped {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {err : fictionet_proto_tcp.segment.DecodeError}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Err err)) :
      Run s network bytes syns traffic now mtu .Dropped s1
  | ignored {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (ignore : syn_ignored sg.flags syns network = ok true) :
      Run s network bytes syns traffic now mtu .Ignored s1
  | kept {eff : U64} {s1 : Tcp M Bf Rn Rw Ow} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sg : arrive.Seg} {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
      (clock : Tcp.step_clock mem s now = ok (eff, s1))
      (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
      (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
      (keep : syn_ignored sg.flags syns network = ok false)
      (found : Found mem s1 network bytes decoded sg syns traffic eff mtu
        (Tcp.find_for mem s1 network decoded.fields.source_port decoded.fields.destination_port) r s') :
      Run s network bytes syns traffic now mtu r s'


namespace TakeGeneralInternal

theorem tuple6 {A B C D E F : Type} {a a' : A} {b b' : B} {c c' : C} {d d' : D} {e e' : E}
    {f f' : F} (h : (ok (a, b, c, d, e, f) : Result _) = ok (a', b', c', d', e', f')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  have := Result.ok_injective h
  simp only [Prod.mk.injEq] at this
  exact this

theorem tcp_reports_owed_eta (h : Tcp M Bf Rn Rw Ow) (r : Rw) :
    ({ h with rows := r, reports_owed := h.reports_owed } : Tcp M Bf Rn Rw Ow) =
      { h with rows := r } := by
  cases h; rfl

end TakeGeneralInternal

open TakeGeneralInternal

/-- The row arrival `take_general_looked` makes at the device MTU `mtu`: at 0 it
calls `arrive_row_with`, which is `arrive_row_with_mtu` at 0. -/
theorem arrive_row_pick {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (traffic : U8) (twOffers : Bool) (now : U64) (mtu : U32) :
    (if mtu = 0#u32 then
      (do
        let low ← lift (traffic &&& 3#u8)
        let (r1, row2) ← arrive_row_with i1 i2 i3 i4 row key micros decoded sg bytes network sp dp
          (low = 3#u8) twOffers now
        ok (row2, r1))
    else
      (do
        let low ← lift (traffic &&& 3#u8)
        let (r1, row2) ← arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp
          (low = 3#u8) twOffers now mtu
        ok (row2, r1)) : Result (conn.Conn B E × arrive.Reply)) =
      (do
        let (r1, row2) ← arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp
          (TcpEffect.ceOf traffic) twOffers now mtu
        ok (row2, r1)) := by
  simp only [lift, bind_ok, TcpEffect.traffic_ce]
  split
  · next zero => subst zero; rfl
  · rfl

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
    rw [Std.bind_assoc]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (replyNone reply))).trans ?_
    · cases reply <;> rfl
    rw [bind_ok, Std.bind_assoc]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (stateQuiet row))).trans ?_
    · unfold stateQuiet; cases row.incarnation.state <;> rfl
    rw [bind_ok, (resetFields_iff _).mpr ⟨rfl, fields⟩, bind_ok]
    simp only [uncurry_apply_pair, bind_ok]
    owe_mpr $curRow))

set_option hygiene false in
/-- From an `Arrive`, the translation's row arrival answers its host. -/
local macro "arrive_mpr" : tactic => `(tactic| (
    cases arrive with
    | vacant slot =>
      rw [slot, bind_ok]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | @live row row1 row2 back reply tos hop tsVal owed slot arrived settle fields owe =>
      rw [slot, bind_ok]
      simp only [uncurry_apply_pair]
      rw [arrive_row_pick, arrived, bind_ok]
      simp only [uncurry_apply_pair, bind_ok]
      rw [settle, bind_ok]
      arrive_fields_tail row2))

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
    | untaken find overflow view full =>
      rw [find, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok]; simp only [eq_true full, ↓reduceIte]
    | closed find overflow view room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok]
      simp only [eq_false room, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, lift, bind_ok, owe, bind_ok]
    | cookie find overflow =>
      rw [find, bind_ok]; simp only []; rw [overflow, bind_ok] <;> rfl
    | @row at_ t2 s2 r s' find tick confirm atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [confirm, bind_ok]
      at_row_mpr
    | gone find tick findAgain overflow view readRst full noRst =>
      subst noRst
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok, readRst, bind_ok]
      simp only [full, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
        not_false_eq_true, decide_not, ↓reduceIte]
    | @goneClosed at_ t2 s2 owed rst ends reply s3 find tick findAgain overflow view readRst room readEnds resetFor owe =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok]; simp only [uncurry_apply_pair]
      rw [view, bind_ok, readRst, bind_ok]
      have refuse : (decide (s2.owed_len = Slice.len owed) && decide (¬ rst = true)) = false := by
        revert room; cases rst <;> by_cases h : s2.owed_len = Slice.len owed <;> simp [h]
      simp only [refuse, Bool.false_eq_true, ↓reduceIte]
      simp only [stampEcr, Option.isSome_none, Option.isSome_some] at owe
      rw [readEnds, bind_ok, resetFor, bind_ok, lift, bind_ok, owe, bind_ok]
    | goneCookie find tick findAgain overflow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []; rw [overflow, bind_ok] <;> rfl
    | @moved at_ at2 t2 s2 r s' find tick findAgain confirm atRow =>
      rw [find, bind_ok]; simp only []; rw [tick, bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
      rw [findAgain, bind_ok]; simp only []
      rw [confirm, bind_ok]
      at_row_mpr))

/-- A `Run` at the device MTU `mtu` is a run of `takeGeneral` at `mtu`. -/
theorem of_run {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now : U64} {mtu : U32} {r : Arrived}
    {s' : Tcp M Bf Rn Rw Ow}
    (run : Run mem s network bytes syns traffic now mtu r s') :
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (r, s') := by
  unfold TcpEffect.takeGeneral Tcp.take_general_looked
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


end TcpLayerTakeGeneral
