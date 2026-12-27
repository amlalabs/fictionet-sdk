import FictionetLayerTcp.Groups.Tcp_take_predicted_state_ack
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.AckState

/-! # The runs of `Tcp::take_predicted_state_ack`

`Tcp::take_predicted_state_ack` (crates/layers/tcp/src/lib.rs) takes a pure ACK for a row
outside ESTABLISHED on the header prediction's test. `TakePredictedStateAckRun`
has one constructor per outcome, written from the generated body;
`Tcp.take_predicted_state_ack_effect` (`TakePredictedStateAck.lean`) states that a
run answers exactly what the function answers.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The header words the predicted path reads from a segment of at least 20 octets. -/
structure PredictedHeader (bytes : Slice U8) (seqWire ackWire w3 w4 : U32)
    (dataOffset : Usize) (flags : U8) (window : U16) (headerLen : Usize) : Prop where
  seq_ok : be32 bytes 4#usize = ok seqWire
  ack_ok : be32 bytes 8#usize = ok ackWire
  w3_ok : be32 bytes 12#usize = ok w3
  offset_ok : ∃ i1, w3 >>> 28#i32 = ok i1 ∧ dataOffset = UScalar.cast .Usize i1
  flags_ok : ∃ i2, w3 >>> 16#i32 = ok i2 ∧ flags = UScalar.cast .U8 (i2 &&& 255#u32)
  window_eq : window = UScalar.cast .U16 (w3 &&& 65535#u32)
  w4_ok : be32 bytes 16#usize = ok w4
  len_ok : dataOffset * 4#usize = ok headerLen

/-- The states the predicted pure-ACK path takes. -/
def PredictedAckState (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .FinWait1 ∨ st = .CloseWait ∨ st = .Closing ∨ st = .LastAck

/-- The header prediction's test, with `rx` the wire RCV.NXT (`seq.wire`) and `wakeDue`
the row's wake timer reached at `now` (`seq.reached`). -/
def PredictedTests (row : conn.Conn Bf Rn) (bytes : Slice U8) (seqWire : U32)
    (dataOffset : Usize) (flags : U8) (window : U16) (headerLen : Usize)
    (rx : U32) (wakeDue : Bool) : Prop :=
  PredictedAckState row.incarnation.state ∧ (dataOffset = 5#usize ∨ dataOffset = 8#usize) ∧
    Slice.len bytes = headerLen ∧
    flags &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK) = arrive.ACK ∧
    seqWire = rx ∧ row.early.len = 0#usize ∧ row.incarnation.idle = .Off ∧
    row.incarnation.last_keep_alive = seq.FAR ∧ row.incarnation.send.window > 0#u64 ∧
    window > 0#u16 ∧ wakeDue = false ∧ row.incarnation.tw_at_far = false

/-- The options of a predicted segment: the agreement it leaves, whether they pass, their
sum for the checksum, and the timestamps. -/
inductive PredictedOptions (row : conn.Conn Bf Rn) (bytes : Slice U8) (dataOffset : Usize)
    (flags : U8) : conn.Agreed → Bool → U64 → Option (U32 × U32) → Prop
  /-- No options: they pass when Timestamps are off. -/
  | bare (five : dataOffset ≠ 8#usize) :
      PredictedOptions row bytes dataOffset flags row.incarnation.agreed
        (!TcpLayerTopDataGeneralPredictedSpec.stampsOn row.incarnation.agreed.stamps) 0#u64 none
  /-- Twelve octets of options read as timestamps (aligned or shifted by two NOPs' worth),
  passing when PAWS keeps them. -/
  | stamped {o0 o1 o2 : U32} {sum : U64} {ts : U32 × U32} {rejects : Bool}
      (eight : dataOffset = 8#usize)
      (o0_ok : be32 bytes 20#usize = ok o0) (o1_ok : be32 bytes 24#usize = ok o1)
      (o2_ok : be32 bytes 28#usize = ok o2)
      (sum_eq : sum.val = o0.val + o1.val + o2.val)
      (ts_ok : o0 = 16844810#u32 ∧ ts = (o1, o2) ∨
        o0 ≠ 16844810#u32 ∧ o0 >>> 16#i32 = ok 2058#u32 ∧ UScalar.cast .U16 o2 = 0#u16 ∧
          ∃ a b c d, o0 <<< 16#i32 = ok a ∧ o1 >>> 16#i32 = ok b ∧ o1 <<< 16#i32 = ok c ∧
            o2 >>> 16#i32 = ok d ∧ ts = (a ||| b, c ||| d))
      (paws_ok : arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row flags (some ts) = ok rejects) :
      PredictedOptions row bytes dataOffset flags row.incarnation.agreed (!rejects) sum (some ts)
  /-- Twelve octets that are not timestamps: they do not pass. -/
  | other {o0 o1 o2 : U32} {sum : U64} {rejects : Bool}
      (eight : dataOffset = 8#usize)
      (o0_ok : be32 bytes 20#usize = ok o0) (o1_ok : be32 bytes 24#usize = ok o1)
      (o2_ok : be32 bytes 28#usize = ok o2)
      (sum_eq : sum.val = o0.val + o1.val + o2.val)
      (not_ts : o0 ≠ 16844810#u32 ∧ ¬ (o0 >>> 16#i32 = ok 2058#u32 ∧ UScalar.cast .U16 o2 = 0#u16))
      (paws_ok : arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row flags none = ok rejects) :
      PredictedOptions row bytes dataOffset flags row.incarnation.agreed false sum none

/-- The row `ack_of_syn` opens when it is due (SYN-RECEIVED, or our SYN unacknowledged). The
prediction admits no SYN, so the window is scaled. -/
inductive PredictedOpened (rowNow : conn.Conn Bf Rn) (seqWire : U32) (window : U16) (ack : U64) :
    conn.Conn Bf Rn → Prop
  | ackOfSyn {offered : U64} {row1 : conn.Conn Bf Rn}
      (due : rowNow.incarnation.state = .SynReceived ∨
        rowNow.incarnation.send.una = rowNow.incarnation.send.iss)
      (offered_ok : core.convert.num.FromU64U16.from window <<<
        rowNow.incarnation.agreed.send_shift = ok offered)
      (run : arrive.Conn.ack_of_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst rowNow seqWire offered ack = ok row1) :
      PredictedOpened rowNow seqWire window ack row1
  | kept (notDue : ¬ (rowNow.incarnation.state = .SynReceived ∨
        rowNow.incarnation.send.una = rowNow.incarnation.send.iss)) :
      PredictedOpened rowNow seqWire window ack rowNow

/-- The host with the row `X` written back at the slot `back` names; reports owed when
`X` holds one. -/
abbrev predictedHost (self : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw)
    (X : conn.Conn Bf Rn) : Tcp M Bf Rn Rw Ow :=
  if X.reports.pending then { self with rows := back (some X), reports_owed := true }
  else { self with rows := back (some X) }

/-- What a run of `Tcp::take_predicted_state_ack` on the row at `at_` answers. -/
inductive TakePredictedStateAckRun (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8)
    (now : U64) : Option Arrived × Tcp M Bf Rn Rw Ow → Prop
  /-- Shorter than a TCP header: declined, the host as it was. -/
  | short (short : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) :
      TakePredictedStateAckRun self at_ bytes now (none, self)
  /-- No row at `at_`. -/
  | no_row {seqWire ackWire w3 w4 : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {back : Option (conn.Conn Bf Rn) → Rw}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_none : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (none, back)) :
      TakePredictedStateAckRun self at_ bytes now (none, { self with rows := back none })
  /-- The prediction's test fails: the row goes back as it was. -/
  | declined {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {wakeDue : Bool} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok wakeDue)
      (fails : ¬ PredictedTests row bytes seqWire dataOffset flags window headerLen rx wakeDue) :
      TakePredictedStateAckRun self at_ bytes now (none, { self with rows := back (some row) })
  /-- The options do not pass. -/
  | options_bad {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {a : conn.Agreed} {optSum : U64} {stamps : Option (U32 × U32)}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
      (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
      (options : PredictedOptions mem row bytes dataOffset flags a false optSum stamps) :
      TakePredictedStateAckRun self at_ bytes now
        (none, { self with rows := back (some { row with incarnation.agreed := a }) })
  /-- SEG.ACK not in (SND.UNA, SND.MAX]. -/
  | ack_outside {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {a : conn.Agreed} {optSum ack : U64} {stamps : Option (U32 × U32)}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
      (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
      (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
      (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
      (outside : ¬ (row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)) :
      TakePredictedStateAckRun self at_ bytes now
        (none, { self with rows := back (some { row with incarnation.agreed := a }) })
  /-- The checksum fails: dropped. -/
  | bad_sum {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      {a : conn.Agreed} {optSum ack pc total : U64} {stamps : Option (U32 × U32)}
      {sum : fictionet_codec.checksum.Internet} {v : U16}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
      (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
      (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
      (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
      (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
      (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
      (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
        w3.val + w4.val + optSum.val)
      (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
      (value_ok : fictionet_codec.checksum.Internet.value sum = ok v) (bad : v ≠ 0#u16) :
      TakePredictedStateAckRun self at_ bytes now
        (some .Dropped, { self with rows := back (some { row with incarnation.agreed := a }) })
  /-- Taken, `after_ack` answered `Go`: the TS.Recent update, then `owes` when the row owes
  a segment. -/
  | taken_go {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row row1 row2 row3 row4 : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw}
      {a : conn.Agreed} {optSum ack pc total offered u : U64} {stamps : Option (U32 × U32)}
      {sum : fictionet_codec.checksum.Internet}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
      (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
      (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
      (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
      (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
      (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
      (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
        w3.val + w4.val + optSum.val)
      (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
      (value_ok : fictionet_codec.checksum.Internet.value sum = ok 0#u16)
      (opened : PredictedOpened mem
        { row with incarnation.agreed := a, now := if now > row.now then now else row.now }
        seqWire window ack row1)
      (offered_ok : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift =
        ok offered)
      (advance_ok : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row1 with
            incarnation.has_rx_ack_window := true,
            incarnation.last_rx_ack_window := window,
            incarnation.send.max_window := (if offered > row1.incarnation.send.max_window then offered
              else row1.incarnation.send.max_window) } ack stamps = ok row2)
      (window_ok : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack offered = ok row3)
      (after_ok : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row3 = ok (.Go, row4))
      (unsent_ok : conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopDataGeneralPredictedSpec.tsAfter row4 stamps) = ok u) :
      TakePredictedStateAckRun self at_ bytes now
        (some (.Row at_), predictedHost self back
          (TcpLayerTopDataGeneralPredictedAckState.owedAfter
            (TcpLayerTopDataGeneralPredictedSpec.tsAfter row4 stamps) u))
  /-- Taken, `after_ack` answered `Drop` or `Reset`: `owes` when an ACK is owed. -/
  | taken_other {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row row1 row2 row3 row4 : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw} {st : arrive.Step}
      {a : conn.Agreed} {optSum ack pc total offered : U64} {stamps : Option (U32 × U32)}
      {sum : fictionet_codec.checksum.Internet}
      (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
      (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
      (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
        ok (some row, back))
      (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
      (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
      (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
      (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
      (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
      (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
      (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
      (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
        w3.val + w4.val + optSum.val)
      (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
      (value_ok : fictionet_codec.checksum.Internet.value sum = ok 0#u16)
      (opened : PredictedOpened mem
        { row with incarnation.agreed := a, now := if now > row.now then now else row.now }
        seqWire window ack row1)
      (offered_ok : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift =
        ok offered)
      (advance_ok : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row1 with
            incarnation.has_rx_ack_window := true,
            incarnation.last_rx_ack_window := window,
            incarnation.send.max_window := (if offered > row1.incarnation.send.max_window then offered
              else row1.incarnation.send.max_window) } ack stamps = ok row2)
      (window_ok : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack offered = ok row3)
      (after_ok : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row3 = ok (st, row4))
      (not_go : st ≠ .Go) :
      TakePredictedStateAckRun self at_ bytes now
        (some (.Row at_), predictedHost self back
          { row4 with owes := row4.incarnation.ack_owed || row4.owes })

end TcpEffect
