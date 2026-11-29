import TcpLayerTopCloseArriveFinStep
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopDataGeneralPredictedFall
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralGoTextOpen

/-! # Phase 3 (close): the take path of a FIN segment to `arrive_fin`

How a segment with <FIN> that `find_for` sends to an ESTABLISHED, FIN-WAIT-1
or FIN-WAIT-2 row reaches `Conn::arrive_fin`, read from the translated code:

* `take_general_established_spec`, `take_general_finWait1_spec`,
  `take_general_finWait2_spec`: `Tcp.take_general` past the decode
  (`segment.decode_received`), `seg_of`, `find_for` and the row's quiet tick
  writes back the row `arrive_row_with` leaves (`TakeOut`, as for the
  LAST-ACK row in `TcpLayerTopHandshakeTakeRow`).
* `arrive_row_with_fin_spec`: `arrive_row_with` on such a row runs
  `arrive_open_with` (`TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec`).
* `fin_not_predicted`, `arrive_open_fin`: a segment with <FIN> is never
  header-predicted, so `arrive_open` is `arrive_open_general_with` with no
  SACK blocks and no CE mark; `arrive_open_with` runs `arrive_open_general_with`
  either way (`arrive_open_with_fin`).
* `TcpLayerTopDataGeneralGo.aogw_go_tail` (existing) reads
  `arrive_open_general_with` after the ACK check answered `Go` down to
  `arrive_text`.
* `arrive_text_stages`: `arrive_text` on such a row, for a segment without
  SYN, is the URG step (`urgStep`), the text step (`textStage`), the FIN step
  (`finStep`) and the RCV.NXT limit check (`limitStep`).
* `arrive_text_bare_fin`: `arrive_text` on a FIN with no text and no SYN at
  RCV.NXT (any URG) runs `arrive_fin` on the row the URG step leaves when
  RCV.NXT is below the window's edge (else it only owes the ACK), then the
  RCV.NXT limit check.
* `arrive_text_fin_after_text`: with text, once `take_text` reports all of
  it taken (`whole`), `arrive_text` runs `arrive_fin` on the row `take_text`
  left, under the same room test.
* `finTail_fin`: with room and RCV.NXT plus one below the limit, that FIN
  tail is exactly `arrive_fin`'s row, which `TcpLayerTopCloseArriveFinStep`
  reads per state.
* `arrive_text_fin_board` (N1): for a FIN segment (any URG, no SYN) on a row
  that has not taken the peer's FIN and keeps none, what `arrive_text` leaves
  against the row the same segment without its FIN (`finFree`) leaves: the
  FIN taken in order (held runs cleared), whole at the receive edge (an ACK
  owed), or not in order (`fin_tail_cases`, `FinHeldBoard`: the FIN-free row;
  the FIN kept with the first held run reaching it cut at it and the later
  runs dropped; or, when that run starts at or past the FIN, it and the
  later runs dropped and no FIN kept, `TcpLayerTier1.hold_fin_exact`). The text
  step reads the FIN only for `fin_here`
  (`TcpLayerTopCloseArriveTextSpec.take_text_fin_split`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinTake

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)

/-- The FIN bit read the way `arrive.has` reads it. -/
theorem fin_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).fin = f.val.testBit 0 := by
  have h1 := TcpLayerArrive.has_fin f
  have h2 := TcpLayerArrive.has_bit f arrive.FIN 0 (by simp [arrive.FIN])
  rw [h1] at h2
  exact ok_inj h2

/-! ## `Tcp.take_general` for a segment selecting an open row -/

-- The names `take_row_proof` (TcpLayerTopHandshakeTakeRow) uses.
theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r := by
  subst h; rfl

/-- `Tcp.take_general` for a segment selecting a Established row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_established_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hst2 : row2.state = .Established)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

open TcpProtoSpec TcpLayerTopDataRing TcpLayerSackInv in
/-- When the selected advancing ACK reaches a backed-FIN receive, the
native host writes back the exact row selected by the capped text. -/
theorem take_general_advancing_ack_backed_fin {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s2 : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {now now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {original c final : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {ends : conn.Ends} {wr present : Bool} {ecr : U32} {reply : arrive.Reply}
    {ack position textPosition : U64} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (take : TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 original back ends wr present ecr)
    (write : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some original, back))
    (space : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst original now1 = ok c)
    (endpoints : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (arrival : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst original s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf (bufLaw laws) c.recv_buffer)
    (runs : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf ((runsLaw laws).view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length) :
    let after : Tcp M Bf Rn Rw Ow := { s2 with
      rows := back (some final)
      reports_owed := final.reports.pending || s2.reports_owed }
    Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, after) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows at_ = ok (some final) ∧
      ((final.state = .Established ∧ final.recv.fin = false ∧
          final.recv_cold.early_fin = c.recv_cold.early_fin ∧
          final.recv.next.val < c.recv_cold.early_fin.val ∧
          (∃ held ∈ boardOf ((runsLaw laws).view final.early.rows) final.early.len,
            held.2 = c.recv_cold.early_fin.val) ∧
          TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) (runsLaw laws) c final sg bytes textPosition ∧
          TcpLayerTopDataGeneralOpenBranch.recvColdText final.recv_cold =
            TcpLayerTopDataGeneralOpenBranch.recvColdText c.recv_cold ∧
          final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧
          TcpLayerTopCloseArriveTextSpec.TextHostFrame c final) ∨
        (final.state = .CloseWait ∧ final.recv.fin = true ∧
          final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ final.early.len = 0#usize ∧
          final.ack_owed = true ∧ final.owes = true ∧
          ∃ beforeFin,
            TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes
              (bufLaw laws) (runsLaw laws) c beforeFin sg bytes textPosition ∧
            final.recv_buffer = beforeFin.recv_buffer)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, quiet, outcome⟩ :=
    TcpLayerTopDataGeneralGoTextOpen.arrive_row_advancing_ack_backed_fin_cases
      (bufLaw laws) (runsLaw laws) s2.key env established ready endpoints arrival noRst stamp checks
      noSyn hasAck liftAck advancing sent ring runs kept edge backed fresh lifted textLifted
      inOrder newText noFin noUrg fit
  have live : final.state = .Established ∨ final.state = .CloseWait :=
    outcome.imp And.left And.left
  obtain ⟨tos, readTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    final 0#u64 0#u64 arrive.RST
  have marks : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final tos final.hop_limit := by
    refine ⟨?_, fun _ => ⟨readTos, rfl⟩⟩
    intro slot
    change final.state = .Closed ∨ final.state = .Listen at slot
    rcases live with h | h <;> simp [h] at slot
  obtain ⟨_, read⟩ := laws.rows.2.1 s2.rows at_ original back write final
  refine ⟨(take.2 space reply final tos final.hop_limit arrival marks).1 quiet, ?_, ?_⟩
  · dsimp only
    rw [read]
    simp
  · refine outcome.imp id ?_
    rintro ⟨closed, done, next, cleared, owed, owes, _, _, _, beforeFin, octets, ringFrame⟩
    exact ⟨closed, done, next, cleared, owed, owes, beforeFin, octets, ringFrame⟩

#print axioms take_general_advancing_ack_backed_fin

/-- `Tcp.take_general` for a segment selecting a FinWait1 row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_finWait1_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hst2 : row2.state = .FinWait1)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

/-- `Tcp.take_general` for a segment selecting a FinWait2 row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_finWait2_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hst2 : row2.state = .FinWait2)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

/-! ## `arrive_row_with` and `arrive_open_with` on a FIN segment -/

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arrive_row_with` on a row the tick leaves ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 runs `arrive_open_with` on it. -/
theorem arrive_row_with_fin_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (ends : conn.Ends)
    (htick : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM row now = ok row1)
    (hst : row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2)
    (hends : ends_of net sp dp = ok ends) :
    arrive_row_with iR iM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_open_with iR iM eR eM row1 decoded seg bytes ends ce now :=
  TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM row row1 key decoded seg
    bytes net sp dp ce now ends htick
    (by rcases hst with h | h | h <;> simp [TcpLayerTopDataGeneralRowWith.OpenWithState, h]) hends

/-- A segment with <FIN> fails the header prediction: its control bits among
SYN, RST, FIN, URG, ECE, CWR and ACK are not exactly ACK. -/
theorem fin_not_head (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    ¬ TcpLayerTopDataGeneralPredictedFall.PredHead iR iM eR eM c seg := by
  intro hh
  have hv := congrArg UScalar.val hh.flags
  rw [UScalar.val_and] at hv
  have hm : (((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) : U8).val = 255 - 8 := by
    simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK]
  have ha : (arrive.ACK : U8).val = 16 := by simp [arrive.ACK]
  rw [hm, ha] at hv
  have hb := congrArg (fun n => Nat.testBit n 0) hv
  simp only [Nat.testBit_and] at hb
  rw [fin_testBit] at hfin
  rw [hfin] at hb
  revert hb
  decide

/-- With <FIN>, neither header-predicted branch of `arrive_open` is taken. -/
theorem fin_not_predicted (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    (∀ w rm, ¬ TcpLayerTopDataGeneralPredictedFall.PredData iR iM eR eM c seg w rm) ∧
    (∀ ack, ¬ TcpLayerTopDataGeneralPredictedFall.PredAck iR iM eR eM c seg ack) :=
  ⟨fun _ _ h => fin_not_head iR iM eR eM c seg hfin h.head,
   fun _ h => fin_not_head iR iM eR eM c seg hfin h.head⟩

/-- `arrive_open` on a segment with <FIN> answers what
`arrive_open_general_with` answers with no SACK blocks and no CE mark. -/
theorem arrive_open_fin (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg)
    (bytes : Slice U8) (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  obtain ⟨hd, ha⟩ := fin_not_predicted iR iM eR eM c seg hfin
  have hg := TcpLayerTopDataGeneralPredictedFall.arrive_open_fall iR iM eR eM c x r seg bytes hd ha h
  unfold arrive.Conn.arrive_open_general at hg
  exact hg

/-- `arrive_open_with` on a segment with <FIN>, on a row not in TIME-WAIT,
answers what `arrive_open_general_with` answers: with the decoded SACK blocks
and the CE mark when SACK blocks with <ACK> or a CE mark under ECN select it,
else with none. -/
theorem arrive_open_with_fin (c x : conn.Conn B E) (r : arrive.Reply)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) (hne : c.state ≠ .TimeWait)
    (inactive : c.state ≠ .SynReceived ∨ c.incarnation.send_cold.crossing ≠ .Awaited)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        decoded.options.sack decoded.options.sack_len ce = ok (r, x) ∨
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec iR iM eR eM c decoded seg bytes
    ends ce now hne inactive] at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (arrive_open_fin iR iM eR eM c x r seg bytes hfin h)

/-! ## `arrive_text` reaching `arrive_fin` -/

private theorem state_read (c : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) :
    (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false) : Result (conn.State × Bool)) =
      ok (c.state, true) := by
  rcases hstate with h | h | h <;> rw [h]

/-- The FIN step and the RCV.NXT limit check after the text, as `arrive_text`
runs them on the row `c2` the text left. -/
def finTail (c2 : conn.Conn B E) : Result (conn.Conn B E) := do
  let c3 ← if c2.recv.fin || (c2.recv.next < c2.recv.edge)
    then arrive.Conn.arrive_fin iR iM eR eM c2 else ok { c2 with incarnation.ack_owed := true }
  if c3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c3 else ok c3

/-! ## `arrive_text` in stages -/

/-- The URG step of `arrive_text` on a row that takes text (arrive.rs:
`if has(seg.flags, URG) & takes_text & !recv.fin { note_urgent }`). -/
def urgStep (c : conn.Conn B E) (seg : arrive.Seg) : Result (conn.Conn B E) := do
  let b1 ← arrive.has seg.flags arrive.URG
  if (b1 && true) && (¬ c.incarnation.recv.fin) then
    arrive.Conn.note_urgent iR iM eR eM
      { c with incarnation := { c.incarnation with state := c.state } } seg c.incarnation.recv.next
  else ok { c with incarnation := { c.incarnation with state := c.state } }

/-- The text step of `arrive_text` on a row that takes text: the text taken
(`take_text`, when the window is open) and `whole`, or, with no text,
whether the segment sits at RCV.NXT (a FIN beyond it owes an ACK). -/
def textStage (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (text_pos : U64) :
    Result (conn.Conn B E × Bool) :=
  if true && (seg.text > 0#usize) then do
    let i1 ← conn.Conn.receive_window iR iM eR eM c1
    if i1 > 0#u64 then do
      let (whole1, self3) ← arrive.Conn.take_text iR iM eR eM c1 seg bytes text_pos
      ok (self3, whole1)
    else ok (c1, false)
  else if true then do
    let (b2, b3) ←
      if text_pos = c1.incarnation.recv.next then ok (c1.incarnation.ack_owed, true)
      else do
        let b4 ← arrive.has seg.flags arrive.FIN
        let b5 ← if b4 && (text_pos > c1.incarnation.recv.next) then ok true
          else ok c1.incarnation.ack_owed
        ok (b5, false)
    ok ({ c1 with incarnation := { c1.incarnation with ack_owed := b2 } }, b3)
  else ok (c1, true)

/-- The FIN step of `arrive_text` on a row that takes text: a FIN after
whole text is taken (`arrive_fin`) when RCV.NXT is below the edge, else owes
an ACK; a FIN after text not taken whole is offered to `hold_fin`. -/
def finStep (c2 : conn.Conn B E) (whole : Bool) (seg : arrive.Seg) (text_pos : U64) :
    Result (conn.Conn B E) := do
  let b2 ← arrive.has seg.flags arrive.FIN
  if b2 && whole then
    if c2.incarnation.recv.fin || (c2.incarnation.recv.next < c2.incarnation.recv.edge) then
      arrive.Conn.arrive_fin iR iM eR eM c2
    else ok { c2 with incarnation := { c2.incarnation with ack_owed := true } }
  else if b2 && true then do
    let i1 ← lift (UScalar.cast .U64 seg.text)
    let i2 ← text_pos + i1
    arrive.Conn.hold_fin iR iM eR eM c2 i2
  else ok c2

/-- The RCV.NXT limit check that ends `arrive_text`. -/
def limitStep (c3 : conn.Conn B E) : Result (conn.Conn B E) :=
  if c3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c3 else ok c3

/-- **`arrive_text` in stages** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row, for a segment without SYN at `pos` (any FIN, URG and text): the URG
step, the text step, the FIN step and the limit check. -/
theorem arrive_text_stages (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = (do
      let c1 ← urgStep iR iM eR eM c seg
      let (c2, whole) ← textStage iR iM eR eM c1 seg bytes pos
      let c3 ← finStep iR iM eR eM c2 whole seg pos
      limitStep iR iM eR eM c3) := by
  unfold arrive.Conn.arrive_text urgStep textStage finStep limitStep
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, hsyn, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : pos.val + 0 ≤ UScalar.max UScalarTy.U64 := by have := pos.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := pos)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; exact hpb))
  have htpe : tp = pos := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  simp only [TcpLayerArrive.has_urg, TcpLayerArrive.has_fin, bind_ok]

/-- With no URG, the URG step leaves the row as it was. -/
theorem urgStep_no_urg (c : conn.Conn B E) (seg : arrive.Seg)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false) :
    urgStep iR iM eR eM c seg = ok c := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, hurg, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The URG step changes only the urgent fields: RCV.NXT, the window's edge,
the receive ring, the held runs, the FIN taken, the state and the kept FIN
stay, the cold mask stays sound, and the close report stays
(`TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec`). -/
theorem urgStep_frame (c : conn.Conn B E) (seg : arrive.Seg) (hcms : ColdMaskSound c)
    (hlim : c.recv.next.val < seq.LIMIT.val) (hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1) :
    ∃ c1, urgStep iR iM eR eM c seg = ok c1 ∧
      c1.recv.next = c.recv.next ∧ c1.recv.edge = c.recv.edge ∧ c1.recv_buffer = c.recv_buffer ∧
      c1.early = c.early ∧ c1.recv.fin = c.recv.fin ∧ c1.state = c.state ∧
      c1.recv_cold.early_fin = c.recv_cold.early_fin ∧ ColdMaskSound c1 ∧
      ∃ (cm : U8) (up : U64) (reps : conn.Reports) (rcold : conn.RecvCold),
        c1 = { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
          reports := reps, incarnation.recv_cold := rcold } ∧
        reps.close = c.reports.close := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, bind_ok]
  by_cases hu : (((TcpProtoSpec.Flags.ofNat seg.flags.val).urg && true) &&
      decide (¬ c.incarnation.recv.fin = true)) = true
  · simp only [hu, ↓reduceIte]
    obtain ⟨cm, up, reps, rcold, run, _, sound, hclose, -⟩ := TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec
      iR iM eR eM { c with incarnation := { c.incarnation with state := c.state } } seg
      c.incarnation.recv.next hlim hbuf hcms
    rw [run]
    refine ⟨_, rfl, ?_⟩
    have frame := TcpLayerArrive.note_urgent_frame iR iM eR eM _ _ seg _ run
    have kept := TcpLayerArrive.note_urgent_early_fin iR iM eR eM _ _ seg _ run
    exact ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.1, frame.2.2.2.2.2,
      kept, sound, cm, up, reps, rcold, rfl, hclose⟩
  · simp only [hu, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, c.cold_mask, c.recv.urgent, c.reports,
      c.recv_cold, rfl, rfl⟩

/-- `note_urgent` reads no flag of the segment. -/
theorem note_urgent_flags (c : conn.Conn B E) (seg : arrive.Seg) (f : U8) (base : U64) :
    arrive.Conn.note_urgent iR iM eR eM c { seg with flags := f } base =
      arrive.Conn.note_urgent iR iM eR eM c seg base := by
  unfold arrive.Conn.note_urgent
  rfl

/-- The limit check passes a row with RCV.NXT below the limit. -/
theorem limitStep_ok (c3 : conn.Conn B E) (h : c3.recv.next.val < seq.LIMIT.val) :
    limitStep iR iM eR eM c3 = ok c3 := by
  unfold limitStep
  have hn : ¬ (c3.incarnation.recv.next >= seq.LIMIT) := by
    intro hge
    have : seq.LIMIT.val ≤ c3.incarnation.recv.next.val := hge
    change c3.incarnation.recv.next.val < seq.LIMIT.val at h
    omega
  simp only [hn, ↓reduceIte]

/-- The FIN step of a segment without FIN passes the row on. -/
theorem finStep_nofin (c2 : conn.Conn B E) (whole : Bool) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false) :
    finStep iR iM eR eM c2 whole seg pos = ok c2 := by
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The FIN step and limit check after whole text are `finTail`. -/
theorem finStep_whole (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    (do let c3 ← finStep iR iM eR eM c2 true seg pos; limitStep iR iM eR eM c3) =
      finTail iR iM eR eM c2 := by
  unfold finStep limitStep finTail
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_self, ↓reduceIte]

/-- The FIN step after text not taken whole offers the FIN at the end of the
segment to `hold_fin`. -/
theorem finStep_held (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hfit : pos.val + seg.text.val < 2 ^ 64) :
    ∃ fin : U64, fin.val = pos.val + seg.text.val ∧
      finStep iR iM eR eM c2 false seg pos = arrive.Conn.hold_fin iR iM eR eM c2 fin := by
  have hcast : (UScalar.cast .U64 seg.text).val = seg.text.val := TcpLayerArrive.cast_usize_u64 seg.text
  obtain ⟨fin, hadd, hval⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := UScalar.cast .U64 seg.text)
    (by rw [hcast]; rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega))
  refine ⟨fin, by rw [hval, hcast], ?_⟩
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_self, lift, hadd]

/-! ## The same segment without its FIN -/

/-- A segment with its FIN bit cleared (`flags & !FIN`). -/
def finFree (sg : arrive.Seg) : arrive.Seg := { sg with flags := sg.flags &&& 254#u8 }

/-- The SYN bit read the way `arrive.has` reads it. -/
theorem syn_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).syn = f.val.testBit 1 := by
  have h1 := TcpLayerArrive.has_syn f
  have h2 := TcpLayerArrive.has_bit f arrive.SYN 1 (by simp [arrive.SYN])
  rw [h1] at h2
  exact ok_inj h2

/-- The URG bit read the way `arrive.has` reads it. -/
theorem urg_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).urg = f.val.testBit 5 := by
  have h1 := TcpLayerArrive.has_urg f
  have h2 := TcpLayerArrive.has_bit f arrive.URG 5 (by simp [arrive.URG])
  rw [h1] at h2
  exact ok_inj h2

theorem finFree_testBit (sg : arrive.Seg) (k : Nat) :
    (finFree sg).flags.val.testBit k = (sg.flags.val.testBit k && (254 : Nat).testBit k) := by
  show (sg.flags &&& 254#u8).val.testBit k = _
  rw [UScalar.val_and, Nat.testBit_and]
  rfl

theorem finFree_fin (sg : arrive.Seg) : (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).fin = false := by
  rw [fin_testBit, finFree_testBit]
  have : (254 : Nat).testBit 0 = false := by decide
  rw [this, Bool.and_false]

theorem finFree_syn (sg : arrive.Seg) :
    (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn := by
  rw [syn_testBit, syn_testBit, finFree_testBit]
  have : (254 : Nat).testBit 1 = true := by decide
  rw [this, Bool.and_true]

theorem finFree_urg (sg : arrive.Seg) :
    (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg := by
  rw [urg_testBit, urg_testBit, finFree_testBit]
  have : (254 : Nat).testBit 5 = true := by decide
  rw [this, Bool.and_true]

/-- The URG step reads the same on the segment without its FIN. -/
theorem urgStep_finFree (c : conn.Conn B E) (sg : arrive.Seg) :
    urgStep iR iM eR eM c (finFree sg) = urgStep iR iM eR eM c sg := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, finFree_urg, bind_ok]
  unfold finFree
  rw [note_urgent_flags]

/-- With no text, the text step answers at once: whole when the segment is
at RCV.NXT, else not whole, an ACK owed for a FIN beyond RCV.NXT. -/
theorem textStage_bare (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text = 0#usize) :
    textStage iR iM eR eM c1 seg bytes pos =
      if pos = c1.incarnation.recv.next then
        ok ({ c1 with incarnation := { c1.incarnation with ack_owed := c1.incarnation.ack_owed } }, true)
      else
        ok ({ c1 with incarnation := { c1.incarnation with ack_owed := ((TcpProtoSpec.Flags.ofNat seg.flags.val).fin && decide (pos > c1.incarnation.recv.next)) || c1.incarnation.ack_owed } }, false) := by
  have hnt : ¬ (seg.text > 0#usize) := by rw [htext]; intro h; exact absurd h (by decide)
  unfold textStage
  simp only [hnt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : pos = c1.incarnation.recv.next
  · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · simp only [hp, ↓reduceIte, bind_ok, TcpLayerArrive.has_fin, uncurry_apply_pair]
    cases (TcpProtoSpec.Flags.ofNat seg.flags.val).fin <;>
      cases decide (pos > c1.incarnation.recv.next) <;> simp

/-- With text and a closed window, the text step takes nothing. -/
theorem textStage_shut (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text > 0#usize) (hshut : c1.recv.edge.val ≤ c1.recv.next.val) :
    textStage iR iM eR eM c1 seg bytes pos = ok (c1, false) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  have hw0 : ¬ (w > 0#u64) := by
    intro h
    have : 0 < w.val := h
    change c1.recv.edge.val ≤ c1.recv.next.val at hshut
    have hwv' : w.val = c1.recv.edge.val - c1.recv.next.val := hwv
    omega
  unfold textStage
  simp only [htext, decide_true, Bool.and_self, ↓reduceIte, hw, bind_ok, hw0]

/-- With text and an open window, the text step is `take_text`. -/
theorem textStage_open (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text > 0#usize) (hopen : c1.recv.next.val < c1.recv.edge.val) :
    textStage iR iM eR eM c1 seg bytes pos = (do
      let (whole1, self3) ← arrive.Conn.take_text iR iM eR eM c1 seg bytes pos
      ok (self3, whole1)) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  have hw0 : w > 0#u64 := by
    change 0 < w.val
    change c1.recv.next.val < c1.recv.edge.val at hopen
    have hwv' : w.val = c1.recv.edge.val - c1.recv.next.val := hwv
    omega
  unfold textStage
  simp only [htext, decide_true, Bool.and_self, ↓reduceIte, hw, bind_ok, hw0]

/-- **A bare FIN at RCV.NXT** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row (no text, no SYN; SEG.SEQ lifted to RCV.NXT), after the URG step leaves
`c1` (RCV.NXT kept): the text step leaves the row as it was and finds the
FIN in order, so `arrive_text` runs `arrive_fin` on the row when RCV.NXT is
below the window's edge, then the RCV.NXT limit check. -/
theorem arrive_text_bare_fin (c c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : urgStep iR iM eR eM c seg = ok c1) (hnext1 : c1.recv.next = c.recv.next)
    (htext : seg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c1 := by
  rw [arrive_text_stages iR iM eR eM c seg bytes c.recv.next hstate hsyn hpos, hurg, bind_ok]
  have hts := textStage_bare iR iM eR eM c1 seg bytes c.recv.next htext
  have hat : c.recv.next = c1.incarnation.recv.next := hnext1.symm
  rw [ite_eq_left hat] at hts
  rw [hts, bind_ok]
  exact finStep_whole iR iM eR eM _ seg c.recv.next hfin

/-- **A FIN after text** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row (no
SYN), after the URG step leaves `c1`: once `take_text` reports all the text
taken (`whole`) on a row with an open receive window, `arrive_text` runs
`arrive_fin` on the row `take_text` left under the same room test, then the
RCV.NXT limit check. -/
theorem arrive_text_fin_after_text (c c1 c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (pos : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : urgStep iR iM eR eM c seg = ok c1)
    (htext : seg.text > 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos)
    (hopen : c1.recv.next.val < c1.recv.edge.val)
    (htake : arrive.Conn.take_text iR iM eR eM c1 seg bytes pos = ok (true, c2)) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c2 := by
  rw [arrive_text_stages iR iM eR eM c seg bytes pos hstate hsyn hpos, hurg, bind_ok,
    textStage_open iR iM eR eM c1 seg bytes pos htext hopen, htake, bind_ok]
  simp only [uncurry_apply_pair, bind_ok]
  exact finStep_whole iR iM eR eM c2 seg pos hfin

/-- **The FIN step `arrive_text` runs is `arrive_fin`**: on a row whose peer
FIN is not yet taken, with RCV.NXT below the window's edge and RCV.NXT plus
one below the sequence limit, the FIN tail answers exactly the row
`arrive_fin` leaves (the limit check does not reset it). -/
theorem finTail_fin (c2 : conn.Conn B E)
    (hroom : c2.recv.next < c2.recv.edge) (hfresh : c2.recv.fin = false)
    (hlim : c2.recv.next.val + 1 < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c2 = ok c' ∧
      finTail iR iM eR eM c2 = ok c' := by
  obtain ⟨c', run, -, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c2 (by change c2.recv.next.val < seq.LIMIT.val; omega)
  have hn := (TcpLayerArrive.arrive_fin_next iR iM eR eM c2 c' run).1
  change c'.recv.next.val = c2.recv.next.val + (if c2.recv.fin then 0 else 1) at hn
  rw [hfresh] at hn
  refine ⟨c', run, ?_⟩
  unfold finTail
  have hc : (c2.recv.fin || decide (c2.recv.next < c2.recv.edge)) = true := by
    simp [hroom]
  have hnl : ¬ (c'.recv.next >= seq.LIMIT) := by
    intro h
    have : seq.LIMIT.val ≤ c'.recv.next.val := h
    simp only [Bool.false_eq_true, ↓reduceIte] at hn
    omega
  simp only [hc, ↓reduceIte, run, bind_ok, hnl]

/-- The FIN step after whole text at the window's edge owes the ACK only. -/
theorem finStep_edge (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hfresh : c2.recv.fin = false) (hedge : ¬ c2.recv.next.val < c2.recv.edge.val) :
    finStep iR iM eR eM c2 true seg pos =
      ok { c2 with incarnation := { c2.incarnation with ack_owed := true } } := by
  have hf' : c2.incarnation.recv.fin = false := hfresh
  have hc : (c2.incarnation.recv.fin ||
      decide (c2.incarnation.recv.next < c2.incarnation.recv.edge)) = false := by
    rw [hf']
    simp only [Bool.false_or, decide_eq_false_iff_not]
    exact hedge
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_self, ↓reduceIte, hc,
    Bool.false_eq_true]

/-- The row `x` is `c` with only what `arrive_text` writes on an open row
changed (the first part of `TcpLayerTopDataProcText.ArriveTextOpenPost`): the
ACK bit, the changed bit, the cold mask, the timers, the reports, the cold
receive fields, RCV.NXT, the urgent pointer, the unacknowledged count, the
receive ring and the held runs. -/
def TextFrame (c x : conn.Conn B E) : Prop :=
  x = { c with
    incarnation.ack_owed := x.ack_owed
    changed := x.changed
    incarnation.cold_mask := x.cold_mask
    incarnation.timers := x.timers
    reports := x.reports
    incarnation.recv_cold := x.recv_cold
    incarnation.recv := { c.recv with
      next := x.recv.next
      urgent := x.recv.urgent
      unacknowledged := x.recv.unacknowledged }
    recv_buffer := x.recv_buffer
    early := x.early }

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `TextFrame`. -/
theorem textFrame_ack {c c0 x : conn.Conn B E} (h : TextFrame c c0)
    (hx : x = { c0 with incarnation.ack_owed := x.ack_owed }) : TextFrame c x := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, x = { c0 with incarnation.ack_owed := a } := ⟨_, hx⟩
  exact (congrArg (fun y : conn.Conn B E => { y with incarnation.ack_owed := a }) h).trans rfl

/-- The row `x` is `c` with only what `arrive_text` writes on a row that takes
text, a FIN included, changed: `TextFrame`'s fields, the peer's FIN taken, the
state, the keep-alive and user-timeout deadlines and the TIME-WAIT flag
(`arrive_fin`). Everything else (the send side, the generation, the
agreement, the clock, the ends, the settings, the RTT and retransmission
state, the ECN state) is `c`'s. -/
def TailFrame (c x : conn.Conn B E) : Prop :=
  x = { c with
    incarnation.ack_owed := x.ack_owed
    changed := x.changed
    incarnation.cold_mask := x.cold_mask
    incarnation.timers := x.timers
    reports := x.reports
    incarnation.recv_cold := x.recv_cold
    incarnation.recv := { c.recv with
      next := x.recv.next
      urgent := x.recv.urgent
      unacknowledged := x.recv.unacknowledged
      fin := x.recv.fin }
    recv_buffer := x.recv_buffer
    early := x.early
    incarnation.state := x.state
    incarnation.keep_alive_at := x.keep_alive_at
    incarnation.user_timeout_at := x.user_timeout_at
    incarnation.tw_at_far := x.tw_at_far }

theorem tailFrame_refl (c : conn.Conn B E) : TailFrame c c := rfl

theorem tailFrame_trans {a b c : conn.Conn B E} (h1 : TailFrame a b) (h2 : TailFrame b c) :
    TailFrame a c := by
  unfold TailFrame at h1 h2 ⊢
  conv_lhs => rw [h2]
  conv_lhs => rw [h1]

theorem textFrame_tail {c x : conn.Conn B E} (h : TextFrame c x) : TailFrame c x := by
  have hf : x.recv.fin = c.recv.fin := by rw [h]
  have hs : x.state = c.state := by rw [h]
  have hk : x.keep_alive_at = c.keep_alive_at := by rw [h]
  have hu : x.user_timeout_at = c.user_timeout_at := by rw [h]
  have ht : x.tw_at_far = c.tw_at_far := by rw [h]
  unfold TailFrame
  rw [hf, hs, hk, hu, ht]
  exact h

/-- `TextFrame` keeps the state and the send side. -/
theorem textFrame_state {c x : conn.Conn B E} (h : TextFrame c x) :
    x.state = c.state ∧ x.send = c.send :=
  ⟨by rw [h], by rw [h]⟩

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `TailFrame`. -/
theorem tailFrame_ack {c c0 : conn.Conn B E} (h : TailFrame c c0) (a : Bool) :
    TailFrame c { c0 with incarnation.ack_owed := a } :=
  tailFrame_trans h rfl

/-- **`arrive_fin` changes only `TailFrame`'s fields**, from ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 with RCV.NXT below the limit, whatever the peer's FIN
and ours (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`): the cold mask,
RCV.NXT, the FIN taken, the held runs, the state, the ACK and changed bits,
the timers, the keep-alive and user-timeout deadlines and the TIME-WAIT flag. -/
theorem arrive_fin_tailFrame {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : TailFrame x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; rfl
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; rfl
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; rfl
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; rfl
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; rfl
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; rfl
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; rfl
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; rfl
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; rfl

/-- **The state `arrive_text` leaves on an open row** (RFC 9293 section
3.10.7.4, eighth check): the row's state, or, on the peer's FIN taken in
order, CLOSE-WAIT from ESTABLISHED ("Enter the CLOSE-WAIT state"), CLOSING
from FIN-WAIT-1 with our FIN not acknowledged, TIME-WAIT from FIN-WAIT-1 with
our FIN acknowledged ("If our FIN has been ACKed ... enter TIME-WAIT"), and
TIME-WAIT from FIN-WAIT-2 ("Enter the TIME-WAIT state"). -/
def OpenTailState (a b : conn.Conn B E) : Prop :=
  b.state = a.state ∨
  (a.state = .Established ∧ b.state = .CloseWait) ∨
  (a.state = .FinWait1 ∧ b.state = .Closing) ∨
  (a.state = .FinWait1 ∧ b.state = .TimeWait ∧
    ∃ at' : U64, a.send.fin = .Sent at' ∧ at'.val < a.send.una.val) ∨
  (a.state = .FinWait2 ∧ b.state = .TimeWait)

/-- **`arrive_fin` from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2** leaves one of
`OpenTailState`'s states (`TcpLayerTopCloseArriveSpec.arrive_fin_spec`, the
arms of `arrive_fin_tailFrame`). -/
theorem arrive_fin_open_state {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : OpenTailState x c6 := by
  obtain ⟨c', run', again, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  cases hf : x.recv.fin
  · obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
    rcases hst with hE | hW | h2
    · obtain ⟨off, on⟩ := est hE
      cases idle : x.idle
      · rw [off idle]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]; exact Or.inr (Or.inl ⟨hE, rfl⟩)
    · obtain ⟨unsent, sent⟩ := wait1 hW
      cases hxf : x.send.fin with
      | Sent at' =>
        obtain ⟨acked, pending⟩ := sent at' hxf
        by_cases done : x.send.una.val > at'.val
        · obtain ⟨_, e, -⟩ := acked done
          rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hW, rfl, at', hxf, done⟩)))
        · obtain ⟨off, on⟩ := pending done
          cases idle : x.idle
          · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
          · obtain ⟨_, _, e, -⟩ := on idle
            rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | None =>
        obtain ⟨off, on⟩ := unsent (Or.inl hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
      | Queued =>
        obtain ⟨off, on⟩ := unsent (Or.inr hxf)
        cases idle : x.idle
        · rw [off idle]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]; exact Or.inr (Or.inr (Or.inl ⟨hW, rfl⟩))
    · obtain ⟨_, e, -⟩ := wait2 h2
      rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩)))
  · have hntw : x.incarnation.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> (change x.incarnation.state = _ at h; rw [h]; intro h'; cases h')
    rw [(again hf).2 hntw]; exact Or.inl rfl

#print axioms arrive_fin_open_state

/-- A row with the state and the send side of `a` stands in for `a` in
`OpenTailState`. -/
theorem openTailState_of_same {a x b : conn.Conn B E} (h : OpenTailState x b)
    (hs : x.state = a.state) (hsend : x.send = a.send) : OpenTailState a b := by
  rcases h with e | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e, at', hf, hlt⟩ | ⟨h1, e⟩
  · exact Or.inl (e.trans hs)
  · exact Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.symm.trans h1, e, at', (by rw [← hsend]; exact hf), (by rw [← hsend]; exact hlt)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs.symm.trans h1, e⟩)))

/-- **An open row's text stage leaves a synchronized state**: from
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2, `OpenTailState` never reaches SYN-SENT,
SYN-RECEIVED, LISTEN or CLOSED. -/
theorem openTailState_live {a b : conn.Conn B E} (h : OpenTailState a b)
    (ha : a.state = .Established ∨ a.state = .FinWait1 ∨ a.state = .FinWait2) :
    b.state ≠ .SynSent ∧ b.state ≠ .SynReceived ∧ b.state ≠ .Listen ∧ b.state ≠ .Closed := by
  have hb : b.state = .Established ∨ b.state = .FinWait1 ∨ b.state = .FinWait2 ∨
      b.state = .CloseWait ∨ b.state = .Closing ∨ b.state = .TimeWait := by
    rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
    · rw [e]
      rcases ha with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  rcases hb with e | e | e | e | e | e <;> rw [e] <;>
    exact ⟨conn.State.noConfusion, conn.State.noConfusion, conn.State.noConfusion,
      conn.State.noConfusion⟩

/-- (C) of the FIN tail: what `hold_fin` leaves for a FIN at the place `at`
offered to the FIN-free row `c0` (any ACK bit `ao`), `edge` the window's
edge. Either the row `c0` up to its ACK bit, since `at` is at or below
RCV.NXT, at or past the edge, or past every active held run; or, above
RCV.NXT and below the edge, at the first active held run `run` that reaches
`at` (every earlier one ends below it): when `run` starts below `at`, the FIN
is kept at `at`, `run` cut at it and the later runs dropped; when it starts
at or past `at`, it and the later runs are dropped, no FIN is kept (`FAR`)
and the cold summary is refreshed. The ACK bit `ao` keeps an ACK `c0` owes
(`arrive_text` never clears `ack_owed`). -/
def FinHeldBoard (lwE : PoolProofs.Lawful eR eM) (c0 c' : conn.Conn B E) (at_ edge : Nat) :
    Prop :=
  ∃ ao : Bool, (c0.ack_owed = true → ao = true) ∧
    ((c' = { c0 with incarnation.ack_owed := ao } ∧
      (at_ ≤ c0.recv.next.val ∨ edge ≤ at_ ∨
        ∀ k (h : k < (lwE.view c0.early.rows).length), k < c0.early.len.val →
          ((lwE.view c0.early.rows).val[k]'h).end.val < at_)) ∨
    (c0.recv.next.val < at_ ∧ at_ < edge ∧
      ∃ (index : Usize) (run : assemble.Run),
        index.val < c0.early.len.val ∧ (lwE.view c0.early.rows).val[index.val]? = some run ∧
        at_ ≤ run.end.val ∧
        (∀ k (h : k < (lwE.view c0.early.rows).length), k < index.val →
          ((lwE.view c0.early.rows).val[k]'h).end.val < at_) ∧
        ((run.start.val < at_ ∧ ∃ (fin : U64) (tbl : E) (n : Usize), fin.val = at_ ∧
            n.val = index.val + 1 ∧
            (lwE.view tbl).val =
              (lwE.view c0.early.rows).val.set index.val { run with «end» := fin } ∧
            c' = { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := fin, early.rows := tbl, early.len := n }) ∨
          (at_ ≤ run.start.val ∧ ∃ mask : U8,
            conn.Conn.refresh_cold_mask iR iM eR eM
              { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := seq.FAR, early.len := index } = ok c' ∧
            c' = { c0 with incarnation.ack_owed := ao, incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }))))

private theorem idle_cases (i : conn.Idle) : i = .Off ∨ i = .On := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`arrive_fin` from ESTABLISHED, or FIN-WAIT-1 with our FIN not sent**
(RFC 9293 section 3.10.7.4, eighth check: CLOSE-WAIT or CLOSING; native
`arrive_fin`, arrive.rs, then `arm_idle` on an idle row): the
retransmission, delayed-ACK, TIME-WAIT and persist timers, the reports and the
idle setting stay; with idle off the timers and the keep-alive and
user-timeout deadlines stay; with idle on the deadlines are re-armed for the
new state (`keepAliveVal`, `userTimeoutVal`), the idle timer is their minimum
and the wake is settled. -/
theorem arrive_fin_open_keep {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨
      (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)))
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.timers.retransmit = x.timers.retransmit ∧ c6.timers.ack = x.timers.ack ∧
    c6.timers.time_wait = x.timers.time_wait ∧ c6.timers.persist = x.timers.persist ∧
    c6.reports = x.reports ∧ c6.idle = x.idle ∧ c6.tw_at_far = x.tw_at_far ∧
    ((x.idle = .Off ∧ c6.timers = x.timers ∧ c6.keep_alive_at = x.keep_alive_at ∧
        c6.user_timeout_at = x.user_timeout_at) ∨
      (x.idle = .On ∧
        c6.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c6 ∧
        c6.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c6 ∧
        c6.timers.idle.val = min c6.keep_alive_at.val c6.user_timeout_at.val ∧
        c6.timers.wake.val = min c6.timers.retransmit.val
          (min c6.timers.ack.val (min c6.timers.time_wait.val
            (min c6.timers.persist.val c6.timers.idle.val))))) := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -, -⟩ := first hfresh
  rcases hst with hE | ⟨hW, hunsent⟩
  · obtain ⟨off, on⟩ := est hE
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨idle, rfl, rfl, rfl⟩⟩
    · obtain ⟨idl, w, e, hidl, hw⟩ := on idle
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨idle, rfl, rfl, hidl, hw⟩⟩
  · obtain ⟨off, on⟩ := (wait1 hW).1 hunsent
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨idle, rfl, rfl, rfl⟩⟩
    · obtain ⟨idl, w, e, hidl, hw⟩ := on idle
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨idle, rfl, rfl, hidl, hw⟩⟩

/-- `arrive_fin` from ESTABLISHED, or FIN-WAIT-1 with our FIN not sent, keeps
the count of segments not yet acknowledged (it moves RCV.NXT over the FIN and
sets the FIN bit only). -/
theorem arrive_fin_open_unack {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨
      (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)))
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.recv.unacknowledged = x.recv.unacknowledged := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -, -⟩ := first hfresh
  rcases hst with hE | ⟨hW, hunsent⟩
  · obtain ⟨off, on⟩ := est hE
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
    · obtain ⟨idl, w, e, -, -⟩ := on idle
      rw [e]
  · obtain ⟨off, on⟩ := (wait1 hW).1 hunsent
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
    · obtain ⟨idl, w, e, -, -⟩ := on idle
      rw [e]

/-- `FinHeldBoard` changes neither the timers, the reports, the keep-alive and
user-timeout deadlines, the state, the idle setting nor the peer's FIN taken:
only the ACK bit, the held runs, the kept FIN and the cold mask. -/
theorem finHeldBoard_frame (lwE : PoolProofs.Lawful eR eM) {c0 c' : conn.Conn B E} {at_ edge : Nat}
    (h : FinHeldBoard iR iM eR eM lwE c0 c' at_ edge) :
    c'.timers = c0.timers ∧ c'.reports = c0.reports ∧ c'.keep_alive_at = c0.keep_alive_at ∧
      c'.user_timeout_at = c0.user_timeout_at ∧ c'.state = c0.state ∧ c'.idle = c0.idle ∧
      c'.recv.fin = c0.recv.fin ∧ c'.tw_at_far = c0.tw_at_far ∧ TailFrame c0 c' := by
  obtain ⟨ao, -, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ := h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Holding a FIN preserves the lower bound on receive runs. A newly kept
FIN is backed by the run ending at the marker. -/
theorem finHeldBoard_early_fields (lwE : PoolProofs.Lawful eR eM)
    {c0 c' : conn.Conn B E} {at_ edge : Nat}
    (held : FinHeldBoard iR iM eR eM lwE c0 c' at_ edge)
    (fits : c0.early.len.val ≤ (lwE.view c0.early.rows).val.length)
    (above : ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c0.early.rows) c0.early.len,
      c0.recv.next.val < r.1)
    (unheld : ¬ TcpLayerArrive.KeptFin c0) :
    (∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len,
      c'.recv.next.val < r.1) ∧
    ((keptPeerFin c').isSome = true →
      ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len,
        r.2 = c'.recv_cold.early_fin.val) := by
  let rows := (lwE.view c0.early.rows).val
  have startAbove (j : Nat) (active : j < c0.early.len.val) :
      c0.recv.next.val < (rows[j]'(active.trans_le fits)).start.val := by
    let board := TcpLayerSackInv.boardOf (lwE.view c0.early.rows) c0.early.len
    have inBoard : j < board.length := by
      simpa [board, TcpLayerSackInv.boardOf, Nat.min_eq_left fits] using active
    have lower := above _ (List.getElem_mem (l := board) inBoard)
    simpa [board, TcpLayerSackInv.boardOf, List.getElem_take, rows] using lower
  rcases held with ⟨ack, -, ⟨shape, -⟩ | ⟨_, _, index, run, active, entry, _, _,
    ⟨_, fin, table, count, _, size, view, shape⟩ | ⟨_, mask, _, shape⟩⟩⟩
  · subst c'
    have none : keptPeerFin c0 = none :=
      (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => unheld ⟨lo, hi⟩)
    refine ⟨above, ?_⟩
    change (keptPeerFin c0).isSome = true → _
    rw [none]
    intro h
    cases h
  · subst c'
    let board := TcpLayerSackInv.boardOf (lwE.view table) count
    have short : count.val ≤ (lwE.view table).val.length := by
      rw [view, List.length_set, size]
      exact (Nat.succ_le_of_lt active).trans fits
    have length : board.length = count.val := by
      simp [board, TcpLayerSackInv.boardOf, Nat.min_eq_left short]
    have entryAt : rows[index.val]'(active.trans_le fits) = run := by
      have found := entry
      change rows[index.val]? = some run at found
      rw [List.getElem?_eq_getElem (active.trans_le fits)] at found
      exact Option.some.inj found
    have cut : (lwE.view table).val[index.val]? = some { run with «end» := fin } := by
      rw [view]
      exact List.getElem?_set_self (active.trans_le fits)
    refine ⟨?_, fun _ => ?_⟩
    · change ∀ r ∈ board, c0.recv.next.val < r.1
      intro r hr
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp hr
      have activeJ : j < c0.early.len.val := by
        rw [length, size] at bound
        omega
      have tableIndex : j < (lwE.view table).val.length := by
        rw [length] at bound
        exact bound.trans_le short
      have start : (board[j]'bound).1 = (rows[j]'(activeJ.trans_le fits)).start.val := by
        simp only [board, TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take]
        by_cases same : index.val = j
        · subst j
          have found := cut
          rw [List.getElem?_eq_getElem tableIndex] at found
          rw [Option.some.inj found, entryAt]
        · have found : (lwE.view table).val[j]? = some (rows[j]'(activeJ.trans_le fits)) := by
            rw [view, List.getElem?_set_ne (by omega)]
            exact List.getElem?_eq_getElem (activeJ.trans_le fits)
          rw [List.getElem?_eq_getElem tableIndex] at found
          rw [Option.some.inj found]
      rw [start]
      exact startAbove j activeJ
    · change ∃ r ∈ board, r.2 = fin.val
      have bound : index.val < board.length := by rw [length, size]; omega
      refine ⟨board[index.val], List.getElem_mem bound, ?_⟩
      have tableIndex : index.val < (lwE.view table).val.length := by
        rw [length] at bound
        exact bound.trans_le short
      rw [List.getElem?_eq_getElem tableIndex] at cut
      simp only [board, TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take]
      rw [Option.some.inj cut]
  · subst c'
    have none := keptPeerFin_fresh
      { c0 with
        incarnation.ack_owed := ack
        incarnation.cold_mask := mask
        incarnation.recv_cold.early_fin := seq.FAR
        early.len := index } rfl
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp hr
      have activeJ : j < c0.early.len.val := by
        simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take] at bound
        exact (Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _)).trans active
      simpa only [TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take, rows] using
        startAbove j activeJ
    · intro h
      rw [none] at h
      cases h

#print axioms finHeldBoard_early_fields

/-- **The FIN tail, by case.** The FIN step on a row `Y` that is `c0` (the
row the same segment without FIN leaves, `hwT`/`hwF` saying where its text
ended) with any ACK bit, after text taken `whole` or not: (A) the FIN is in
order below the edge and taken by `arrive_fin` (held runs cleared); (B) it is
in order at the edge, so only an ACK is owed; (C) it is not in order and
offered to `hold_fin`: the row stays the FIN-free one, or keeps the FIN with
its run table cut after the run ending at it. -/
theorem fin_tail_cases (lwE : PoolProofs.Lawful eR eM) (c c0 Y : conn.Conn B E)
    (sg : arrive.Seg) (pos : U64) (whole : Bool)
    (hY : Y = { c0 with incarnation.ack_owed := Y.ack_owed })
    (hao : c0.ack_owed = true → Y.ack_owed = true)
    (hstate0 : c0.state = .Established ∨ c0.state = .FinWait1 ∨ c0.state = .FinWait2)
    (hfresh0 : c0.recv.fin = false) (hedge0 : c0.recv.edge = c.recv.edge)
    (hst0 : c0.state = c.state) (hle0 : c0.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val) (hnk0 : ¬ TcpLayerArrive.KeptFin c0)
    (hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hfit : pos.val + sg.text.val < 2 ^ 64)
    (hwT : whole = true → c0.recv.next.val = pos.val + sg.text.val)
    (hwF : whole = false → pos.val + sg.text.val ≠ c0.recv.next.val ∨
      c0.recv.next.val = c.recv.edge.val) :
    ∃ c', (do
      let c3 ← finStep iR iM eR eM Y whole sg pos
      limitStep iR iM eR eM c3) = ok c' ∧
    ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
        x.recv.next.val = pos.val + sg.text.val ∧ x.recv.next.val < c.recv.edge.val ∧
        x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
        c'.recv.fin = true ∧ c'.early.len = 0#usize ∧
        x = { c0 with incarnation.ack_owed := x.ack_owed }) ∨
      (c0.recv.next.val = pos.val + sg.text.val ∧ c0.recv.next.val = c.recv.edge.val ∧
        c' = { c0 with incarnation.ack_owed := true }) ∨
      ((pos.val + sg.text.val ≠ c0.recv.next.val ∨ c0.recv.next.val = c.recv.edge.val) ∧
        FinHeldBoard iR iM eR eM lwE c0 c' (pos.val + sg.text.val) c.recv.edge.val)) := by
  obtain ⟨ao, rfl⟩ : ∃ ao : Bool, Y = { c0 with incarnation.ack_owed := ao } := ⟨_, hY⟩
  have hlim0 : c0.recv.next.val < seq.LIMIT.val := by omega
  have he : c0.recv.edge.val = c.recv.edge.val := by rw [hedge0]
  cases whole with
  | true =>
    have hnextT := hwT rfl
    by_cases hroom : c0.recv.next.val < c.recv.edge.val
    · obtain ⟨c'', hfr, htl⟩ := finTail_fin iR iM eR eM
        { c0 with incarnation.ack_owed := ao }
        (by show c0.recv.next.val < c0.recv.edge.val; omega)
        hfresh0 (by show c0.recv.next.val + 1 < seq.LIMIT.val; omega)
      refine ⟨c'', (finStep_whole iR iM eR eM { c0 with incarnation.ack_owed := ao } sg pos hfin).trans htl,
        Or.inl ?_⟩
      exact ⟨_, hfr, hnextT, hroom, hedge0, hfresh0, hst0,
        (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1,
        (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
          (c := { c0 with incarnation.ack_owed := ao }) hstate0 hfresh0 hlim0 hfr).2.1, rfl⟩
    · have hshut : ¬ ({ c0 with incarnation.ack_owed := ao } : conn.Conn B E).recv.next.val <
          ({ c0 with incarnation.ack_owed := ao } : conn.Conn B E).recv.edge.val := by
        show ¬ c0.recv.next.val < c0.recv.edge.val; omega
      refine ⟨{ c0 with incarnation.ack_owed := true }, ?_, Or.inr (Or.inl ⟨hnextT, by omega, rfl⟩)⟩
      rw [finStep_edge iR iM eR eM { c0 with incarnation.ack_owed := ao } sg pos hfin hfresh0 hshut,
        bind_ok]
      exact limitStep_ok iR iM eR eM { c0 with incarnation.ack_owed := true } hlim0
  | false =>
    obtain ⟨fin, hfinv, hstep⟩ := finStep_held iR iM eR eM
      { c0 with incarnation.ack_owed := ao } sg pos hfin hfit
    obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
      { c0 with incarnation.ack_owed := ao } fin hlen0
    obtain ⟨_, _, _, _, hframe⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM
      { c0 with incarnation.ack_owed := ao } final fin hhold
    have hlimF : final.recv.next.val < seq.LIMIT.val := by rw [hframe]; exact hlim0
    refine ⟨final, ?_, Or.inr (Or.inr ⟨hwF rfl, ao, hao, ?_⟩)⟩
    · rw [hstep, hhold, bind_ok]
      exact limitStep_ok iR iM eR eM final hlimF
    rcases hcases with ⟨rfl, reason⟩ |
      ⟨hlo, hhi, -, index, run, hidx, hget, hend, hbefore, ⟨hstart, tbl, n, hn, hview, rfl⟩ |
        ⟨hstart, mask, hrefresh, rfl⟩⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rcases reason with low | high | ⟨kept1, kept2⟩ | absent
      · left
        have low' : fin.val ≤ c0.recv.next.val := low
        omega
      · right; left
        have high' : c0.recv.edge.val ≤ fin.val := high
        omega
      · right; left
        have k1 : c0.recv.next.val ≤ c0.recv_cold.early_fin.val := kept1
        have k2 : c0.recv_cold.early_fin.val ≤ fin.val := kept2
        have nk : ¬ (c0.recv.next.val ≤ c0.recv_cold.early_fin.val ∧
            c0.recv_cold.early_fin.val < c0.recv.edge.val) := hnk0
        omega
      · right; right
        intro k h hk
        rw [← hfinv]
        exact absent k h hk
    · have hlo' : c0.recv.next.val < fin.val := hlo
      have hhi' : fin.val < c0.recv.edge.val := hhi
      refine Or.inr ⟨by omega, by omega, index, run, hidx, hget, by omega,
        fun k h hk => by rw [← hfinv]; exact hbefore k h hk,
        Or.inl ⟨by omega, fin, tbl, n, hfinv, hn, hview, rfl⟩⟩
    · have hlo' : c0.recv.next.val < fin.val := hlo
      have hhi' : fin.val < c0.recv.edge.val := hhi
      refine Or.inr ⟨by omega, by omega, index, run, hidx, hget, by omega,
        fun k h hk => by rw [← hfinv]; exact hbefore k h hk,
        Or.inr ⟨by omega, mask, hrefresh, rfl⟩⟩

/-- What the text stage of a FIN segment keeps of the row it starts from, up to
the FIN step: the retransmission, TIME-WAIT, persist and idle timers, the
wake settled over them or the timers unchanged (`text_taken` arms only the
delayed-ACK timer), and the close report (`note_urgent` writes only the
urgent report). -/
structure FinTakeKeep (c x : conn.Conn B E) : Prop where
  retransmit : x.timers.retransmit = c.timers.retransmit
  time_wait : x.timers.time_wait = c.timers.time_wait
  persist : x.timers.persist = c.timers.persist
  idle : x.timers.idle = c.timers.idle
  wake : (x.timers.wake.val = min x.timers.retransmit.val
      (min x.timers.ack.val (min x.timers.time_wait.val
        (min x.timers.persist.val x.timers.idle.val)))) ∨ x.timers = c.timers
  close : x.reports.close = c.reports.close

/-- One more segment not yet acknowledged, saturating at 255, is at least
one and at most one more. -/
theorem sat_add_one_bounds (a : U8) :
    0 < (core.num.U8.saturating_add a 1#u8).val ∧
      (core.num.U8.saturating_add a 1#u8).val ≤ a.val + 1 := by
  rw [core.num.U8.saturating_add_val_eq]
  have hm : UScalar.max .U8 = 255 := by
    simp [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits]
  rw [hm]
  have h1 : (1#u8 : U8).val = 1 := rfl
  omega

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `FinTakeKeep`. -/
theorem finTakeKeep_ack {c c0 x : conn.Conn B E} (h : FinTakeKeep c c0)
    (hx : x = { c0 with incarnation.ack_owed := x.ack_owed }) : FinTakeKeep c x := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, x = { c0 with incarnation.ack_owed := a } := ⟨_, hx⟩
  exact ⟨h.retransmit, h.time_wait, h.persist, h.idle, h.wake, h.close⟩

/-- The urgent report changes no close report. -/
private theorem reports_close_of_notify {b : Bool} {r0 r : conn.Reports} {P : Prop}
    (h1 : b = true →
      r0 = { r with urgent := true, urgent_remaining := r0.urgent_remaining, pending := true } ∧ P)
    (h2 : b = false → r0 = r) : r0.close = r.close := by
  cases b
  · rw [h2 rfl]
  · have e := (h1 rfl).1
    rw [e]

/-- The row the same segment without its FIN leaves (`ArriveTextOpenPost`)
keeps `FinTakeKeep`: the text step's timers (`TakeTextBytesPost`), and the
close report under either urgent case. -/
theorem finTakeKeep_of_post (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 sg bytes) :
    FinTakeKeep c c0 := by
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at h
  obtain ⟨-, -, -, -, -, hn1, hn2, take⟩ := h
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t_rt, t_tw, t_per, t_idle, t_wake, -⟩ := take
  exact ⟨t_rt, t_tw, t_per, t_idle, t_wake,
    reports_close_of_notify (r0 := c0.reports) (r := c.reports) hn1 hn2⟩

/-- The text stage keeps an owed ACK owed: `arrive_text` never clears
`ack_owed` (`TakeTextBytesPost`). -/
theorem post_ack_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 sg bytes) :
    c.ack_owed = true → c0.ack_owed = true := by
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at h
  obtain ⟨-, -, -, -, -, -, -, take⟩ := h
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hack, -⟩ := take
  exact hack

/-- **N1: what `arrive_text` leaves on the board for a FIN segment** (URG
allowed, no SYN) on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that has
not taken the peer's FIN and keeps none: against `c0`, the row the same
segment without its FIN leaves (`TcpLayerTopDataProcText`'s
`ArriveTextOpenPost`), with the FIN's place `at` the end of the text:

* (A) the FIN taken in order below the window's edge: `arrive_fin` on a row
  with RCV.NXT at `at`; the peer's FIN taken, the held runs cleared; that row
  keeps the input's timers but the delayed-ACK one, and its close report
  (`FinTakeKeep`);
* (B) whole at the receive edge: the FIN-free row, an ACK owed;
* (C) not in order (`at` is not RCV.NXT of `c0`, or RCV.NXT is at the edge):
  `FinHeldBoard`; an `at` from the old RCV.NXT below the edge is then past
  RCV.NXT of `c0` (the text was held). -/
theorem arrive_text_fin_board (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c0 c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0 ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes ∧
      ¬ TcpLayerArrive.KeptFin c0 ∧
      arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c' ∧
      ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val)) := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hskip : c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv]
  -- The run of the same segment without its FIN.
  have hsyn0 : ((finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [finFree_syn]; exact hsyn)
  have hfin0 : ((finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin _) (finFree_fin sg)
  obtain ⟨c0, hrun0, hpost0, hnk0⟩ :=
    TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c (finFree sg) bytes
      hstate hfresh hsyn0 hfin0 hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next
      hseg hnk
  have hrun0c := hrun0
  have keep0 : FinTakeKeep c c0 := finTakeKeep_of_post iR iM eR eM lwB lwE hpost0
  have hpost := hpost0
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hpost
  obtain ⟨heq0, -, -, -, -, -, -, htake0⟩ := hpost
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost, finFree] at htake0
  rw [← hposv] at htake0
  obtain ⟨-, ring0, cap0, start0, hn_ge0, hn_le0, len0, hruns0, _, _, _, _, _, _, _, _,
    coverage0, _, _, oldBytes0, newBytes0, _⟩ := htake0
  have bytes0 : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE
      c sg bytes pos.val c0.recv.next.val c0.recv_buffer :=
    ⟨hn_ge0, coverage0, ring0, cap0, start0, len0, oldBytes0, newBytes0⟩
  have hedge0 : c0.recv.edge = c.recv.edge := by rw [heq0]
  have hfresh0 : c0.recv.fin = false := by rw [← hfresh, heq0]
  have hst0 : c0.state = c.state := by rw [heq0]
  have hle0 : c0.recv.next.val ≤ c.recv.edge.val := hn_le0
  have hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length := hruns0.len_le
  have hstate0 : c0.state = .Established ∨ c0.state = .FinWait1 ∨ c0.state = .FinWait2 := by
    rw [hst0]; exact hstate
  -- Both runs in stages, after the same URG step.
  have hstages := arrive_text_stages iR iM eR eM c sg bytes pos hstate hsyn hpos
  have hstages0 := arrive_text_stages iR iM eR eM c (finFree sg) bytes pos hstate
    (by rw [finFree_syn]; exact hsyn) hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf_rx.1
    have h2 := hwf_rx.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, cm1, up1, reps1, rcold1, hc1e,
      hreps1⟩ :=
    urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  have hc1' : urgStep iR iM eR eM c (finFree sg) = ok c1 := by rw [urgStep_finFree]; exact hc1
  rw [hc1, bind_ok] at hstages
  rw [hc1', bind_ok] at hstages0
  rw [hstages0] at hrun0
  have hnk1 : ¬ TcpLayerArrive.KeptFin c1 := by
    have hn1' : c1.incarnation.recv.next = c.incarnation.recv.next := hn1
    have he1' : c1.incarnation.recv.edge = c.incarnation.recv.edge := he1
    have hk1' : c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := hk1
    unfold TcpLayerArrive.KeptFin
    rw [hn1', he1', hk1']
    exact hnk
  have hle1 : c1.recv.next.val ≤ c.recv.edge.val := by rw [hn1]; exact hnext_le_edge
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  -- The FIN-free run's row after its text step is `c0`.
  have hzero : ∀ (x : conn.Conn B E) (whole : Bool),
      textStage iR iM eR eM c1 (finFree sg) bytes pos = ok (x, whole) →
      x.recv.next.val ≤ c.recv.edge.val → c0 = x := by
    intro x whole hts hx
    rw [hts, bind_ok] at hrun0
    change (do let c3 ← finStep iR iM eR eM x whole (finFree sg) pos; limitStep iR iM eR eM c3) =
      ok c0 at hrun0
    rw [finStep_nofin iR iM eR eM x whole (finFree sg) pos (finFree_fin sg), bind_ok,
      limitStep_ok iR iM eR eM x (by omega)] at hrun0
    exact (ok_inj hrun0).symm
  -- The FIN segment's run is its FIN step on the row its text step leaves.
  have hlast : ∀ (Y : conn.Conn B E) (whole : Bool) (c' : conn.Conn B E),
      textStage iR iM eR eM c1 sg bytes pos = ok (Y, whole) →
      (do let c3 ← finStep iR iM eR eM Y whole sg pos; limitStep iR iM eR eM c3) = ok c' →
      arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c' := by
    intro Y whole c' hts hrun
    rw [hstages, hts, bind_ok]
    exact hrun
  -- The text step of the FIN segment: on a row that is `c0` up to its ACK
  -- bit, or (`fin_here`) the whole text taken in order below the edge.
  have hstage : (∃ (Y : conn.Conn B E) (whole : Bool),
        textStage iR iM eR eM c1 sg bytes pos = ok (Y, whole) ∧
        Y = { c0 with incarnation.ack_owed := Y.ack_owed } ∧
        (c0.ack_owed = true → Y.ack_owed = true) ∧
        (whole = true → c0.recv.next.val = pos.val + sg.text.val) ∧
        (whole = false → pos.val + sg.text.val ≠ c0.recv.next.val ∨
          c0.recv.next.val = c.recv.edge.val) ∧
        (whole = false → c.recv.next.val ≤ pos.val + sg.text.val →
          pos.val + sg.text.val < c.recv.edge.val → c0.recv.next.val < pos.val + sg.text.val)) ∨
      (∃ X : conn.Conn B E, textStage iR iM eR eM c1 sg bytes pos = ok (X, true) ∧
        X.recv.next.val = pos.val + sg.text.val ∧ X.recv.next.val < c.recv.edge.val ∧
        X.recv.edge = c.recv.edge ∧ X.recv.fin = false ∧ X.state = c.state ∧ TextFrame c X ∧
        TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
          pos.val X.recv.next.val X.recv_buffer ∧ FinTakeKeep c X ∧
        0 < X.recv.unacknowledged.val ∧
        X.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1) := by
    by_cases htx : sg.text > 0#usize
    · by_cases hopen : c1.recv.next.val < c1.recv.edge.val
      · have hts := textStage_open iR iM eR eM c1 sg bytes pos htx hopen
        have hts0 := textStage_open iR iM eR eM c1 (finFree sg) bytes pos htx hopen
        have hb : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          have h := (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.FIN).symm.trans
            (TcpLayerArrive.has_fin sg.flags)
          rw [ok_inj h]; exact hfin
        rcases TcpLayerTopCloseArriveTextSpec.take_text_fin_split iR iM eR eM lwB lwE c1 sg
            (finFree sg) bytes pos rfl rfl hfin0 hb hcms1 (by rw [hb1]; exact hwf_rx)
            (by rw [hearly1, hn1, he1]; exact hinv_early) (by rw [hb1, hn1, he1]; exact hwin_le_rm)
            (by rw [hn1, he1]; exact hnext_le_edge) (by rw [he1]; omega) hseg
            (by rw [hn1]; exact hskip) hnk1 with
          ⟨hsame, hwhole⟩ | ⟨ao, tm, nxt', buf', htake, -, hnxtv, hnxt_lt, hRing, htm⟩
        · -- The FIN segment takes the text as the FIN-free one does.
          rw [hts0] at hrun0
          obtain ⟨⟨x, whole⟩, hswap, -⟩ := TcpLayerArrive.bind_ok_inv hrun0
          obtain ⟨⟨whole', x'⟩, htk0, hsw⟩ := TcpLayerArrive.bind_ok_inv hswap
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsw).symm
          have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (whole, x) :=
            hsame.trans htk0
          obtain ⟨hwT, hwF, hwN, hxle⟩ := hwhole whole x htk
          have hxle' : x.recv.next.val ≤ c.recv.edge.val := by rw [← he1]; exact hxle
          obtain rfl := hzero x whole (by simp only [hts0, htk0, bind_ok, uncurry_apply_pair]) hxle'
          exact Or.inl ⟨c0, whole, by simp only [hts, htk, bind_ok, uncurry_apply_pair], rfl, id, hwT,
            fun h => by rw [← he1]; exact hwF h,
            fun h h1 h2 => hwN h (by rw [hn1v]; exact h1) (by rw [he1]; exact h2)⟩
        · -- `fin_here`: the FIN is in order right after the text.
          obtain ⟨X, hX⟩ : ∃ X : conn.Conn B E, X = { c1 with incarnation.ack_owed := ao, changed := true, incarnation.cold_mask := c1.cold_mask, incarnation.timers := tm, incarnation.recv := { c1.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c1.recv.unacknowledged 1#u8 }, recv_buffer := buf', early := c1.early, incarnation.recv_cold := c1.recv_cold } :=
            ⟨_, rfl⟩
          rw [← hX] at htake
          have hXn : X.recv.next = nxt' := by rw [hX]
          have hXe : X.recv.edge = c1.recv.edge := by rw [hX]
          have hXf : X.recv.fin = c1.recv.fin := by rw [hX]
          have hXs : X.state = c1.state := by rw [hX]
          have hXb : X.recv_buffer = buf' := by rw [hX]
          have hBytes : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg
              bytes pos.val X.recv.next.val X.recv_buffer := by
            unfold TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes at hRing ⊢
            rwa [hb1, hearly1, hn1, he1, ← hXn, ← hXb] at hRing
          have hc1t : c1.timers = c.timers := by rw [hc1e]
          have hc1r : c1.reports.close = c.reports.close := by rw [hc1e]; exact hreps1
          have hKeep : FinTakeKeep c X := by
            obtain ⟨tm1, tm2, tm3, tm4, tm5⟩ := htm
            rw [hX]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · show tm.retransmit = c.timers.retransmit
              rw [tm1, hc1t]
            · show tm.time_wait = c.timers.time_wait
              rw [tm2, hc1t]
            · show tm.persist = c.timers.persist
              rw [tm3, hc1t]
            · show tm.idle = c.timers.idle
              rw [tm4, hc1t]
            · show (tm.wake.val = min tm.retransmit.val
                (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))) ∨
                tm = c.timers
              rcases tm5 with h | h
              · exact Or.inl h
              · exact Or.inr (h.trans hc1t)
            · show c1.reports.close = c.reports.close
              exact hc1r
          have hXu : X.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
            rw [hX]
            change core.num.U8.saturating_add c1.recv.unacknowledged 1#u8 = _
            rw [hc1e]
          have hsat := sat_add_one_bounds c.recv.unacknowledged
          exact Or.inr ⟨X, by simp only [hts, htake, bind_ok, uncurry_apply_pair], by rw [hXn, hnxtv],
            by rw [hXn, ← he1]; exact hnxt_lt, by rw [hXe, he1], by rw [hXf, hf1]; exact hfresh,
            by rw [hXs, hs1], by unfold TextFrame; rw [hX, hc1e], hBytes, hKeep,
            by rw [hXu]; exact hsat.1, by rw [hXu]; exact hsat.2⟩
      · -- A closed window: nothing taken.
        have hshut : c1.recv.edge.val ≤ c1.recv.next.val := by omega
        have hts := textStage_shut iR iM eR eM c1 sg bytes pos htx hshut
        have hts0 := textStage_shut iR iM eR eM c1 (finFree sg) bytes pos htx hshut
        have he1v := congrArg UScalar.val he1
        obtain rfl := hzero c1 false hts0 hle1
        exact Or.inl ⟨c0, false, hts, rfl, id, (fun h => by cases h), fun _ => Or.inr (by omega),
          fun _ _ _ => by omega⟩
    · -- No text: the FIN at the segment's place.
      have htext0 : sg.text = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0 < sg.text.val) := fun h => htx h
        have z : (0#usize : Usize).val = 0 := rfl
        omega
      have htv : sg.text.val = 0 := by rw [htext0]; rfl
      have hts := textStage_bare iR iM eR eM c1 sg bytes pos htext0
      have hts0 := textStage_bare iR iM eR eM c1 (finFree sg) bytes pos htext0
      by_cases hp : pos = c1.incarnation.recv.next
      · rw [ite_eq_left hp] at hts hts0
        have hpv : pos.val = c1.recv.next.val := congrArg UScalar.val hp
        obtain rfl := hzero _ true hts0 (by show c1.recv.next.val ≤ c.recv.edge.val; exact hle1)
        exact Or.inl ⟨_, true, hts, rfl, id,
          fun _ => by show c1.recv.next.val = pos.val + sg.text.val; omega, (fun h => by cases h),
          fun h => by cases h⟩
      · rw [ite_eq_right hp] at hts hts0
        have hpv : pos.val ≠ c1.recv.next.val := fun h => hp (UScalar.eq_of_val_eq h)
        obtain rfl := hzero _ false hts0 (by show c1.recv.next.val ≤ c.recv.edge.val; exact hle1)
        refine Or.inl ⟨_, false, hts, rfl, fun h => ?_, (fun h => by cases h),
          fun _ => Or.inl (by show pos.val + sg.text.val ≠ c1.recv.next.val; omega),
          fun _ h1 _ => by show c1.recv.next.val < pos.val + sg.text.val; omega⟩
        -- The FIN segment's bare step owes an ACK whenever the FIN-free one does.
        have h1 : c1.incarnation.ack_owed = true := by
          simpa only [conn.Conn.ack_owed, finFree_fin, Bool.false_and, Bool.false_or] using h
        simp only [conn.Conn.ack_owed, h1, Bool.or_true]
  rcases hstage with ⟨Y, whole, hts, hY, hao, hwT, hwF, hwN⟩ |
    ⟨X, hts, hXn, hXlt, hXe, hXf, hXs, hXT, hBytes, hXK, hXu0, hXu1⟩
  · obtain ⟨c', hc', hcases⟩ := fin_tail_cases iR iM eR eM lwE c c0 Y sg pos whole hY hao hstate0
      hfresh0 hedge0 hst0 hle0 hedge_lt hnk0 hlen0 hfin hfit hwT hwF
    refine ⟨c0, c', hrun0c, hpost0, hnk0, hlast Y whole c' hts hc', ?_⟩
    rcases hcases with ⟨x, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | hB | ⟨hne, hheld⟩
    · exact Or.inl ⟨x, a1, a2, a3, a4, a5, a6, a7, a8, textFrame_ack heq0 a9,
        by rw [a9]; exact bytes0, finTakeKeep_ack keep0 a9, Or.inl ⟨by rw [a9], by rw [a9]⟩⟩
    · exact Or.inr (Or.inl hB)
    · refine Or.inr (Or.inr ⟨hne, fun h1 h2 => ?_, hheld⟩)
      cases whole with
      | true =>
        have e := hwT rfl
        omega
      | false => exact hwN rfl h1 h2
  · obtain ⟨c', hfr, htl⟩ := finTail_fin iR iM eR eM X
      (by show X.recv.next.val < X.recv.edge.val; rw [hXe]; exact hXlt)
      hXf (by omega)
    have hstateX : X.state = .Established ∨ X.state = .FinWait1 ∨ X.state = .FinWait2 := by
      rw [hXs]; exact hstate
    refine ⟨c0, c', hrun0c, hpost0, hnk0,
      hlast X true c' hts ((finStep_whole iR iM eR eM X sg pos hfin).trans htl), Or.inl ?_⟩
    exact ⟨X, hfr, hXn, hXlt, hXe, hXf, hXs,
      (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1,
      (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame (c := X) hstateX hXf
        (by omega) hfr).2.1, hXT, hBytes, hXK, Or.inr ⟨hXu0, hXu1⟩⟩

/-- What the text stage of a FIN segment keeps of the row it starts from
(`fin_tail_keep`): the retransmission, TIME-WAIT and persist timers, the close
report and the idle setting, and only `TailFrame`'s fields change; and the
idle timer, the keep-alive and
user-timeout deadlines and a settled wake (or the timers unchanged), or, on
an idle row whose FIN was taken, the deadlines re-armed for the new state. -/
structure FinTailKeep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  retransmit : d.timers.retransmit = c.timers.retransmit
  time_wait : d.timers.time_wait = c.timers.time_wait
  persist : d.timers.persist = c.timers.persist
  close : d.reports.close = c.reports.close
  idle : d.idle = c.idle
  tw_at_far : d.tw_at_far = c.tw_at_far
  deadlines : ((d.state = c.state ∨ c.idle = .Off) ∧
      d.timers.idle = c.timers.idle ∧ d.keep_alive_at = c.keep_alive_at ∧
      d.user_timeout_at = c.user_timeout_at ∧
      ((d.timers.wake.val = min d.timers.retransmit.val
        (min d.timers.ack.val (min d.timers.time_wait.val
          (min d.timers.persist.val d.timers.idle.val)))) ∨ d.timers = c.timers)) ∨
    (c.idle = .On ∧
      d.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal d ∧
      d.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal d ∧
      d.timers.idle.val = min d.keep_alive_at.val d.user_timeout_at.val ∧
      d.timers.wake.val = min d.timers.retransmit.val
        (min d.timers.ack.val (min d.timers.time_wait.val
          (min d.timers.persist.val d.timers.idle.val))))

/-- **The FIN tail keeps `FinTailKeep`** over the three arms of
`arrive_text_fin_board`, from ESTABLISHED or FIN-WAIT-1 with our FIN not sent:
(A) `FinTakeKeep` of the text stage then `arrive_fin_open_keep`; (B) the
FIN-free row with an ACK owed (`finTakeKeep_of_post`); (C) `FinHeldBoard` on
the FIN-free row (`finHeldBoard_frame`). -/
theorem fin_tail_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨
      (c.state = .FinWait1 ∧ (c.send.fin = .None ∨ c.send.fin = .Queued)))
    (hpost0 : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val) :
    FinTailKeep c c' := by
  have k0 := finTakeKeep_of_post iR iM eR eM lwB lwE hpost0
  have hp := hpost0
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hp
  have heq0 := hp.1
  have k0ka : c0.keep_alive_at = c.keep_alive_at := by rw [heq0]
  have k0ut : c0.user_timeout_at = c.user_timeout_at := by rw [heq0]
  have k0id : c0.idle = c.idle := by rw [heq0]
  have k0tw : c0.tw_at_far = c.tw_at_far := by rw [heq0]
  have k0st : c0.state = c.state := by rw [heq0]
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, -, -, hxT, -, k1, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (textFrame_state hxT).2
    have hxka : x.keep_alive_at = c.keep_alive_at := by rw [hxT]
    have hxut : x.user_timeout_at = c.user_timeout_at := by rw [hxT]
    have hxid : x.idle = c.idle := by rw [hxT]
    have hxtw : x.tw_at_far = c.tw_at_far := by rw [hxT]
    have hxst : x.state = .Established ∨
        (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)) := by
      rw [hxs, hxsend]; exact hstate
    obtain ⟨r1, -, r3, r4, r5, r6, rtw, r7⟩ :=
      arrive_fin_open_keep iR iM eR eM hxst hfresh (by omega) hx
    have hxst3 : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2 := by
      rcases hxst with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    refine ⟨tailFrame_trans (textFrame_tail hxT)
        (arrive_fin_tailFrame iR iM eR eM hxst3 (by omega) hx), r1.trans k1.retransmit, r3.trans k1.time_wait, r4.trans k1.persist,
      by rw [r5]; exact k1.close, r6.trans hxid, rtw.trans hxtw, ?_⟩
    rcases r7 with ⟨hoff, ht, hka, hut⟩ | ⟨hon, hka, hut, hidl, hw⟩
    · refine Or.inl ⟨Or.inr (hxid.symm.trans hoff), by rw [ht]; exact k1.idle, hka.trans hxka,
        hut.trans hxut, ?_⟩
      rw [ht]
      exact k1.wake
    · exact Or.inr ⟨hxid.symm.trans hon, hka, hut, hidl, hw⟩
  · exact ⟨tailFrame_ack (textFrame_tail heq0) true, k0.retransmit, k0.time_wait, k0.persist,
      k0.close, k0id, k0tw, Or.inl ⟨Or.inl k0st, k0.idle, k0ka, k0ut, k0.wake⟩⟩
  · obtain ⟨ht, hr, hka, hut, hst, hid, -, htw, hfr⟩ := finHeldBoard_frame iR iM eR eM lwE held
    refine ⟨tailFrame_trans (textFrame_tail heq0) hfr, by rw [ht]; exact k0.retransmit, by rw [ht]; exact k0.time_wait,
      by rw [ht]; exact k0.persist, by rw [hr]; exact k0.close, hid.trans k0id, htw.trans k0tw,
      Or.inl ⟨Or.inl (hst.trans k0st), by rw [ht]; exact k0.idle, hka.trans k0ka, hut.trans k0ut, ?_⟩⟩
    rw [ht]
    exact k0.wake

end conn

end TcpLayerTopCloseArriveFinTake

#print axioms TcpLayerTopCloseArriveFinTake.take_general_established_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec
#print axioms TcpLayerTopCloseArriveFinTake.arrive_row_with_fin_spec
#print axioms TcpLayerTopCloseArriveFinTake.fin_not_predicted
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_with_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_fin_after_text
#print axioms TcpLayerTopCloseArriveFinTake.finTail_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_stages
#print axioms TcpLayerTopCloseArriveFinTake.urgStep_frame
#print axioms TcpLayerTopCloseArriveFinTake.fin_tail_cases
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_fin_board
#print axioms TcpLayerTopCloseArriveFinTake.finTakeKeep_of_post
#print axioms TcpLayerTopCloseArriveFinTake.arrive_fin_open_keep
#print axioms TcpLayerTopCloseArriveFinTake.arrive_fin_open_unack
#print axioms TcpLayerTopCloseArriveFinTake.sat_add_one_bounds
#print axioms TcpLayerTopCloseArriveFinTake.finHeldBoard_frame
#print axioms TcpLayerTopCloseArriveFinTake.fin_tail_keep
