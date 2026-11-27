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
* `arrive_text_bare_fin`: `arrive_text` on a FIN with no text, no SYN and no
  URG at RCV.NXT on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row runs
  `arrive_fin` on that row when RCV.NXT is below the window's edge (else it
  only owes the ACK), then the RCV.NXT limit check.
* `arrive_text_fin_after_text`: with text, once `take_text` reports all of
  it taken (`whole`), `arrive_text` runs `arrive_fin` on the row `take_text`
  left, under the same room test.
* `finTail_fin`: with room and RCV.NXT plus one below the limit, that FIN
  tail is exactly `arrive_fin`'s row, which `TcpLayerTopCloseArriveFinStep`
  reads per state.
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

/-- **A bare FIN at RCV.NXT** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row (no text, no SYN, no URG; SEG.SEQ lifted to RCV.NXT): the text step
leaves the row as it was and finds the FIN in order, so `arrive_text` runs
`arrive_fin` on the row when RCV.NXT is below the window's edge, then the
RCV.NXT limit check. -/
theorem arrive_text_bare_fin (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false)
    (htext : seg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c := by
  unfold arrive.Conn.arrive_text finTail
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, TcpLayerArrive.has_urg,
    TcpLayerArrive.has_fin, hsyn, hurg, hfin, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := c.recv.next)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; have := c.recv.next.hBounds; scalar_tac))
  have htpe : tp = c.recv.next := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  have hceta : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  have hnt : ¬ (seg.text > 0#usize) := by rw [htext]; intro h; exact absurd h (by decide)
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hceta, bind_ok,
    hnt, decide_false, Bool.and_true, Bool.true_and, uncurry_apply_pair]

/-- **A FIN after text** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row (no
SYN, no URG): once `take_text` reports all the text taken (`whole`) on a row
with an open receive window, `arrive_text` runs `arrive_fin` on the row
`take_text` left under the same room test, then the RCV.NXT limit check. -/
theorem arrive_text_fin_after_text (c c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (pos w : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false)
    (htext : seg.text > 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w) (hw0 : w > 0#u64)
    (htake : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (true, c2)) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c2 := by
  unfold arrive.Conn.arrive_text finTail
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, TcpLayerArrive.has_urg,
    TcpLayerArrive.has_fin, hsyn, hurg, hfin, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : pos.val + 0 ≤ UScalar.max UScalarTy.U64 := by have := pos.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := pos)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; exact hpb))
  have htpe : tp = pos := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  have hceta : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hceta, bind_ok,
    htext, decide_true, Bool.and_true, Bool.true_and, hw, hw0, htake, uncurry_apply_pair,
    Bool.and_self]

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
