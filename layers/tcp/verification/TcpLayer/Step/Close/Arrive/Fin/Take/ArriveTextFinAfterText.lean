import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ArriveRowAdvancingAckBackedFinCases
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.ArriveOpenGeneral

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
variable {M Bf Rn Rw Ow : Type}

open TcpProtoSpec TcpLayerTopDataRing TcpLayerSackInv in
/-- When the selected advancing ACK reaches a backed-FIN receive, the
native host writes back the exact row selected by the capped text. -/
theorem take_general_advancing_ack_backed_fin
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s2 : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {now now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {original c final : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {ends : conn.Ends} {wr present : Bool} {ecr : U32} {reply : arrive.Reply}
    {ack position textPosition : U64} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (take : TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 original back ends wr present ecr)
    (write : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some original, back))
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some final) ∧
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

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `arrive_row_with` and `arrive_open_with` on a FIN segment -/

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
    simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]
  have ha : (arrive.ACK : U8).val = 16 := arrive.ACK_val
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
  rw [TcpEffect.arrive_open_general_eq] at hg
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

/-- With no URG, the URG step leaves the row as it was. -/
theorem urgStep_no_urg (c : conn.Conn B E) (seg : arrive.Seg)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false) :
    urgStep iR iM eR eM c seg = ok c := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, hurg, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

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

end conn

end TcpLayerTopCloseArriveFinTake

#print axioms TcpLayerTopCloseArriveFinTake.arrive_row_with_fin_spec
#print axioms TcpLayerTopCloseArriveFinTake.fin_not_predicted
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_with_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_fin_after_text
