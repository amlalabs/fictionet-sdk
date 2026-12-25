import TcpLayer.Lemmas.Arrive.ArriveRfc.OldSyn
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt
import TcpLayer.Lemmas.OpenGo.Tail

/-! # An open row takes the text at RCV.NXT

`open_takes_text`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 with nothing kept early and no timestamps, a
segment `<ACK>` at RCV.NXT that acknowledges SND.UNA moves RCV.NXT by its text, when the window and the buffer hold it.
SACK blocks and a CE mark change nothing about it.

RFC 9293 3.10.7.4, seventh check: "Once the TCP endpoint takes responsibility for the data, it advances RCV.NXT over the
data accepted". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAcceptable (acceptable_spec lifted nativeOk ok_of_spec)
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {deviceMtu : U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {c next : conn.Conn B E} {a : Agreed} {p : List Event}
  {rs : ReceiveState} {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool} {reply : arrive.Reply}

/-- Text at RCV.NXT inside the window passes the first check. -/
private theorem text_passes (env : OpenEnv deviceMtu lwB lwE c a p rs) (stamps : c.incarnation.agreed.stamps = .Off)
    (atSeq : lifted c.incarnation.recv.next.val sg.seq.val = c.incarnation.recv.next.val) (some_ : 0 < sg.text.val)
    (short : sg.text.val < 65536) (fits : sg.text.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (noFin : (Flags.ofNat sg.flags.val).fin = false) : ChecksPass iR iM eR eM c sg := by
  have limit := env.next_lim
  rw [seq.LIMIT_val] at limit
  have small : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 := env.wnd_le
  refine ⟨by simp only [pawsRejects, stamps, ite_self], fun L W acc _ lengthRun windowRun accRun _ => .inl ?_⟩
  obtain ⟨_, window, windowVal⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  obtain rfl := Library.ok_inj (windowRun.symm.trans window)
  obtain ⟨_, length, lengthVal⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec sg (by omega))
  obtain rfl := Library.ok_inj (lengthRun.symm.trans length)
  simp only [noSyn, noFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at lengthVal
  obtain ⟨_, accepted, value⟩ := ok_of_spec (acceptable_spec c.incarnation.recv.next W sg.seq L env.next_lo limit
    (windowVal ▸ small) (by omega))
  rw [Library.ok_inj (accRun.symm.trans accepted), value, nativeOk, atSeq, ite_eq_right (by omega)]
  exact decide_eq_true ⟨by omega, by omega⟩

/-- An ACK of SND.UNA lets the segment on, with the receive side as it was and in a state that takes text. -/
private theorem ack_at_una (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (atAck : seq.wire c.incarnation.send.una = ok sg.ack) :
    ∃ acked, arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, acked) ∧
      (acked.state = .Established ∨ acked.state = .FinWait1 ∨ acked.state = .FinWait2) ∧
      acked.incarnation.recv = c.incarnation.recv ∧ acked.recv_buffer = c.recv_buffer ∧ acked.early = c.early := by
  have low := env.iss_lo
  have past := env.iss_le_una
  have sent := env.una_le_max
  have limit := env.max_lim
  have flight := env.flight_le
  have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have last : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, step, acked, run, lift, _, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE c sg sack sackLen env.state
      env.cold env.send_buf env.flight.planning env.sacked low (by omega) past sent limit.le (by omega) env.next_lim
      env.send_shift env.cong env.rtt_valid env.rtt_bounded
      (by rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> omega)
  obtain rfl := Library.ok_inj (lift.symm.trans
    (TcpLayerTopDataGeneralPredicted.lift_at _ _ (by omega) (by omega) atAck))
  have facts := inside ⟨TcpEffect.ackLow_le_una c, sent⟩
  obtain ⟨ring, sorted⟩ := facts.receive_storage
  have moved := facts.fin_transition
  obtain ⟨rfl, open_⟩ : step = .Go ∧ (acked.state = .Established ∨ acked.state = .FinWait1 ∨
      acked.state = .FinWait2) := by
    clear * - moved state
    grind
  exact ⟨acked, run, open_, facts.recv_kept, ring, sorted⟩

/-- **RCV.NXT moves by the whole text of a segment at RCV.NXT that the window and the buffer hold.** -/
theorem open_takes_text (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (early : c.early.len = 0#usize) (stamps : c.incarnation.agreed.stamps = .Off)
    (flags : sg.flags = 16#u8 ∨ sg.flags = 24#u8)
    (atSeq : seq.wire c.incarnation.recv.next = ok sg.seq) (atAck : seq.wire c.incarnation.send.una = ok sg.ack)
    (some_ : 0 < sg.text.val) (short : sg.text.val < 65536)
    (fits : sg.text.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    (room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce = ok (reply, next)) :
    next.recv.next.val = c.incarnation.recv.next.val + sg.text.val := by
  have limit := env.next_lim
  rw [seq.LIMIT_val] at limit
  have here : lifted c.incarnation.recv.next.val sg.seq.val = c.incarnation.recv.next.val :=
    TcpLayerTopDataGeneralPredicted.lifted_self _ _ env.next_lo atSeq
  obtain ⟨noRst, noSyn, noFin, ack⟩ : (Flags.ofNat sg.flags.val).rst = false ∧
      (Flags.ofNat sg.flags.val).syn = false ∧ (Flags.ofNat sg.flags.val).fin = false ∧
      (Flags.ofNat sg.flags.val).ack = true := by
    rcases flags with is_ | is_ <;> rw [is_] <;> decide
  obtain ⟨acked, ackRun, open_, recv, ring, sorted⟩ :=
    ack_at_una (sack := sack) (sackLen := sackLen) env state atAck
  obtain ⟨_, _, _, tail⟩ := aogw_go_run iR iM eR eM c sg bytes sack sackLen ce reply next acked run noRst
    (text_passes env stamps here some_ short fits noSyn noFin) noSyn ack ackRun
  obtain ⟨entered, taken, text, received, recvIn, stateIn, ringIn, earlyIn, _⟩ :=
    TcpLayerArrive.ArriveRfcInternal.go_tail_text iR iM eR eM tail
  rw [recv] at recvIn
  rw [ring] at ringIn
  rw [sorted] at earlyIn
  obtain ⟨storage, view, took⟩ := TcpLayerArrive.arrive_text_inorder iR iM eR eM entered taken sg bytes
    (stateIn.symm ▸ (open_ : acked.incarnation.state = _ ∨ _)) noSyn (by rw [recvIn]; exact limit)
    (by rw [recvIn, here]) (by rw [recvIn, here]; omega) short (by rw [recvIn]; omega) text
  obtain rfl := Library.ok_inj ((lwB.as_ref _).symm.trans view)
  have all : TcpLayerArrive.takenCount entered (sg.text.val - (entered.incarnation.recv.next.val -
      lifted entered.incarnation.recv.next.val sg.seq.val))
      ((lwB.view entered.recv_buffer.storage).length - entered.recv_buffer.len.val) = sg.text.val := by
    simp only [TcpLayerArrive.takenCount, recvIn, here, ringIn, earlyIn, early, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte]
    omega
  rw [all] at took
  obtain ⟨_, upTo, _, at_⟩ := took (U64.ofNatCore (c.incarnation.recv.next.val + sg.text.val) (by scalar_tac))
    (by rw [recvIn]; rfl)
  rw [upTo (.inl (by rw [earlyIn, early]))] at at_
  show next.incarnation.recv.next.val = _
  rw [received, at_]
  simp [noFin, earlyIn, early]

end TcpLayerDataArrives
