import TcpLayer.Lemmas.Arrive.ArriveRfc.OldSyn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Data.General.Predicted
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt
import TcpLayer.Lemmas.Data.Tick.RowTimers
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Walk

/-! # An open row takes the text at RCV.NXT

`row_takes_text`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 with nothing kept early and no timestamps, a
segment `<ACK>` at RCV.NXT that acknowledges SND.UNA moves RCV.NXT by its text, when the window and the buffer hold it.
Header prediction and a CE mark change nothing about it. The row's timers run first, and may close it.

RFC 9293 3.10.7.4, seventh check: "Once the TCP endpoint takes responsibility for the data, it advances RCV.NXT over the
data accepted". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAcceptable (acceptable_spec lifted nativeOk ok_of_spec)
open TcpProtoSpec (Flags)
open TcpLayerRowTimers TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralPredicted
open TcpLayerTopDataGeneralPredictedFall
open TcpLayerTopCloseArrivePeerFinGoRow (Synced synced_ne arrive_text_host)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lawful : PoolProofs.Lawful iR iM} {c next : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {ce : Bool} {reply : arrive.Reply}

/-- A row that takes text at RCV.NXT up to its window: past the handshake, the peer's side open, nothing kept early, no
timestamps, and its positions and window within their limits. -/
structure Takes (lawful : PoolProofs.Lawful iR iM) (c : conn.Conn B E) : Prop where
  state : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨ c.incarnation.state = .FinWait2
  early : c.early.len = 0#usize
  stamps : c.incarnation.agreed.stamps = .Off
  start : 4294967296 ≤ c.incarnation.recv.next.val
  limit : c.incarnation.recv.next.val < seq.LIMIT.val
  window : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824
  room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
    (lawful.view c.recv_buffer.storage).length - c.recv_buffer.len.val
  iss : seq.CYCLE.val ≤ c.incarnation.send.iss.val
  una : c.incarnation.send.iss.val < c.incarnation.send.una.val
  sent : c.incarnation.send.una.val ≤ c.incarnation.send.max.val
  last : c.incarnation.send.max.val < seq.LIMIT.val
  shift : c.incarnation.agreed.send_shift.val ≤ 14

theorem Takes.kept (takes : Takes lawful c) (kept : TimersKept c next) : Takes lawful next := by
  obtain ⟨state, iss, una, max, recv, buffer, early, agreed, -⟩ := kept
  cases takes
  constructor <;> simp only [state, iss, una, max, recv, buffer, early, agreed] <;> assumption

/-- Text at RCV.NXT inside the window, on a segment `<ACK>` of SND.UNA. -/
structure NextText (c : conn.Conn B E) (sg : arrive.Seg) : Prop where
  flags : sg.flags = 16#u8 ∨ sg.flags = 24#u8
  atSeq : seq.wire c.incarnation.recv.next = ok sg.seq
  atAck : seq.wire c.incarnation.send.una = ok sg.ack
  some_ : 0 < sg.text.val
  short : sg.text.val < 65536
  fits : sg.text.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val

theorem NextText.kept (text : NextText c sg) (kept : TimersKept c next) : NextText next sg :=
  ⟨text.flags, by rw [kept.recv]; exact text.atSeq, by rw [kept.una]; exact text.atAck, text.some_, text.short,
    by rw [kept.recv]; exact text.fits⟩

/-- Text at RCV.NXT inside the window passes the first check. -/
private theorem text_passes (takes : Takes lawful c)
    (atSeq : lifted c.incarnation.recv.next.val sg.seq.val = c.incarnation.recv.next.val) (some_ : 0 < sg.text.val)
    (short : sg.text.val < 65536) (fits : sg.text.val ≤ c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (noFin : (Flags.ofNat sg.flags.val).fin = false) : ChecksPass iR iM eR eM c sg := by
  have limit := takes.limit
  rw [seq.LIMIT_val] at limit
  have small : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 := takes.window
  refine ⟨by simp only [pawsRejects, takes.stamps, ite_self], fun L W acc _ lengthRun windowRun accRun _ => .inl ?_⟩
  obtain ⟨_, window, windowVal⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  obtain rfl := Library.ok_inj (windowRun.symm.trans window)
  obtain ⟨_, length, lengthVal⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec sg (by omega))
  obtain rfl := Library.ok_inj (lengthRun.symm.trans length)
  simp only [noSyn, noFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at lengthVal
  obtain ⟨_, accepted, value⟩ := ok_of_spec (acceptable_spec c.incarnation.recv.next W sg.seq L takes.start limit
    (windowVal ▸ small) (by omega))
  rw [Library.ok_inj (accRun.symm.trans accepted), value, nativeOk, atSeq, ite_eq_right (by omega)]
  exact decide_eq_true ⟨by omega, by omega⟩

/-- An ACK of SND.UNA lets the segment on, with the receive side as it was and in a state that takes text. -/
private theorem ack_at_una {step : arrive.Step} (takes : Takes lawful c)
    (atAck : seq.wire c.incarnation.send.una = ok sg.ack)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack 0#u8 = ok (step, next)) :
    step = .Go ∧ next.incarnation.recv = c.incarnation.recv ∧
      (next.state = .Established ∨ next.state = .FinWait1 ∨ next.state = .FinWait2) ∧
      next.recv_buffer = c.recv_buffer ∧ next.early = c.early := by
  have acked := takes.una
  have sent := takes.sent
  have low := takes.iss
  have last := takes.last
  rw [seq.CYCLE_val] at low
  rw [seq.LIMIT_val] at last
  have fresh : c.incarnation.state ≠ .SynReceived := by
    rcases takes.state with s | s | s <;> rw [s] <;> nofun
  exact TcpLayerArrive.arrive_ack_go iR iM eR eM c sg step next (by omega) (.inr takes.state) (absurd · fresh)
    (fun _ => by
      rw [lifted_self c.incarnation.send.una _ (by omega) atAck]
      exact have inside := TcpEffect.AckInside.of_una_le acked (Nat.le_refl _) sent; ⟨inside.low, inside.high⟩) run

/-- The row took all of the text: RCV.NXT moved by it, and the row is open while RCV.NXT is below its limit. -/
structure TookText (c next : conn.Conn B E) (count : Nat) : Prop where
  moved : next.incarnation.recv.next.val = c.incarnation.recv.next.val + count
  opened : next.incarnation.recv.next.val < seq.LIMIT.val → next.incarnation.state ≠ .Closed

/-- **A row takes the whole text of a segment at RCV.NXT that the window and the buffer hold.** -/
theorem general_takes_text (takes : Takes lawful c) (text : NextText c sg)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack 0#u8 ce = ok (reply, next)) :
    TookText c next sg.text.val := by
  obtain ⟨flags, atSeq, atAck, some_, short, fits⟩ := text
  have room := takes.room
  have early := takes.early
  have limit := takes.limit
  rw [seq.LIMIT_val] at limit
  have here : lifted c.incarnation.recv.next.val sg.seq.val = c.incarnation.recv.next.val :=
    lifted_self _ _ takes.start atSeq
  obtain ⟨noRst, noSyn, noFin, ack⟩ : (Flags.ofNat sg.flags.val).rst = false ∧
      (Flags.ofNat sg.flags.val).syn = false ∧ (Flags.ofNat sg.flags.val).fin = false ∧
      (Flags.ofNat sg.flags.val).ack = true := by
    rcases flags with is_ | is_ <;> rw [is_] <;> decide
  have passes : ChecksPass iR iM eR eM c sg := text_passes takes here some_ short fits noSyn noFin
  obtain ⟨step, acked, ackRun, -⟩ := aogw_ack_with_text_passed iR iM eR eM c sg bytes sack 0#u8 ce reply next run
    noRst (by rcases takes.state with s | s | s <;> rw [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, s]) (passed_of_no_syn passes noSyn) ack
  obtain ⟨rfl, recv, open_, ring, sorted⟩ := ack_at_una takes atAck ackRun
  obtain ⟨_, _, _, tail⟩ := aogw_go_run iR iM eR eM c sg bytes sack 0#u8 ce reply next acked run noRst passes noSyn
    ack ackRun
  obtain ⟨entered, taken, textRun, received, ends, recvIn, stateIn, ringIn, earlyIn, _⟩ :=
    TcpLayerArrive.ArriveRfcInternal.go_tail_text iR iM eR eM tail
  rw [recv] at recvIn
  rw [ring] at ringIn
  rw [sorted] at earlyIn
  have inOpen : entered.incarnation.state = .Established ∨ entered.incarnation.state = .FinWait1 ∨
      entered.incarnation.state = .FinWait2 := stateIn.symm ▸ open_
  refine ⟨?_, fun below => ?_⟩
  swap
  · rw [ends]
    rw [received] at below
    exact (synced_ne (arrive_text_host iR iM eR eM textRun
      (by rcases inOpen with is | is | is <;> simp [is, Synced]) below).2.1).1
  obtain ⟨storage, view, took⟩ := TcpLayerArrive.arrive_text_inorder iR iM eR eM entered taken sg bytes
    inOpen noSyn (by rw [recvIn]; exact limit)
    (by rw [recvIn, here]) (by rw [recvIn, here]; omega) short (by rw [recvIn]; omega) textRun
  obtain rfl := Library.ok_inj ((lawful.as_ref _).symm.trans view)
  have all : TcpLayerArrive.takenCount entered (sg.text.val - (entered.incarnation.recv.next.val -
      lifted entered.incarnation.recv.next.val sg.seq.val))
      ((lawful.view entered.recv_buffer.storage).length - entered.recv_buffer.len.val) = sg.text.val := by
    simp only [TcpLayerArrive.takenCount, recvIn, here, ringIn, earlyIn, early, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte]
    omega
  rw [all] at took
  obtain ⟨_, upTo, _, at_⟩ := took (U64.ofNatCore (c.incarnation.recv.next.val + sg.text.val) (by scalar_tac))
    (by rw [recvIn]; rfl)
  rw [upTo (.inl (by rw [earlyIn, early]))] at at_
  rw [received, at_]
  simp [noFin, earlyIn, early]

/-- The same on the path without SACK blocks and CE mark, header prediction included. -/
private theorem open_takes_text (takes : Takes lawful c) (text : NextText c sg)
    (run : arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (reply, next)) :
    TookText c next sg.text.val := by
  have general {reply} (run : arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (reply, next)) :=
    general_takes_text takes text
      ((TcpEffect.arrive_open_general_eq iR iM eR eM c sg bytes).symm.trans run)
  by_cases predicted : ∃ w rm, PredData iR iM eR eM c sg w rm
  · obtain ⟨w, rm, d⟩ := predicted
    exact general (arrive_open_predicted_data_eq_general iR iM eR eM c next reply sg bytes w rm takes.start takes.limit
      takes.window takes.iss takes.una takes.sent takes.last takes.shift d.head.state d.head.flags d.head.seq
      d.head.early d.head.fin d.head.idle d.head.keep_alive d.head.snd_wnd d.head.seg_wnd d.head.stamps d.head.paws
      d.text d.ack d.window d.text_le_window d.room d.text_le_room (by have := text.short; omega) run).2.2
  · exact general (arrive_open_fall iR iM eR eM c next reply sg bytes (fun w rm d => predicted ⟨w, rm, d⟩)
      (fun _ d => d.no_text text.some_) run)

/-- **A row that takes a segment at RCV.NXT takes the segment's text, unless its timers close it.** -/
theorem row_takes_text (lwE : PoolProofs.Lawful eR eM) {key : Std.Array U8 32#usize} {micros : Std.U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {offers : Bool} {now : U64} {mtu : U32} (takes : Takes lawful c) (timed : Timed lawful c) (text : NextText c sg)
    (sackless : decoded.options.sack_len = 0#u8)
    (run : arrive_row_with_mtu iR iM eR eM c key micros decoded sg bytes net sp dp ce offers now mtu =
        ok (reply, next)) :
    next.incarnation.state = .Closed ∧ TcpEffect.StaysEmpty c next ∨ TookText c next sg.text.val := by
  obtain ⟨ticked, handled, tick, rfl, ended, _⟩ := ticks_first run
  rcases row_ticked lwE timed tick with closed | ⟨_, kept⟩
  · obtain rfl := ended closed
    exact .inl ⟨closed, (row_ticked_empty tick :)⟩
  have state := kept.state ▸ takes.state
  have takes := takes.kept kept
  have text := text.kept kept
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_mtu_open_spec iR iM eR eM c ticked key decoded sg bytes net sp dp ce
      offers now mtu tick (by unfold TcpLayerTopDataGeneralRowWith.OpenWithState; tauto),
    TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec iR iM eR eM ticked decoded sg bytes ce offers
      (by rcases takes.state with s | s | s <;> rw [s] <;> nofun)
      (.inl (by rcases takes.state with s | s | s <;> rw [s] <;> nofun)), sackless] at run
  obtain ⟨taken, run, same⟩ := TcpEffect.thenWaits_inv run
  rw [same]
  suffices TookText ticked taken sg.text.val from .inr ⟨this.moved.trans (by rw [kept.recv]), this.opened⟩
  rcases TcpLayerWalk.ite_cases run with ⟨_, run⟩ | ⟨_, run⟩
  · exact general_takes_text takes text run
  · exact open_takes_text takes text run

end TcpLayerDataArrives
