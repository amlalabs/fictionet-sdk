import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.Tick.RowTimers
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait

/-! # The window that the answer to a SYN opens

`answer_opens`: a row in SYN-SENT that takes the `<SYN,ACK>` of its SYN, without options and text, offers a window of its free buffer above the IRS of the segment, up to 65535 octets: it announced that window
on its SYN, and without the Window Scale option no more fits the field.

RFC 9293 3.10.7.3, fourth check: "RCV.NXT is set to SEG.SEQ+1, IRS is set to SEG.SEQ". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (min64_val max64_val)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerRowTimers
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopHandshakeSynSentEstRow TcpLayerTopHandshakeSynSentEstTextNative

set_option autoImplicit false

namespace TcpLayerAnswerWindow

variable {B E : Type}

/-- The row is past the handshake, has the IRS `irs`, and offered `window` octets above it. -/
def Offered (row : conn.Conn B E) (irs window : Nat) : Prop :=
  TcpEffect.Synchronized row.incarnation.state ∧ row.incarnation.recv.irs.val = irs ∧
    irs + 1 + window ≤ row.incarnation.recv.edge.val

variable {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The `<SYN,ACK>` that a row in SYN-SENT waits for, without options and text: it acknowledges the SYN that went, and
the device and the path hold an octet of text. -/
structure NextAnswer (c : conn.Conn B E) (sg : arrive.Seg) : Prop where
  state : c.incarnation.state = .SynSent
  empty : c.recv_buffer.len = 0#usize
  flags : sg.flags = 18#u8
  text : sg.text = 0#usize
  stamps : sg.stamps = none
  acks : ∃ ack, seq.lift_seq c.incarnation.send.una sg.ack = ok ack ∧ c.incarnation.send.iss < ack ∧
    c.incarnation.send.una < ack ∧ ack ≤ c.incarnation.send.max
  receives : 0 < c.incarnation.agreed.receive_mss.val
  path : TcpEffect.PathRoom c

theorem NextAnswer.kept {row next : conn.Conn B E} {sg : arrive.Seg} (answer : NextAnswer row sg)
    (kept : TimersKept row next) : NextAnswer next sg where
  state := kept.state.trans answer.state
  empty := by rw [kept.recv_buffer]; exact answer.empty
  flags := answer.flags
  text := answer.text
  stamps := answer.stamps
  acks := by rw [kept.una, kept.iss, kept.max]; exact answer.acks
  receives := by rw [kept.agreed]; exact answer.receives
  path := kept.path answer.path

/-- The answer echoes no timestamp. -/
theorem NextAnswer.quiet {row : conn.Conn B E} {sg : arrive.Seg} (answer : NextAnswer row sg) :
    TcpEffect.echoesUnsent row sg.stamps = false := by
  rw [answer.stamps]; unfold TcpEffect.echoesUnsent TcpEffect.echoesUnsentAt; split <;> rfl

/-- The answer leaves room to send. -/
theorem NextAnswer.sends {row : conn.Conn B E} {sg : arrive.Seg} {mss : Option U16} (answer : NextAnswer row sg)
    (run : arrive.Conn.send_mss_for iR iM eR eM row mss sg.stamps.isSome = ok 0#u64) : False :=
  TcpLayerListenMtu.send_mss_for_pos iR iM eR eM row mss _ _ run (by rw [answer.stamps]; simpa using answer.receives) answer.path
    rfl

/-- The receive side after the handshake's part of the answer: nothing came yet, and the window does not scale. -/
private theorem handshake_received {row next : conn.Conn B E} {mss : Option U16} {seg : arrive.Seg} {shift : U8}
    {sack : fictionet_proto_tcp.segment.Permitted}
    (run : TcpEffect.SynSentHandshake iR iM eR eM row mss none sack seg shift true next) :
    next.recv_buffer = row.recv_buffer ∧ next.incarnation.agreed.receive_shift = 0#u8 ∧
      next.incarnation.recv.irs.val = 2 ^ 32 + seg.seq.val ∧
      next.incarnation.recv.next.val = 2 ^ 32 + seg.seq.val + 1 ∧
      next.incarnation.recv.edge = next.incarnation.recv.next := by
  cases run with
  | @intro heardRow irs received agreed heard irsRun nextRun agree refresh =>
    have before := (heard_kept iR iM eR eM _ _ _ heard).recv_buffer
    have irsVal := Library.add_val irsRun
    have nextVal := Library.add_val nextRun
    have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have wide : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := by simp
    have one : (1#u64 : U64).val = 1 := rfl
    obtain ⟨mask, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree heardRow agreed true) seg.flags true)
    obtain rfl := Library.ok_inj (shaped.symm.trans refresh)
    have shiftKept : (TcpEffect.synSentEcnInput agreed seg.flags true).incarnation.agreed.receive_shift =
        agreed.incarnation.agreed.receive_shift := by
      unfold TcpEffect.synSentEcnInput; dsimp only; split <;> split <;> rfl
    have same : TcpEffect.synSentAfterAgree heardRow agreed true = agreed := by
      simp [TcpEffect.synSentAfterAgree]
    rw [same]
    match TcpEffect.agree_to_run iR iM eR eM agree with
    | .agreed (refresh_ok := last) .. =>
      obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
      obtain rfl := Library.ok_inj (shaped.symm.trans last)
      refine ⟨before, shiftKept, ?_, ?_, rfl⟩
      · show irs.val = _
        omega
      · show received.val = _
        omega

/-- **A `<SYN,ACK>` without options and text opens a window of the free buffer, up to 65535 octets.** -/
theorem answer_opens (lawful : PoolProofs.Lawful iR iM) {row next : conn.Conn B E} {mss : Option U16}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {reply : arrive.Reply} (answer : NextAnswer row seg) (ring : RingWf lawful row.recv_buffer)
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss none sack seg bytes shift = ok (reply, next)) :
    Offered next (2 ^ 32 + seg.seq.val) (min (lawful.view row.recv_buffer.storage).length 65535) := by
  obtain ⟨-, empty, flags, text, -, ⟨ack, lifted, above, unacked, sent⟩, -, -⟩ := id answer
  have isAck : seg.flags &&& arrive.ACK ≠ 0#u8 := by rw [flags, arrive.ACK_eq]; decide
  have taken {b} (status : TcpEffect.SynSentAckStatus row seg.flags seg.ack seg.stamps b) : b = true :=
    status.det (decide_eq_true unacked ▸ .ack isAck lifted above sent answer.quiet)
  have noRst : seg.flags &&& arrive.RST = 0#u8 := by rw [flags, arrive.RST_eq]; decide
  have noUrg : seg.flags &&& arrive.URG = 0#u8 := by rw [flags, arrive.URG_eq]; decide
  have noFin : seg.flags &&& arrive.FIN = 0#u8 := by rw [flags, arrive.FIN_eq]; decide
  cases (TcpEffect.arrive_syn_sent_effect iR iM eR eM row mss none sack seg bytes shift _).mp run with
  | unacceptable_ack _ again out =>
    cases Library.ok_inj (again.symm.trans lifted)
    exact (out.elim (not_le_of_gt above) (not_lt_of_ge sent)).elim
  | unsent_echo _ _ _ _ unsent => cases unsent.symm.trans answer.quiet
  | zero_mss_keep _ _ _ zero | zero_mss_reset _ _ _ zero =>
    exact (NextAnswer.sends (row := { row with owes := true }) { answer with } zero).elim
  | rst_reset _ rst | rst_ignored _ rst => exact absurd noRst rst
  | no_syn _ _ syn => rw [flags, arrive.SYN_eq] at syn; exact absurd syn (by decide)
  | syn_received status => cases taken status
  | established_text _ _ _ _ _ _ _ _ _ more =>
    exact (more.elim (· noUrg)
      (·.elim (fun some => by rw [text] at some; exact absurd some (by decide)) (· noFin))).elim
  | @established _ opened ack acked _ _ _ _ _ _ handshake _ syn offer =>
    obtain ⟨buffer, unscaled, irs, received, edge⟩ := handshake_received handshake
    have kept := syn_acked_kept iR iM eR eM _ _ _ syn
    have small := seg.seq.hBounds
    cases (TcpEffect.offer_window_effect iR iM eR eM _ _).mp offer with
    | @offered window shifted field scaled candidate newEdge window_ shift_ min_ scale_ add_ max_ =>
      have bufferKept : acked.recv_buffer = row.recv_buffer := kept.recv_buffer.trans buffer
      have recvKept : acked.incarnation.recv = opened.incarnation.recv := kept.recv
      have noShift : acked.incarnation.agreed.receive_shift = 0#u8 :=
        (congrArg conn.Agreed.receive_shift kept.agreed).trans unscaled
      obtain ⟨_, again, free⟩ := window_offered_fresh (eR := eR) (eM := eM) lawful
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
        (by show RingWf lawful acked.recv_buffer; rw [bufferKept]; exact ring)
        (by show acked.recv_buffer.len = _; rw [bufferKept]; exact empty)
        (by show acked.incarnation.recv.edge = acked.incarnation.recv.next; rw [recvKept]; exact edge)
        (by show acked.incarnation.recv.next.val < _; rw [recvKept, received]; simp at small; omega)
      obtain rfl := Library.ok_inj (window_.symm.trans again)
      have zero : (0#u8 : U8).val = 0 := rfl
      have shifted_ : shifted.val = window.val := by
        obtain ⟨_, same, value, -⟩ := ok_of_spec (UScalar.ShiftRight_spec window acked.incarnation.agreed.receive_shift
          (by rw [noShift]; decide))
        rw [← Library.ok_inj (same.symm.trans shift_), value, noShift, zero, Nat.shiftRight_zero]
      have scaled_ : scaled.val = field.val := by
        obtain ⟨_, same, value, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec field acked.incarnation.agreed.receive_shift
          (UScalar.size .U64) (by rw [noShift]; decide) rfl)
        rw [← Library.ok_inj (same.symm.trans scale_), value, noShift, zero, Nat.shiftLeft_zero]
        exact Nat.mod_eq_of_lt field.hSize
      have reach : candidate.val = acked.incarnation.recv.next.val + _ := Library.add_val add_
      refine ⟨?_, ?_, ?_⟩
      · show TcpEffect.Synchronized acked.incarnation.state
        rw [show acked.incarnation.state = .Established from kept.state]
        exact ⟨nofun, nofun, nofun, nofun⟩
      · show acked.incarnation.recv.irs.val = _
        rw [recvKept]; exact irs
      · show _ ≤ newEdge.val
        have most := max64_val max_
        have least := min64_val min_
        have cap : (65535#u64 : U64).val = 65535 := rfl
        rw [show _ = (lawful.view acked.recv_buffer.storage).length from free, bufferKept] at shifted_
        rw [recvKept, received] at reach
        omega

/-- The same for the whole row, whose timers run first. -/
theorem row_answer_opens (lwE : PoolProofs.Lawful eR eM) {lawful : PoolProofs.Lawful iR iM} {row next : conn.Conn B E}
    {key : Std.Array U8 32#usize} {micros : Std.U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {bytes : Slice U8}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {ce offers : Bool} {now : U64} {mtu : U32}
    {reply : arrive.Reply} (timed : Timed lawful row) (answer : NextAnswer row seg)
    (unscaled : decoded.options.window_scale = none)
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes net sp dp ce offers now mtu =
        ok (reply, next)) :
    next.incarnation.state = .Closed ∧ TcpEffect.StaysEmpty row next ∨
      Offered next (2 ^ 32 + seg.seq.val) (min (lawful.view row.recv_buffer.storage).length 65535) := by
  obtain ⟨ticked, handled, tick, rfl, ended, waits⟩ := ticks_first run
  rcases row_ticked lwE timed tick with closed | ⟨timed, kept⟩
  · obtain rfl := ended closed
    exact .inl ⟨closed, (row_ticked_empty tick :)⟩
  have answer := answer.kept kept
  have run := waits answer.state (by rw [TcpLayerHas.has_eq, answer.flags, arrive.ACK_eq]; rfl)
  rw [unscaled] at run
  rw [← kept.recv_buffer]
  exact .inr (answer_opens lawful answer timed.recv_ring run :)

end TcpLayerAnswerWindow
