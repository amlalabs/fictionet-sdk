import TcpLayer.Lemmas.Data.General.Go.Reply
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Text.Gate
import TcpLayer.Lemmas.Arrive.Text.Iw
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.RowRecoveryOfOpenTail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The receive tail of a processed open row (`TcpLayerTopOpenGoTail`)

An open row `c` (ESTABLISHED, FIN-WAIT-1/2, CLOSE-WAIT, CLOSING, LAST-ACK) whose
ACK stage (`arrive_ack_with`) answered `Go` with `c2`; the rest of
`arrive_open_general_with` (RFC 9293 section 3.10.7.4, sixth to eighth checks)
leaves `c'`. What the row records of `c'` read from that tail:

* `goVerdict_of`: a segment past the ACK check is acceptable or let through by
  the zero-window allowance (first check), from the classifier's verdict and
  `ActionOk` (`zeroWindow_of_actionOk`).
* `ack_go_facts`: `c2` has a sound cold mask and the old row's receive side; it
  keeps the state, or leaves FIN-WAIT-1 for FIN-WAIT-2 or CLOSING for TIME-WAIT
  (fifth check).
* `close_tail_facts`: on CLOSE-WAIT, CLOSING and LAST-ACK rows (the peer's FIN
  taken) the tail keeps the state and what the recovery record reads
  (`close_tail_any`).
* `OpenTailOut`, `openTailOut`, `open_tail_facts`: on ESTABLISHED and
  FIN-WAIT-1/2 rows, the pre-text steps, the text stage as `TailFrame` with the
  states `OpenTailState` allows and the retransmission timer kept or off in
  TIME-WAIT, and the final ACK owed / `owes`; from it, the recovery record
  across the tail (`rowRecovery_of_open_tail`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGo (tailOwes)
open TcpLayerTopRowRecovery (RowRecovery TailKeep)
open TcpLayerTopCloseArriveTextSpec (TailFrame OpenTailState OpenTextStep)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoTail

/-- **The receive tail of an ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2 row past the
ACK check**: the pre-text steps (`heard`, the Timestamps step, the ECN echo)
from `c2` to `c5`, the text stage `c5` to `c6` as one `OpenTextStep` (only
`TailFrame`'s fields change, into one of `OpenTailState`'s states with the
retransmission timer kept or off in TIME-WAIT, keeping the state and `recv.fin`
or taking the peer's FIN with the held runs emptied: `arrive_fin`), and the
final row `c'` (`owes`, and for a segment the zero-window allowance let through,
the ACK owed unless the pacing withholds it: `AnsweredOutside`). -/
def OpenTailOut {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c2 c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (ce : Bool) (s : Segment) :
    Prop :=
  ∃ (c3 c4 c5 c6 : conn.Conn B E),
    alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
    (rxInWin c s = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
    ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
    (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
    ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
    arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
    OpenTextStep c5 c6 ∧
    ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
     (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c'))

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A segment past the ACK check passes the first check** (RFC 9293 section
3.10.7.4, first check): the classifier's verdict is neither a PAWS rejection nor
a missing TSopt, so the receive test accepted it, or it is outside the window
and its processing (`ActionOk` for `.process`) is the zero-window allowance for
"valid ACKs, URGs, and RSTs" (`zeroWindow_of_actionOk`). -/
theorem goVerdict_of {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) {bts : Bytes} {arv : Arrival}
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp,
      ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c c.now.val bts arv .process ceHon q samp)) :
    GoVerdict c arv.segment := by
  cases hv : rxVerd c arv.segment with
  | accept => exact Or.inl hv
  | outsideWindow =>
    exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk rb key
      (Or.inl env.phase) env.time_wait c.now.val bts arv false [] none (hact false [] none)
      hv hrst hsyn hack⟩
  | rejectSendAck => exact absurd hv hverd.1
  | dropMissingTs => exact absurd hv hverd.2

#print axioms goVerdict_of

/-- **The row the ACK check leaves** (RFC 9293 section 3.10.7.4, fifth check):
when `arrive_ack_with` answers `Go` on an open row, the ACK was in range
(an out-of-range ACK answers `Drop`), so `arrive_ack_with_sync_total_spec`
gives a sound cold mask, the old receive side, the agreement, `last_send`,
the path MSS, ISS and SND.MAX, and the state kept, or
FIN-WAIT-1 left for FIN-WAIT-2 / CLOSING for TIME-WAIT on the ACK of our FIN
(LAST-ACK on that ACK answers `Drop`). -/
theorem ack_go_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ColdMaskSound c2 ∧ c2.recv = c.recv ∧ c2.recv_cold = c.recv_cold ∧
      c2.agreed = c.agreed ∧ c2.last_send = c.last_send ∧
      c2.send_cold.path_mss = c.send_cold.path_mss ∧ c2.send.iss = c.send.iss ∧
      c2.send.max = c.send.max ∧
      (c2.state = c.state ∨ (c.state = .FinWait1 ∧ c2.state = .FinWait2) ∨
        (c.state = .Closing ∧ c2.state = .TimeWait)) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin hrangeInside
  have hcms := inRangeFacts.cold_mask_sound
  have hiss := inRangeFacts.iss_kept
  have hmax := inRangeFacts.max_kept
  have hrecv := inRangeFacts.recv_kept
  have hagreed := inRangeFacts.agreed_kept
  have hlast := inRangeFacts.last_send_kept
  have hrcold := inRangeFacts.recv_cold_kept
  have hpath := inRangeFacts.path_mss_kept
  have transition := inRangeFacts.fin_transition
  refine ⟨hcms, hrecv, hrcold, hagreed, hlast, hpath, hiss, hmax, ?_⟩
  try dsimp only at transition
  cases fin : (match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false)
  · exact Or.inl (transition.1 fin).2.1
  · obtain ⟨wait, closing, last, other⟩ := transition.2 fin
    by_cases s1 : c.state = .FinWait1
    · exact Or.inr (Or.inl ⟨s1, (wait s1).2.1⟩)
    by_cases s2 : c.state = .Closing
    · exact Or.inr (Or.inr ⟨s2, (closing s2).2.1⟩)
    by_cases s3 : c.state = .LastAck
    · exact absurd (last s3).1 (by intro h; cases h)
    · exact Or.inl (other s1 s2 s3).2.1

#print axioms ack_go_facts

/-- The ACK stage keeps the connection's settings, and SND.NXT when it keeps SND.UNA
(`arrive_ack_with_sync_total_spec`). -/
theorem ack_go_settings_next (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.settings = c.settings ∧ (c2.send.una = c.send.una → c2.send.next = c.send.next) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin hrangeInside
  have huna := inRangeFacts.una_after
  have hnext := inRangeFacts.next_after
  have hset := inRangeFacts.settings_kept
  refine ⟨hset, fun same => ?_⟩
  rw [hnext]
  by_cases adv : c.send.una.val < ack.val
  · rw [huna] at same
    simp only [adv, ↓reduceIte] at same
    rw [same] at adv
    exact absurd adv (Nat.lt_irrefl _)
  · simp only [adv, ↓reduceIte]

/-- **The receive tail of a row that took the peer's FIN** (CLOSE-WAIT, CLOSING,
LAST-ACK; RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"):
`close_tail_any` gives the final row as the ACK stage's but for the timers,
keep-alive, Timestamps, ECN-echo and ACK-owed fields, in the ACK stage's state;
so the tail keeps what the recovery record reads, the SACK scoreboard and the
state, and the retransmission timer is kept or off in TIME-WAIT. -/
theorem close_tail_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ inc : TcpProtoSpec.HostForm.Inc Msg, RowRecovery c2 inc → RowRecovery c' inc) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) ∧
      (c'.state = .FinWait2 → c2.state = .FinWait2 ∧ c'.orphaned = c2.orphaned ∧
        c'.settings = c2.settings ∧ c'.timers.time_wait = c2.timers.time_wait ∧
        c'.tw_at_far = c2.tw_at_far) := by
  obtain ⟨-, h2st, hst', -, -, -, -, -, -, -, -, -, -, -, -, htm, -, hshape, -, hecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have keep : TailKeep c2 c' :=
    ⟨by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape],
      by rw [hshape], by rw [hshape], by rw [hshape], by rw [hecn], by rw [hecn], by rw [hshape]⟩
  have timer : c'.timers.retransmit = c2.timers.retransmit ∨
      (c'.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR) := by
    rcases htm with ⟨e, -⟩ | ⟨tw, far, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨hst'.trans tw, far⟩
  have four2 : HasFourTuple c2.state := by
    rcases h2st with e | e | e | e <;> rw [e] <;> trivial
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := by
    rw [hst']
    rcases h2st with e | e | e | e <;> rw [e] <;> exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
  have ⟨bitsIw, bitLim⟩ :
      TcpLayerTopArriveTextIw.iwBit c' = TcpLayerTopArriveTextIw.iwBit c2 ∧
      ((c2.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
        (c'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) := by
    obtain ⟨-, hpass⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_checks_any lwB lwE env hseg hsyn hverd
    have hfl : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    have noSynRecv : c2.incarnation.state ≠ .SynReceived := by
      change c2.state ≠ .SynReceived
      rcases h2st with e | e | e | e <;> rw [e] <;> intro h <;> cases h
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := hfl ▸ hrst
    have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := hfl ▸ hsyn
    have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := hfl ▸ hack
    refine ⟨TcpLayerTopArriveTextIw.go_tail_iw iR iM eR eM c c' c2 sg bytes sack sack_len ce _
      hrun hrst' hpass hsyn' hack' hgo noSynRecv st'.1, ?_⟩
    have e := TcpLayerTopArriveTextGate.go_tail_bit iR iM eR eM c c' c2 sg bytes sack sack_len ce _
      hrun hrst' hpass hsyn' hack' hgo noSynRecv
    intro hb
    change TcpLayerTopAckStageGate.limBit c' ≠ 0
    rw [e]; exact hb
  have len : c'.send_buffer.len = c2.send_buffer.len := by rw [hshape]
  have ntw2 (ntw : c'.state ≠ .TimeWait) : c2.state ≠ .TimeWait :=
    fun h2 => ntw (hst'.trans h2)
  refine ⟨keep, by rw [hshape], four2, fun inc h => h.of_tail_state
      (iwRow := fun h => h.of_same (fun _ => four2)
        (congrArg (·.iss) keep.send) (congrArg (·.una) keep.send)
        (congrArg (·.max) keep.send) (congrArg (·.fin) keep.send)
        len bitsIw (congrArg (·.iw_sent) keep.cold) (congrArg (·.cwnd) keep.cong)
        (congrArg (·.mss) keep.cong) (congrArg (·.recovery) keep.cong)
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) ntw2)
      (ltRow := fun h => h.of_same (fun _ => four2) (congrArg (·.limited_credit) keep.cold)
        (TcpLayerTopRowIwCount.LtLogKept.rfl _) ntw2)
      four2 hst' keep timer
      (fun o => o.of_tailKeep (fun _ => four2) (by rw [hst']) keep (by rw [hshape]) bitLim)
      (by rw [hshape]) (by rw [hshape]) (by rw [hshape]; rfl), st'.1,
    st'.2.1, st'.2.2, (fun ntw => ⟨?_, fun h2 => ntw (hst'.trans h2)⟩), ?_⟩
  rotate_right
  · intro waiting
    have wait2 := hst'.symm.trans waiting
    rcases h2st with h | h | h | h <;> rw [h] at wait2 <;> cases wait2
  rcases timer with e | ⟨tw, -⟩
  · exact e
  · exact absurd tw ntw

#print axioms close_tail_facts

/-- **`OpenTailOut` for an ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2 row past the
ACK check**, holding the peer's FIN beyond RCV.NXT (`KeptFin`) or not: the
pre-text steps and the final row from `open_tail_shape_any`, the text stage
one `OpenTextStep` (`TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame`:
text held out of order below a held FIN, taken in order short of it or up to
it with `arrive_fin` taking it, a bare FIN taken at RCV.NXT or offered to
`hold_fin` beyond it). -/
theorem openTailOut (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) :
    OpenTailOut iR iM eR eM c c2 c' sg bytes ce s := by
  obtain ⟨hcms2, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
  obtain ⟨-, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11, -, a13⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_any lwB lwE env.next_lo env.next_lim
      env.wnd_le hwf hruns hroom hle hedge hnot hseg hrst hsyn hack hverd hrfin hbytes hgo hrun
      h2st h2recv (fun _ => hcms2) (TcpLayerGoReplyOpen.go_ack_kept lwB lwE env hgo)
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [a6]; exact h2st
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM) (eR := eR)
      (eM := eM) (c2 := c2) (isAcc := rxInWin c s) (by rw [h2recv]; exact env.next_lim)
      a1 a2 a3 a4 a5
  have step := TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame iR iM eR eM lwB lwE hst5
    (h5sound hcms2) (by rw [a8]; exact hwf) (by rw [a9, a7, a8]; exact hruns)
    (by rw [a7]; exact hle) (by rw [a7]; exact hedge) hbytes a11
  exact ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, a11, step, a13⟩

#print axioms openTailOut

/-- **The recovery record across the receive tail of an ESTABLISHED /
FIN-WAIT-1 / FIN-WAIT-2 row** (`OpenTailOut`): the pre-text steps keep what
the record reads and the state (`pre_text_keep`) and the SACK scoreboard
(`pre_text_shape_any`); the text stage keeps them (`tailKeep_of_tailFrame`,
`TailFrame`) and moves the state only as `OpenTailState` allows
(`rowRecovery_of_open_tail`); the final row differs only in the ACK owed and
`owes`. -/
theorem open_tail_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (out : OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ inc : TcpProtoSpec.HostForm.Inc Msg, RowRecovery c2 inc → RowRecovery c' inc) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) ∧
      (c'.state = .FinWait2 → c2.state = .FinWait2 ∧ c'.orphaned = c2.orphaned ∧
        c'.settings = c2.settings ∧ c'.timers.time_wait = c2.timers.time_wait ∧
        c'.tw_at_far = c2.tw_at_far) := by
  obtain ⟨-, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  have g : TcpLayerTopCloseArriveClosingGoStep.GoKeep c2 c5 :=
    TcpLayerTopCloseArriveClosingGoStep.pre_text_keep iR iM eR eM hlim2 a1 a2 a3 a4 a5
  have preText := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
    (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5
  have shape := preText.1
  have k6 : TailKeep c5 c6 := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame step.frame
  have last : TailKeep c6 c' ∧ c'.sacked = c6.sacked ∧ c'.state = c6.state ∧
      c'.timers.retransmit = c6.timers.retransmit ∧ c'.orphaned = c6.orphaned ∧
      c'.settings = c6.settings ∧ c'.timers.time_wait = c6.timers.time_wait ∧
      c'.tw_at_far = c6.tw_at_far := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;>
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨lastKeep, lastSack, lastState, lastRto, lastOwner, lastSettings, lastTimeWait, lastAtFar⟩ := last
  have sack6 : c6.sacked = c5.sacked := by
    have f := step.frame
    unfold TailFrame at f
    rw [f]
  have sack5 : c5.sacked = c2.sacked := by rw [shape]
  have four2 : HasFourTuple c2.state := by
    rcases h2st with e | e | e <;> rw [e] <;> trivial
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := by
    rw [lastState]
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state step.state with e | e | e | e <;> rw [e]
    · rw [g.state]
      rcases h2st with e2 | e2 | e2 <;> rw [e2] <;> exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
    all_goals exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
  refine ⟨g.keep.trans (k6.trans lastKeep), lastSack.trans (sack6.trans sack5), four2, ?_, st'.1,
    st'.2.1, st'.2.2,
    (fun ntw => ⟨?_, fun h2 => by rcases h2st with e | e | e <;> rw [e] at h2 <;> cases h2⟩), ?_⟩
  rotate_right
  · intro waiting
    have waiting6 := lastState.symm.trans waiting
    have stay := step.state.finWait2_state waiting6
    have frame := step.frame
    unfold TailFrame at frame
    obtain ⟨timer6, atFar6⟩ := step.finWait2_timer waiting6
    have timer5 := preText.2.2.2.2.2.1
    exact ⟨g.state.symm.trans (stay.symm.trans waiting6),
      by rw [lastOwner, frame, shape], by rw [lastSettings, frame, shape],
      lastTimeWait.trans (timer6.trans timer5), by rw [lastAtFar, atFar6, shape]⟩
  rotate_left
  · have t5 : c5.timers.retransmit = c2.timers.retransmit := by
      rcases g.timer with e | ⟨tw, -⟩
      · exact e
      · rw [g.state] at tw
        rcases h2st with e | e | e <;> rw [e] at tw <;> cases tw
    rw [lastRto, ← t5]
    rcases step.timer with e | ⟨tw, -⟩
    · exact e
    · exact absurd (lastState.trans tw) ntw
  intro inc h2
  have four5 : HasFourTuple c5.state := by rw [g.state]; exact four2
  have bit5 := TcpLayerTopArriveTextGate.pre_text_bit iR iM eR eM a1 a2 a3 a4 a5
  have ns5 : c5.state ≠ .SynReceived := by
    rw [g.state]; rcases h2st with e | e | e <;> rw [e] <;> intro h <;> cases h
  have bit6 := TcpLayerTopArriveTextGate.arrive_text_bit iR iM eR eM c5 c6 sg bytes ns5 a6
  have ntw5 : c5.state ≠ .TimeWait → c2.state ≠ .TimeWait := fun _ => by
    rcases h2st with e | e | e <;> rw [e] <;> intro h <;> cases h
  have iw5 := TcpLayerTopArriveTextIw.pre_text_iw iR iM eR eM a1 a2 a3 a4 a5
  have r5 : RowRecovery c5 inc := h2.of_tail_state
    (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun _ => four2)
      (by rw [g.keep.send]) (by rw [g.keep.send]) (by rw [g.keep.send]) (by rw [g.keep.send])
      (by rw [shape]) iw5.1 (by rw [g.keep.cold]) (by rw [g.keep.cong]) (by rw [g.keep.cong])
      (by rw [g.keep.cong]) (TcpLayerTopRowIwCount.IwLogKept.rfl _) ntw5)
    (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun _ => four2)
      (by rw [g.keep.cold]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) ntw5)
    four2 g.state g.keep g.timer
    (fun o => o.of_tailKeep (fun _ => four2) (by rw [g.state]) g.keep (by rw [shape])
      (fun hb => by
        change TcpLayerTopAckStageGate.limBit c5 ≠ 0
        rw [bit5.1]; exact hb)) (by rw [shape]) (by rw [shape]) (by rw [shape]; rfl)
  have ns6 : c6.state ≠ .SynSent ∧ c5.state ≠ .SynSent := by
    have n5 : c5.state ≠ .SynSent := by
      rw [g.state]; rcases h2st with e | e | e <;> rw [e] <;> intro h <;> cases h
    refine ⟨?_, n5⟩
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state step.state with e | e | e | e <;> rw [e]
    · exact n5
    all_goals (intro h; cases h)
  have fg6 : TcpLayerTopRowRecovery.FastGate c5 inc → TcpLayerTopRowRecovery.FastGate c6 inc :=
    fun o => o.of_tailKeep (fun _ => four5) ⟨fun e => absurd e ns6.1, fun e => absurd e ns6.2⟩ k6
      (by have f := step.frame; unfold TailFrame at f; rw [f])
      (fun hb => by
        change TcpLayerTopAckStageGate.limBit c6 ≠ 0
        rw [bit6]; exact hb)
  have four6 : HasFourTuple c6.state := by
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state step.state with e | e | e | e <;> rw [e]
    · exact four5
    all_goals trivial
  have ntw6 : c6.state ≠ .TimeWait → c5.state ≠ .TimeWait := fun _ => by
    rw [g.state]; rcases h2st with e | e | e <;> rw [e] <;> intro h <;> cases h
  have iw6 := TcpLayerTopArriveTextIw.arrive_text_iw iR iM eR eM c5 c6 sg bytes ns5 a6 four6
  have r6 : RowRecovery c6 inc :=
    TcpLayerTopHandshakeSynRecvGoTail.rowRecovery_of_open_tail
      (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun _ => four5)
        (by rw [k6.send]) (by rw [k6.send]) (by rw [k6.send]) (by rw [k6.send])
        (by have f := step.frame; unfold TailFrame at f; rw [f]) iw6 (by rw [k6.cold])
        (by rw [k6.cong]) (by rw [k6.cong]) (by rw [k6.cong])
        (TcpLayerTopRowIwCount.IwLogKept.rfl _) ntw6)
      (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun _ => four5)
        (by rw [k6.cold]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) ntw6)
      lwB lwE env hgo g.state
      g.keep.send r5 four5 step.state k6 step.timer fg6 (by have f := step.frame; unfold TailFrame at f; rw [f])
      (by have f := step.frame; unfold TailFrame at f; rw [f])
      (by have f := step.frame; unfold TailFrame at f; rw [f]; rfl)
  exact r6.of_tail_state
    (iwRow := fun h => by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact h)
    (ltRow := fun h => by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact h)
    four6 lastState lastKeep (Or.inl lastRto)
    (fun o => o.of_tailKeep (fun _ => four6) (by rw [lastState]) lastKeep
      (by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e])
      (by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact id))
      (by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e])
      (by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e])
      (by rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> rfl)

#print axioms open_tail_facts

/-- The receive tail keeps the ECN state the ACK check left but `ece_owed` (the `<CWR>` and
CE steps, RFC 3168 section 6.1.3): in particular the reduction marker `reduced_until`. -/
theorem open_tail_ecn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (out : OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    c'.ecn = { c2.ecn with ece_owed := c'.ecn.ece_owed } := by
  obtain ⟨-, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  have e5 := (TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
    (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5).2.2.1
  have e6 : c6.ecn = c5.ecn := by
    have f := step.frame
    unfold TailFrame at f
    rw [f]
  have e' : c'.ecn = c6.ecn := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e]
  rw [e', e6]
  exact e5

#print axioms open_tail_ecn

end Tail

end TcpLayerTopOpenGoTail
