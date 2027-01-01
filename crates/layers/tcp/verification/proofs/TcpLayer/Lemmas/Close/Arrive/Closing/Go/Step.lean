import TcpLayer.Effect.Arrive.OpenTimerStep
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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

section Row

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}


/-- **The row a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check leaves**
(RFC 9293 §3.10.7.4). On a CLOSE-WAIT, CLOSING or LAST-ACK row (`OpenEnv`, the peer's
FIN received), a segment without <RST> or <SYN>, with <ACK>, that the receive
test accepts (`rxVerd = .accept`) and whose ACK check answered `Go`: the row
`arrive_open_general_with` leaves is CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT, with the
generation, the ends, the clock, the reports, the deferred bit and the
negative advice of the row it ran on. -/
theorem close_go_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧
      c'.reports = c.reports ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- No PAWS rejection; acceptable, or the zero-window allowance.
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rcases hverd with h0 | ⟨-, hw0, hseq⟩
    · have hin : rxInWin c s = true := by
        cases h1 : rxInWin c s
        · simp [rxVerd, hrej, h1] at h0
        · rfl
      left
      rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
      exact hin
    · right
      exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, -, htail⟩ :=
    aogw_go_tail_keep iR iM eR eM c sg bytes sack sack_len ce _ c' c2
      hrun hr' hpass hsyn' hack' hgo
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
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
  have hdef2 := inRangeFacts.deferred_mask
  have hrecv2 := inRangeFacts.recv_kept
  have hnow2 := inRangeFacts.clock_kept
  have hends2 := inRangeFacts.ends_kept
  have hgen2 := inRangeFacts.generation_kept
  have hadv2 := inRangeFacts.negative_advice_kept
  have hfa := inRangeFacts.fin_transition
  -- The ACK check keeps the state, or takes CLOSING to TIME-WAIT; it keeps the reports.
  have hfa' : (c2.state = .CloseWait ∨ c2.state = .Closing ∨ c2.state = .LastAck ∨
      c2.state = .TimeWait) ∧ c2.reports = c.reports := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -, hrep, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h' | h'
      · exact ⟨Or.inl h', hrep⟩
      · exact ⟨Or.inr (Or.inl h'), hrep⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h')), hrep⟩
    · rcases hst with h' | h' | h'
      · obtain ⟨-, hs, -, hrep, -⟩ := (hfa.2 h).2.2.2 (by rw [h']; intro h0; cases h0)
          (by rw [h']; intro h0; cases h0) (by rw [h']; intro h0; cases h0)
        exact ⟨Or.inl (hs.trans h'), hrep⟩
      · obtain ⟨-, hs, -, -, hrep, -⟩ := (hfa.2 h).2.1 h'
        exact ⟨Or.inr (Or.inr (Or.inr hs)), hrep⟩
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  have hnc2 : c2.state ≠ .Closed := by
    rcases hfa'.1 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2]
    cases h2 : c2.state <;> first | rfl | exact absurd h2 hnc2
  -- `heard`, the Timestamps step and the ECN steps.
  have k25 : GoKeep c2 c5 := pre_text_keep iR iM eR eM (by rw [hrecv2]; exact env.next_lim)
    hc3 hc4a hc4b hc5a hc5b
  -- The text stage takes no text.
  obtain ⟨final, hrun6, k6⟩ := arrive_text_fin_keep iR iM eR eM c5 sg bytes
    (by rw [k25.state]; exact hfa'.1) (by rw [k25.recv, hrecv2]; exact hrfin)
    (by rw [k25.recv, hrecv2]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have hnc6 : c6.state ≠ .Closed := by rw [k6.state, k25.state]; exact hnc2
  obtain ⟨-, k7⟩ := htail hnc6
  have k : GoKeep c2 c' := (k25.trans k6).trans k7
  exact ⟨by rw [k.state]; exact hfa'.1, k.gen.trans hgen2, k.ends.trans hends2, k.now.trans hnow2,
    k.reports.trans hfa'.2, k.deferred.trans hdef2', k.advice.trans hadv2⟩

/-- **SND.UNA and the agreement after a CLOSE-WAIT, CLOSING or LAST-ACK arrival** past the ACK
check: the receive tail keeps the ACK stage's send state and agreement (`close_tail_any`), and
the ACK stage moves SND.UNA to the lifted SEG.ACK exactly when it acknowledges new data and keeps
the agreement (`arrive_ack_with_sync_total_detail_spec`). -/
theorem close_go_una_agreed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.agreed = c.agreed := by
  obtain ⟨-, -, -, -, -, -, -, -, t_send, t_agr, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_agreed := inRangeFacts.agreed_kept
  refine ⟨ack, hlift, ?_, t_agr.trans a_agreed⟩
  rw [show c'.send.una = c2.send.una from congrArg (·.una) t_send]
  exact a_una

#print axioms close_go_una_agreed

end Row

#print axioms close_go_row

/-! ## The processed decision and the host step -/

section Step

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- A LAST-ACK row has received the peer's FIN (`lastAck` names the peer's
FIN in the log; `rcv_sync` gives `recv.fin`). -/
theorem lastAck_recv_fin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .LastAck) :
    row.recv.fin = true := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨_, _, _, _, _, hpf, _⟩ := hm.rcv_sync hft hnss
  have hla : lastAck inc.agreed inc.proto = true := by
    have h := (hm.state_sync hft).2.2.1
    rw [hst] at h
    exact h
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    simp only [lastAck, Bool.and_eq_true] at hla
    exact hla.2
  rw [hpeer] at hpf
  exact hpf.symm

#print axioms lastAck_recv_fin


variable {M Bf Rn Rw Ow : Type}

/-- **The processed row of a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check**
(RFC 9293 §3.10.7.4, fifth to eighth checks). The selected row `c` is
CLOSE-WAIT (the peer's FIN taken, `hcwfin`), CLOSING or LAST-ACK (`OpenEnv`, the record's
last log `inc`); the segment,
decoded by `TcpEffect.takeGeneral` from `bytes`, carries <ACK> without <RST> or
<SYN>, the receive test accepts it (`hverd`), the processing action is
right for it (`hact`, the shared classifier's `ackStage`), it is not
discarded at ingress (`hingress`), and its ports and local address are the
pair's. `arrive_ack_with` answered `Go` and `arrive_open_general_with` left
`c'`. The decision `.process`, with no out-of-order positions queued (the
text stage takes no text), the CE mark of a segment in the window taken when
ECN is on (RFC 3168 section 6.1.5: the zero-window allowance takes none) and
the RTT sample `samp`, meets `RecvOk`; the host reads the record's log with the
arrival, the receive's own reactions (`hreact`) and the reactions `rs`
after them (`hstep`); and `c'` meets `ProcOut` given its `ProcRowOk`.

Named inputs, as for ESTABLISHED (`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`):
`hsamp` (the RTT sample is the echoed timestamp's), `hfresh` (the ACK
deadlines of the old log), the reactions and their RFC justifications
(`hreact`, `hrs`, `hstep`). `hoff` is the row's `ShiftOff` (`RowReads.shift_off`),
which settles the send shift of a crossed handshake whose options are not
settled yet (`crossing_settlement_options`). -/
theorem close_go_procOut {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcwfin : c.state = .CloseWait → c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the receive test accepts the segment, or it is outside the window
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    -- named inputs
    (samp : Option UInt32)
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) m optRtt none optCong
      emitCwndRed (inc.own.any Ev.isRebuilt))
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rs)
    -- the receive's RTT reaction is the run's own (`rttOf` at the lifted ACK)
    (ack : U64) (tv : U32) (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hrttEq : optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf (runsLaw laws) c sg.stamps ack tv) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
    let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .LastAck ∨ c'.state = .TimeWait) ∧
    (ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key cookieKey deviceMtu s' cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m rest inc' none) := by
  intro x es rest inc' l'
  obtain ⟨hseg, -, -, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := by rcases hst with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin : c.recv.fin = true := by
    rcases hst with h0 | h0 | h0
    · exact hcwfin h0
    · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hmatch0 h0
    · exact lastAck_recv_fin hmatch0 h0
  obtain ⟨hst', gen, ends, clk, hreports, defbit, adv⟩ :=
    close_go_row (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack
      (hverd.imp id fun hv => ⟨hv, zeroWindow_of_actionOk (config.receive_bytes (slotRecordId at_ c)) key
        (Or.inl env.phase) env.time_wait c.now.val bts
        arv _ _ _ (hact (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) hv hrst hsyn hack⟩) hgo hrun
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- `RecvOk` of the decision: the action is the classifier's; nothing is queued.
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go (config.receive_bytes (slotRecordId at_ c)) key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) [] samp (hact _ _ _) hrq hsamp
  -- The log step: the receive and its reactions, read by the host.
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hmatch0.state_sync hft).2.2.2
    rcases hst with h1 | h1 | h1 <;> rw [h1] at h0 <;> exact h0
  have hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x := by
    intro hcross hunset _
    exact TcpLayerTopDataGeneralGoAdvReact.crossing_settlement_options hRows hslot hft hnss
      hmatch0 (hmatch0.crossing_offers hft) (hoff hft hnss) hcross hunset
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hnss
    rw [hpf]; exact hrfin
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x :=
    TcpLayerPacedLog.challenge_process env.invalid_ack_sync env.clock_far rfl _ _
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible
    config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := none) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hcompat hla
    hnet hrecvx rfl hsyn hchallenge (fun _ h0 => by cases h0)
    (fun _ hnone => absurd hpeer (by
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => simp
      | some v => rw [hp] at hnone; cases hnone))
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  refine ⟨hrecvx, hst', fun hok est => ?_⟩
  have hnc : c'.state ≠ .Closed := by
    rcases hst' with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnl : c'.state ≠ .Listen := by
    rcases hst' with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- Karn's sample (RFC 6298 section 3): an ACK of new data past the timed segment's end
  have hverdL : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))) :=
    hverd.imp id fun hv => ⟨hv, zeroWindow_of_actionOk (config.receive_bytes (slotRecordId at_ c)) key
      (Or.inl env.phase) env.time_wait c.now.val bts
      arv _ _ _ (hact (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp) hv hrst hsyn hack⟩
  obtain ⟨ack', hlift', s_una, -⟩ :=
    close_go_una_agreed (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack hverdL hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (fun a => by
      rw [s_una] at a ⊢
      by_cases hh : c.send.una.val < ack.val
      · simp only [hh, ↓reduceIte]
      · simp only [hh, ↓reduceIte] at a
        exact absurd a (Nat.lt_irrefl _))
    hrttEq
  exact procOut_of_adv (taken := by rfl) (step := TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board) (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov))
    (x := x) (m := m) (optRtt := optRtt) (optUrg := none) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl (.of_no_syn hsyn) hfresh hrs
    hreads gen ends hnc hnl clk defbit adv
    (fun _ => by unfold rowPendingReports; rw [hreports]; exact ⟨rfl, rfl⟩)
    (fun _ h0 => by cases h0) hok est

#print axioms close_go_procOut

end Step

/-! ## The producer of `CloseGoStep` -/

section Producer

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopCloseArriveClosingGo (CloseGoStep)
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- What the Phase 2 Go machinery leaves named on an acceptable CLOSING or
LAST-ACK arrival past the ACK check, as on ESTABLISHED
(`TcpLayerTopDataGeneralGoAdvReact.goStep_adv`), the segment acceptable or
outside the window with the zero-window allowance: the receive's own
reactions with their RFC justifications (no reaction after them: `rs = []`),
and the processed row's `ProcRowOk` against the log they make. The decision's
RTT sample is the run's (`TcpLayerTopDataGeneralGoRttInputs.sampOf` at the
lifted ACK `ack` and the run's TSval `tv`), whose timestamp witness is
`TcpLayerTopDataGeneralGoRttInputs.open_ts_sample`. -/
def CloseGoInputs (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    (c.state = .Closing ∨ c.state = .LastAck) →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    -- the SACK arguments the run hands the ACK check (`runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    -- the ACK as the run lifts it and the run's TSval: the decision's RTT sample is the run's
    -- (`TcpLayerTopDataGeneralGoRttInputs.sampOf`, RFC 7323 section 4.1)
    ∀ (ack : U64) (tv : U32), seq.lift_seq c.send.una sg.ack = ok ack →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    ∃ (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
      (rr : List (Entry Msg)),
      let samp := TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rr
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rr
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      -- the receive's RTT reaction is the run's own (`rttOf`, the native sample link)
      optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf (runsLaw laws) c sg.stamps ack tv ∧
      -- the reactions after the receive's own (a fast retransmit's `lossSuffix`)
      (∀ e ∈ rr, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rr ∧
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rr → y = UInt32.ofNat c'.send.una.val)

variable {M Bf Rn Rw Ow : Type}

/-- **`ProcOut` of a CLOSE-WAIT, CLOSING or LAST-ACK arrival past the ACK check from the
receive's reactions and the processed row's `ProcRowOk`** (the conclusion of
`CloseGoInputs` at the lifted ACK `ack` and the run's TSval `tv`), through `close_go_procOut`.
The ACK deadlines of the old log (`hfresh`) come from the recoverable log
(`TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable`). A segment past the ACK check
is neither rejected by PAWS nor missing its TSopt, so the receive test accepted it or it is
outside the window with the processing action right for it (the zero-window allowance,
`zeroWindow_of_actionOk`). -/
theorem close_go_procOut_of_parts {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hoff : TcpLayerTopRowReads.ShiftOff c)
    (hslot : SlotSome mem s at_ c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcwfin : c.state = .CloseWait → c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute = none)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (optRtt : Option Nat) (optCong : Option CongestionVars) (emitCwndRed : Bool)
    (rr : List (Entry Msg))
    (hrttEq : optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf (runsLaw laws) c sg.stamps ack tv)
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rr → y = UInt32.ofNat c'.send.una.val)
    (hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        burstEs c.now.val optRtt none optCong emitCwndRed)
      rr)
    (hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
        (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)) m optRtt none optCong
      emitCwndRed (inc.own.any Ev.isRebuilt))
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s'
      (l ++ procEv (slotRecordId at_ c) inc.pair
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        advRest (slotRecordId at_ c)
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)).t optRtt none optCong emitCwndRed rr) at_ c'
      (procInc inc (Entry.received
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        (burstEs
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)).t
          optRtt none optCong emitCwndRed ++ rr))))
    (est : TcpLayerTopRowRecovery.RtoEst c'
      (procInc inc (Entry.received
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        (burstEs
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)).t
          optRtt none optCong emitCwndRed ++ rr)))) :
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key cookieKey deviceMtu s' cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  -- The decision's RTT sample is the run's; its timestamp witness is `open_ts_sample`
  -- (RFC 7323 section 4.1: the echoed timestamp, at an ACK of new data).
  have hseg : SegRel sg arv.segment :=
    (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep).1
  have hsamp := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  -- the ACK deadlines of the old log, from the recoverable log
  have hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r := by
    intro hrec
    have hmem : inc ∈ cs (slotRecordId at_ c) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hhost : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te →
        te ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      omega
    exact (TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
      hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data _ hmatch0.in_names)
      (hRows.listen_start_clean _ hmatch0.in_names)
      (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hhost hmatch0.in_names inc
        hmem)).2
  have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
    cases hv : rxVerd c arv.segment with
    | accept => exact Or.inl rfl
    | outsideWindow => exact Or.inr rfl
    | rejectSendAck => exact absurd hv hv1
    | dropMissingTs => exact absurd hv hv2
  obtain ⟨-, -, hout⟩ := close_go_procOut (s' := s') (m := m) hrel hR hRows hslot hst hcwfin hcs_nm
    hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnet hloc hdst hsrc
    (fun h => by simp [hret] at h) hv2 hrst hsyn hack hingress hact
    hgo hrun hverd (TcpLayerTopDataGeneralGoRttInputs.sampOf (runsLaw laws) c sg.stamps ack tv)
    (hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) []) hfresh hoff
    optRtt optCong emitCwndRed hreact rr hrs hloss hstep ack tv hlift hrttEq
  exact ⟨_, _, _, _, _, _, hout hok est⟩

#print axioms close_go_procOut_of_parts

/-- **The producer of `CloseGoStep`** from the named inputs (`CloseGoInputs`), through
`close_go_procOut_of_parts` at the ACK as the run lifts it and the run's TSval. -/
theorem closeGoStep_of_inputs (inputs : (CloseGoInputs cookieKey deviceMtu)) : (CloseGoStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hsackArg
  -- The ACK as the run lifts it, and the run's TSval.
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, hlift, -⟩ := ok_of_spec (lift_seq_spec c.send.una sg.ack
    (by have h1 := env.una_le_max; have h2 := env.max_lim; rw [limit] at h2; omega))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨optRtt, optCong, emitCwndRed, rs, hrttEq, hrs, hstep, hreact, hok, est, hloss⟩ :=
    inputs hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hnc hce hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed
      hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hsackArg ack tv hlift htv
  exact close_go_procOut_of_parts hrel hR hRowsP.rows
    (hRowsP.reads hslot (inc := inc) (by rw [hcs_nm]; simp)).shift_off hslot (Or.inr hst)
    (fun h0 => by rcases hst with h1 | h1 <;> rw [h1] at h0 <;> cases h0) hcs_nm hmatch0 env hnow
    hrecv hdec hsg hbts hrep hdisc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo
    hrun hlift htv optRtt optCong emitCwndRed rs hrttEq hrs hloss hstep hreact hok est

#print axioms closeGoStep_of_inputs

end Producer

end TcpLayerTopCloseArriveClosingGoStep
