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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoLogFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoFlight
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoAckArmedOwed
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Row
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Bounds.SendSeqGo
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Sack.Newest.Fin
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Log.LastCallAppendNoUser
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralKeepsBinding
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld Part Obs RowBounds)
open TcpLayerTopCloseArriveClosingGoMatch (CloseGoKeep AckArmed)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoRest

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section FinRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`send_max_le_buf` and the FIN-position row of `slot_wf` for the processed
CLOSING or LAST-ACK row.** The ACK moves SND.UNA to SEG.ACK when it is new and
`advance_una_inner` drops the acknowledged octets from the send buffer; our
FIN, if sent, is the last octet (`hfin_flight`, `close_fin_flight`), so it is
still just past the buffer while SND.UNA has not passed it, and the buffer is
empty once SND.UNA has (RFC 9293 section 3.10.7.4: "If SND.UNA < SEG.ACK =<
SND.NXT, then, set SND.UNA <- SEG.ACK. Any segments on the retransmission queue
that are thereby entirely acknowledged are removed."). -/
theorem close_go_fin_rows (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧
            (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    (c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) ∧
    (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0))) ∧
    sendEnd c' ≤ sendEnd c ∧ c'.incarnation.isn = c.incarnation.isn := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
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
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have h2una := (hin2 hrangeInside).una_after
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrangeInside
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [hsend, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [hbuf]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]
      rw [hnoadv hadv]
  have h2isn := (hin2 hrangeInside).isn_kept
  refine ⟨?_, TcpLayerTopDataGeneralGoAckBounds.sendEnd_ack_le env.iss_le_una env.max_lim hsmb hfinpos
    hrange.2 k.iss k.fin huna' hlen', by rw [show c'.incarnation.isn = c2.incarnation.isn by rw [hshape]]; exact h2isn⟩
  have hiss' : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k.iss
  have hmax' : c'.send.max.val = c.send.max.val := congrArg UScalar.val k.max
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have hilu := env.iss_le_una
  have hulm := env.una_le_max
  have hamax := hrange.2
  unfold textStart at hsmb hfinpos hlen' ⊢
  rw [k.fin, huna', hlen', hiss', hmax']
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  cases hf : c.send.fin with
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, -⟩ := hfinpos at' hf
    obtain ⟨hl, hm1⟩ := hfin_flight at' hf
    have hp1' := hp1 hl
    dsimp only at hsmb ⊢
    refine ⟨by split_ifs <;> omega, fun b hb => ?_⟩
    cases hb
    constructor <;> intro <;> split_ifs at * <;> omega
  | None =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b hb => by cases hb⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    clear * - hsmb hulm hilu hamax
    by_cases h1 : c.send.una.val < ack.val <;> simp only [h1, ↓reduceIte] <;> omega
  | Queued =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b hb => by cases hb⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    clear * - hsmb hulm hilu hamax
    by_cases h1 : c.send.una.val < ack.val <;> simp only [h1, ↓reduceIte] <;> omega

#print axioms close_go_fin_rows

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`ack_timer_unacked` of the processed CLOSING or LAST-ACK row**: the row
keeps its receiving side, the ACK stage and the receive tail keep the
delayed-ACK timer while the row stays in CLOSING or LAST-ACK, and entering
TIME-WAIT, or re-entering it on a FIN, stops it. Any segment the ACK check takes. -/
theorem close_go_ack_timer_unacked (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    Fld.ack_timer_unacked.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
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
  have a_fa := inRangeFacts.fin_transition
  obtain ⟨step3, c3, r, hrun3, -, -, -, r_owed, -, -, -, r_ack, -, -, -, -, -, -, -, hfa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrangeInside env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  have c2_ack : c'.state ≠ .TimeWait → c2.timers.ack = c.timers.ack := by
    obtain ⟨hF, -, hC⟩ := hfa
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, e⟩ := hF hf
      rw [e]; exact fun _ => r_ack
    · rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' =>
          exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
        | _ => rw [hcf] at hf; cases hf
      · obtain ⟨-, tm, e, -⟩ := hC hf h
        refine fun hne => absurd ?_ hne
        rw [hstate, e]
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h
        cases hdrop
  have c2_tw : c'.state = .TimeWait → c2.timers.ack = seq.FAR := by
    intro htw
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, hs, -⟩ := a_fa.1 hf
      have h0 := k.to_tw htw
      rw [hstate, hs, h0] at htw
      cases htw
    · obtain ⟨-, -, -, -, -, -, -, -, hfar, -⟩ := (a_fa.2 hf).2.1 (k.to_tw htw)
      exact hfar
  dsimp only [Fld.holds]
  intro _ _ hne
  rw [k.recv]
  by_cases htw : c'.state = .TimeWait
  · -- in TIME-WAIT the delayed-ACK timer is off, kept or stopped by a FIN's re-entry
    have hfar : c'.timers.ack = seq.FAR := by
      rcases htm with ⟨-, h, -⟩ | ⟨-, -, h, -⟩
      · exact h.trans (c2_tw htw)
      · exact h
    exact absurd hfar hne
  · have hta : c'.timers.ack = c2.timers.ack := by
      rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
      · exact h
      · exact absurd (hstate.trans htw2) htw
    rw [hta, c2_ack htw] at hne
    exact hm.ack_timer_unacked hft hnss hne

#print axioms close_go_ack_timer_unacked

end FinRows

section SentBefore

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `sent_before` of the processed row -/

/-- Where our FIN sits for `TcpLayerTopDataGeneralGoAckBuf.finAt`: no FIN sent (at
`FAR`, with SND.MAX within the send buffer), sent at the buffer's end, or sent and
acknowledged with the buffer empty. -/
theorem close_finAt_cases {B E : Type} {c : conn.Conn B E}
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    (TcpLayerTopDataGeneralGoAckBuf.finAt c = seq.FAR.val ∧
        c.send.max.val ≤ textStart c + c.send_buffer.len.val) ∨
      TcpLayerTopDataGeneralGoAckBuf.finAt c = textStart c + c.send_buffer.len.val ∨
      c.send_buffer.len.val = 0 := by
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  revert hsmb hfinpos
  cases c.send.fin with
  | Sent at' =>
    intro _ hfinpos
    obtain ⟨hp, he⟩ := hfinpos at' rfl
    by_cases hw : c.send.una.val ≤ at'.val
    · exact Or.inr (Or.inl (hp hw))
    · exact Or.inr (Or.inr (he (by omega)))
  | None => intro hsmb _; exact Or.inl ⟨rfl, by simpa using hsmb⟩
  | Queued => intro hsmb _; exact Or.inl ⟨rfl, by simpa using hsmb⟩

#print axioms close_finAt_cases

/-- **The end of the send buffer after the ACK stage**: SND.UNA moves up to
`ack` (at most SND.MAX) and the text below it leaves the buffer's front, so
the buffer's end stays where it was while text is left. -/
theorem close_buf_end {B E : Type} {c c' : conn.Conn B E} {ack : U64}
    (huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hiss : c'.send.iss.val = c.send.iss.val)
    (hiu : c.send.iss.val ≤ c.send.una.val) (hack : ack.val ≤ c.send.max.val)
    (hmax_far : c.send.max.val < seq.FAR.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    textStart c' + c'.send_buffer.len.val ≤ textStart c + c.send_buffer.len.val ∨
      c'.send_buffer.len.val = 0 := by
  have hF := close_finAt_cases hsmb hfinpos
  generalize TcpLayerTopDataGeneralGoAckBuf.finAt c = F at hF hlen'
  have h0 : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have h1 : textStart c' = max c'.send.una.val (c'.send.iss.val + 1) := rfl
  rw [h1, huna', hlen', hiss]
  rw [h0] at hF ⊢
  by_cases hadv : c.send.una.val < ack.val
  · simp only [hadv, ↓reduceIte]
    omega
  · simp only [hadv, ↓reduceIte]
    omega

#print axioms close_buf_end

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`sent_before` of the processed CLOSING or LAST-ACK row**: the octets of
the send buffer at or past SND.UNA were sent exactly when they lie below
SND.MAX. The ACK stage moves SND.UNA up to SEG.ACK, at most SND.MAX, and drops
the acknowledged text from the front of the send buffer (RFC 9293 section
3.10.7.4, fifth check: "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
SEG.ACK"), keeping its end, ISS and SND.MAX; a received segment drops only
acknowledged history from the set of octets sent
(`TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range`), and the
reaction adds only `cwndReduced` events. A position half the sequence space
past the old SND.UNA was never sent
(`TcpLayerTopDataProcSnd.sentBefore_false_beyond_half`). `hsnd` is the
processed row's `snd_sync`, for the log's SND.UNA after the arrival; `htr`
the endpoint trace of the record's last log, for its send stream. -/
theorem close_go_sent_before (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, hak, hiss', hmax', huna', hlen', _⟩ := close_go_send_after lwB lwE env hst hrfin hseg
    hrst hsyn hack hverd hgo hrun
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have hi1 := congrArg UScalar.val hiss'
  have hm1 := congrArg UScalar.val hmax'
  have hfl := env.flight_le
  have hiu := env.iss_le_una
  have hum := env.una_le_max
  -- The new text start and the buffer's end: the end is kept while text is left.
  have hend := close_buf_end huna' hlen' hi1 hiu hak hmax_far hsmb hfinpos
  have hstart : textStart c ≤ textStart c' := by
    unfold textStart; rw [huna', hi1]; split <;> omega
  have hua : c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c.send.max.val := by
    have := hak
    rw [huna']; split <;> omega
  -- The send stream of the old log.
  have hissS := (hm.snd_sync hft hiss_max).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.events_ok with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hissS
    cases hissS
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hiss_max' : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact hiss_max
  obtain ⟨-, sUna, -⟩ := hsnd hft' hiss_max'
  rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes] at sUna
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hafter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    rw [← hp1]; exact sUna
  have hws0 := cwndOnly_proj hes
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws0
  have hts' : c'.send.una.val ≤ textStart c' := by unfold textStart; omega
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val env.snd_una hafter hua.1 (by omega) y
      (by omega) hhi2, hmax']
  by_cases old : y < c.send.una.val + 2147483648
  · have hend' : y < textStart c + c.send_buffer.len.val := by
      rcases hend with h | h
      · omega
      · omega
    exact hm.sent_before hft y (by omega) (Nat.lt_min.mpr ⟨hend', old⟩)
  · rw [TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream env.snd_una
      (by omega) (by omega), decide_eq_false (by omega)]

#print axioms close_go_sent_before

end SentBefore

section Assemble

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`RowMatchesInc` of the processed CLOSING or LAST-ACK row** against the
record's new last log, for any segment the ACK check takes (acceptable, or outside the
window with the zero-window allowance; `hacc`: the log's verdict is the row's), with or without
a FIN. The fields come from
`TcpLayerTopCloseArriveClosingGoMatch` (`close_go_log_fields`,
`close_go_recv_fields`, `close_go_state_fields`, `close_go_send_fields`,
`close_go_ack_allowance`, `snd_sync` by `close_go_snd_sync` when ISS <
SND.UNA or SND.UNA = ISS stays, and `close_go_snd_sync_syn` when the ACK of our SYN
advances SND.UNA), this module (`crossing_offers` and
`sent_before` by `close_go_sent_before` from the endpoint trace `htr`) and the
named inputs: the Snd.Wind.Shift in force (`hshift`), the old row's facts
`close_go_state_fields` and
`close_go_send_fields` take (`hiss_max`, `hsmb`, `hfinpos`, `hfin_flight`:
`close_fin_flight`), no keep-alive owed in TIME-WAIT (`hkao`), and the fields
of `CloseGoOpenFields`. -/
theorem close_go_rowMatchesInc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsyn_una : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hawaits : awaitsAt nm (toHostLog (l ++ r)) = awaitsAt nm (toHostLog l))
    (named : CloseGoOpenFields deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (cubic : Fld.cubic_sync.holds deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e) :
    RowMatchesInc deviceMtu lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have lf := close_go_log_fields (r := r) (m := m) lwB lwE env hm hst hrfin hsyn_una hseg hrst hsyn hack
    hverd hxa hact hacc hgo hrun hes
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized htr.2.2.2.2.1 hm.not_ended env.phase)
  obtain ⟨rf1, rf2, rf3, rf4, rf5⟩ := close_go_recv_fields (l' := l ++ r) (nm' := nm) (m := m)
    lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hnxt hq hle
  have hsnd : Fld.snd_sync.holds deviceMtu lwB lwE (l ++ r) nm c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
        (Or.inl hsa) hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv : c.send.una.val < c'.send.una.val
      · exact go_snd_sync_syn lwB lwE env hm hft hui hiss_max hshift hseg hsyn hack hxa hact hgo
          (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg
            hrst hsyn hack hverd hgo hrun).1
          hes hadv
      · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
          (Or.inr (UScalar.eq_of_val_eq (by have := k.una_ge; omega)))
          hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
  obtain ⟨sf1, sf2, sf3⟩ := close_go_state_fields (l' := l ++ r) (nm' := nm) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hes hq hsnd hiss_max
    hfin_flight hkao
  obtain ⟨wf1, wf2⟩ := close_go_send_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hiss_max hsmb hfinpos
  have aa := close_go_ack_allowance (l' := l ++ r) (nm' := nm) (m := m) lwB lwE env hm hst hrfin
    hseg hrst hsyn hack hverd hact hgo hrun hes
  have co := close_go_crossing_offers (l' := l ++ r) (nm' := nm) (m := m) lwB lwE k hm hst
    hno_syn hes
  have sb := close_go_sent_before lwB lwE htr env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
    hes hiss_max hsmb hfinpos hsnd
  have hb : HasFourTuple c.state → TcpLayerTopFrame.RowBounds c :=
    fun _ => ⟨env.iss_le_una, env.una_le_max, env.flight_le⟩
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  obtain ⟨-, -, -, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  have e_cu : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
      c'.recv_cold.consumed = c.recv_cold.consumed := by rw [k.recv_cold]; exact ⟨rfl, rfl⟩
  have e_cf : c'.recv_cold.early_fin = c.recv_cold.early_fin := by rw [k.recv_cold]
  have e_cl : c'.recv_cold.early_last = c.recv_cold.early_last := by rw [k.recv_cold]
  have e_cia : c'.recv_cold.invalid_ack_at = c.recv_cold.invalid_ack_at := by rw [k.recv_cold]
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    obtain ⟨-, -, -, -, -, t_retrans, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
        hack hverd hgo hrun
    rw [t_retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
  have hbind := TcpLayerOuter.open_general_keeps_binding hrun
  have hrow : ∀ p, p ∉ closeGoChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hProbeAt, hbind.1, k.ends, k.now, k.opened, k.agreed, k.iss, k.max,
          k.fin, k.recv, k.recv_buffer, k.early, e_cu, e_cf, e_cl, e_cia, k.nagle, k.settings,
          k.user_timeout_ms, k.keep_alive_ms, k.tos, k.hop_limit, k.repair, k.idle, k.orphaned,
          Nat.le_refl, and_self]
  have hlog : ∀ o ∈ closeGoKept, o.Kept deviceMtu nm l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [closeGoKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
    · dsimp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
      apply settingsReads_append_noSettings
      intro e member
      rcases List.mem_cons.mp member with rfl | reaction
      · rfl
      · rcases hes e reaction with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          rfl
    · intro rb' k'
      change TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed
          (procInc inc (Entry.received x m :: es)).proto =
        TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb' deviceMtu k') inc.agreed inc.proto
      rw [hproto]
      exact TcpLayerTopInv.invalidAckAt_append_process_nonReceived _ _ _ _ x hact
        (fun e he y h => by obtain ⟨t, rfl⟩ := hws e he; cases h)
  refine TcpLayerTopFrame.rowMatchesInc_frame hm hb closeGoChanged hrow closeGoKept hlog ?_
  frame_rest
  case passive_binding_sync =>
    -- the arrival keeps the row's binding, and neither it nor its reactions open or close
    -- the record
    have hlistens : listens (procInc inc (Entry.received x m :: es)).log = listens inc.log := by
      unfold listens
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
        TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser]
      intro e member t call same
      subst same
      rcases List.mem_cons.mp member with arrival | reaction
      · cases arrival
      · rcases hes _ reaction with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    show (listens (procInc inc (Entry.received x m :: es)).log = true → ∃ p, c'.listener_port = some p ∧
        awaitsAt nm (toHostLog (l ++ r)) = some ⟨boundToAddr c'.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens (procInc inc (Entry.received x m :: es)).log = false → c'.listener_port = none)
    rw [hawaits, hlistens, hbind.1, hbind.2]
    exact hm.passive_binding_sync
  case early_last_newest =>
    -- the peer's FIN is consumed: the arrival names no newest octet
    refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
    have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    obtain ⟨rs1, hrs1, -, hrfd, -⟩ := hm.rcv_sync hft hnss
    rw [env.rcv] at hrs1
    obtain rfl := Option.some.inj hrs1
    have hfinAt := TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone htr.events_ok env.rcv
      (hrfd.trans hrfin)
    have hy' : newestOctet inc.agreed (inc.proto ++ [.received x] ++ proj es) y = true := by
      rw [← hproto]; exact hy
    rw [TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _
        (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl),
      TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x env.rcv hfinAt env.peer_syn
        (by rw [hnxt, env.rcv_next]; rfl)] at hy'
    cases hy'
  case release_orphaned =>
    -- the arrival and its reactions hold no user call
    intro hrel
    have hsame : releasedIn (procInc inc (Entry.received x m :: es)).log = releasedIn inc.log := by
      simp only [TcpLayerLogReleased.releasedIn_eq_lastCall]
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries,
        TcpLayerTopDataGeneralGoAdvCong.lastCall_append_noUser]
      intro e member t call same
      subst same
      rcases List.mem_cons.mp member with arrival | reaction
      · cases arrival
      · rcases hes _ reaction with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    rw [show releasedIn (TcpLayerTopFrame.Inc.appendOwn inc
        (List.map Ev.entry (Entry.received x m :: es))).log = releasedIn inc.log from hsame] at hrel
    exact k.orphaned ▸ hm.release_orphaned hrel
  case orphan_release =>
    intro _ _ hasFin released
    have notTw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> exact conn.State.noConfusion
    rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
    exact (hm.orphan_release hft notTw (k.fin ▸ hasFin) (k.orphaned ▸ released)).append
      (congrArg (·.fin_timeout_ms) k.settings)
  case probe_at_sync =>
    have hft' : HasFourTuple c'.state := by
      rcases k.state with h | h | h | h <;> rw [h] <;> trivial
    have hntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    show ProbeAtSync c' inc.agreed (procInc inc (Entry.received x m :: es)).proto
    rw [hproto]
    refine probeAt_after_rx hm.probe_at_sync hft hntw hProbeAt k.una_ge (by rw [k.max]) ?_ ?_ hws ?_
    · rcases k.state with h | h | h | h <;> rw [h] <;> exact nofun
    · intro hs
      rcases k.state with h | h | h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;> cases hs
    · intro he
      have hs1 := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
      change (sndState inc.agreed (procInc inc (Entry.received x m :: es)).proto).una = _ at hs1
      rw [hproto, (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es)
        hws).1, ← TcpLayerTopDataUserHelpers.sndState_snoc, he] at hs1
      rw [hs1, env.snd_una]
  case not_ended => exact lf.not_ended
  case not_awaiting_rst => exact lf.not_awaiting_rst
  case not_pending_abort => exact lf.not_pending_abort
  case no_abort_call => exact lf.no_abort_call
  case no_owed_rst => exact lf.no_owed_rst
  case no_pending_obl => exact named.no_pending_obl
  case pair_eq => exact lf.pair_eq
  case phase_eq => exact lf.phase_eq
  case listening_eq => exact lf.listening_eq
  case listen_sync => exact lf.listen_sync
  case syn_sent_syns => exact lf.syn_sent_syns
  case syn_recv_passive => exact lf.syn_recv_passive
  case syn_recv_reopened => exact lf.syn_recv_reopened
  case syn_recv_reopen_log =>
    exact TcpLayerTopFrame.Fld.off_holds _ (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl)
  case syn_recv_not_resumed => exact lf.syn_recv_not_resumed
  case syn_recv_listen_carried => exact lf.syn_recv_listen_carried
  case agreed_scaling_sync => exact lf.agreed_scaling_sync
  case agreed_sack_sync => exact lf.agreed_sack_sync
  case repair_sack_sync => exact lf.repair_sack_sync
  case live_sync => exact lf.live_sync
  case state_sync => exact sf1
  case fin_called_iff => exact lf.fin_called_iff
  case fin_in_closing => exact lf.fin_in_closing
  case fin_sent_iff => exact lf.fin_sent_iff
  case snd_sync => exact hsnd
  case unsent_syn_no_syns => exact lf.unsent_syn_no_syns
  case rcv_sync => exact rf1
  case rx_ack_window_sync => exact lf.rx_ack_window_sync
  case rx_urgent_sync => exact lf.rx_urgent_sync
  case agreed_sync => exact lf.agreed_sync
  case our_syns_ws => exact lf.our_syns_ws
  case ts_sync => exact named.ts_sync
  case settings_sync => exact lf.settings_sync
  case cong_sync => exact named.cong_sync
  case cubic_sync => exact cubic
  case ecn_sync => exact named.ecn_sync
  case owed_sync => exact named.owed_sync
  case receive_mss_ok => exact lf.receive_mss_ok
  case device_mss_sync => exact lf.device_mss_sync
  case v6_device => exact lf.v6_device
  case smss_le_send_mss =>
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hm.smss_le_send_mss (fun _ => hft) k.agreed k.mss
  case path_room => exact lf.path_room
  case syn_unacked_no_text => exact lf.syn_unacked_no_text
  case early_fin_below_edge => exact lf.early_fin_below_edge
  case syn_unacked_fin_sent => exact lf.syn_unacked_fin_sent
  case syn_unacked_syn_acks => exact lf.syn_unacked_syn_acks
  case syn_ack_ts_stamps => exact lf.syn_ack_ts_stamps
  case syn_sent_edge => exact lf.syn_sent_edge
  case syn_ack_ts_offer => exact lf.syn_ack_ts_offer
  case unacked_rx_le =>
    -- after the peer's FIN the receive tail keeps RCV.NXT and the right edge; the reaction
    -- events are no arrivals
    have hnss' : c'.state ≠ .SynSent := by
      rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hwnd := env.wnd_le
    have hnx : c'.recv.next = c.recv.next := by rw [k.recv]
    have hed : c'.recv.edge = c.recv.edge := by rw [k.recv]
    show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (procInc inc (Entry.received x m :: es)).proto
    refine unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
      (fun _ => ⟨rfl, Nat.le_of_eq (by rw [hnx]), Nat.le_of_eq (by rw [hed])⟩) x (proj es) hproto
      (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
      (fun _ => by
        rw [hnx, hed]
        have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
        omega)
    intro hft' _
    obtain ⟨rs', h1, h2, -⟩ := rf1 hft' hnss'
    rw [hproto] at h1
    exact ⟨rs', h1, h2⟩
  case syn_ack_peer_sync => exact lf.syn_ack_peer_sync
  case ecn_setup_syn_ack => exact lf.ecn_setup_syn_ack
  case urgent_sync => exact named.urgent_sync
  case alive_sync => exact named.alive_sync
  case ack_allowance_sync => exact aa
  case ack_owed_read => exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc inc x m es hes
  case ack_timer_unacked =>
    exact close_go_ack_timer_unacked (l' := l ++ r) (nm' := nm) (x := x) (m := m) (es := es) lwB lwE
      env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
  case syn_probe_unanswered => exact named.syn_probe_unanswered
  case tw_una_max => exact sf2
  case tw_retransmit_clear => exact sf3
  case retrans_sync => exact named.retrans_sync
  case rto_sync => exact named.rto_sync
  case retrans_timer_ge_lastSend => exact named.retrans_timer_ge_lastSend
  case last_send_rto => exact named.last_send_rto
  case karn_sync => exact named.karn_sync
  case sent_before => exact sb
  case written_eq => exact wf1
  case send_buf_bytes => exact wf2
  case recv_buf_bytes => exact rf2
  case recv_early_bytes => exact rf3
  case early_above_next => exact rf4
  case kept_fin_backed => exact rf5
  case rx_urgent_floor => exact lf.rx_urgent_floor
  case crossing_offers => exact co
  case syn_recv_crossing_offer =>
    exact Fld.off_holds .syn_recv_crossing_offer
      (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl)
  case stream_closed =>
    show StreamClosed deviceMtu (network inc.pair) inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    have hntw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    exact hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hntw)
      hscRx hscEs
  case ka_owed_rxs_due =>
    exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact hes named.alive_sync
  case invalid_ack_sync =>
    intro _ rb k
    change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
        (procInc inc (Entry.received x m :: es)).proto with
      | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t
    rw [hproto, TcpLayerTopInv.invalidAckAt_append_process_nonReceived _ _ _ _ _ hact
      (fun e he x' hx' => by
        obtain ⟨t0, ht0⟩ := hws e he
        rw [ht0] at hx'; cases hx'),
      show c'.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at from e_cia]
    exact hm.invalid_ack_sync hft rb k

#print axioms close_go_rowMatchesInc

end Assemble

section ProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralProcRow (ProcRowOk)

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`ProcRowOk` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row** (a segment the
receive test accepts or one outside the window with the zero-window allowance, with or
without a FIN, the ACK moving the row to TIME-WAIT or not) against the record's new
last log `procInc inc (.received x m :: es)` and the call log `l ++ r`, whose
events after `l` name only this record (`hr_names`). From
`close_go_row_clauses`, `close_go_timer_clauses` (with
`closing_time_wait_exact` for the 2 MSL timer against the new log),
`close_go_ack_armed_owed` and `ack_armed_react` for the ACK deadlines,
`close_go_slot_rows`, `close_go_window`, `close_go_fin_rows` and
`close_go_rowMatchesInc`, with the old row's facts read off `RowsInv` and the
endpoint trace (`close_fin_flight`,
`TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot`, `snd_shift_of_slot`).
No keep-alive is owed on the row (`heard` clears it with the idle state on;
with it off it is off, `idle_deadlines_exact`); data outstanding has the row
ready to send (`owes`, as in CLOSING and LAST-ACK our FIN is queued or sent).
In CLOSE-WAIT our FIN is not queued (`closeWait_fin_of_match`), so the clauses
that read `owes` take `closeWait_go_ready` (an earlier ready row stays ready,
unsent text and a segment outside the window raise `owes`), `DueInv`'s
`owed_conn_replies` for an acceptable segment (it owes no new reply,
`ended_and_owed_snoc_process_open`), and `hcw_rto` for the retransmission
timer;
with no endpoint obligation pending (`no_pending_obl`) no report need be
pulled. The timer clauses derive the RTO range after the ACK of our SYN.
The old row's reads (`hreads`) give its running delayed-ACK timer an ACK owed
(`close_finAck_of_reads`). Snd.Wind.Shift in force while SND.UNA = ISS is the
row's by the settled crossing options (`close_shift_of_settled`), and
`sent_before` comes from the record's endpoint trace. Named inputs: the fields
of `CloseGoOpenFields`. -/
theorem close_go_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l r : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hxt : x.t = c.now.val)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hclk : s.clock.val ≤ s'.clock.val)
    (_hr_names : ∀ n ∈ names (toHostLog r), n = slotRecordId at_ c)
    -- the retransmission timer of a CLOSE-WAIT row with data outstanding
    -- (`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed` with `close_go_old_rto`)
    (hcw_rto : c.state = .CloseWait → c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock)
    -- the retransmission timer of the processed row with data outstanding (RFC 6298 5.1;
    -- `TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`)
    (hretx : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen)
    -- named inputs
    (hreads : TcpLayerTopRowReads.RowReads deviceMtu c inc)
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l))
    (named : CloseGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (cubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ r) at_ c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any (bufLaw laws) (runsLaw laws) env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst hsyn hack hverd
    hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hncl : c.state ≠ .Closed := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId; rw [k.generation]
  -- the old row's facts
  have w_rr := (hRows.slot_wf at_ c hslot).recv_ring
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_ec := (hRows.slot_wf at_ c hslot).early_rows
  have w_er := (hRows.slot_wf at_ c hslot).early_runs
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, hle, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, hfinpos, o_er2, -, -, -, -, o_gen⟩ := w_four hft
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6 hlast hmatch0 hsa
        env.una_le_max
    · exact close_shift hR hlast hmatch0 hst hreads.shift_off
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  obtain ⟨t_rto, t_persist, t_pw, t_tw, t_two, t_ut, t_idle, t_ide, t_wake, t_ftw, t_kam, t_utm,
    t_iff, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, t_ps⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows hNB hslot hcs_nm hmatch0 env
      hst hrfin hseg hrst hsyn hack hverd hgo hrun hclk
  -- no keep-alive owed: `heard` clears it with the idle state on, and it is off with it off
  have hkao0 : c'.keep_alive_owed = .No := by
    obtain ⟨-, -, -, a_now, -, -, a_os, -, a_send, -, a_idle, a_kam, a_utm, -, a_on, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst
        hrfin hseg hrst hsyn hack hverd hgo hrun
    cases hid : c2.idle with
    | Off => exact (t_ide.2.2.1 (by rw [a_idle, hid])).2.2
    | On =>
      refine (a_on hid (by rw [← a_kam]; exact t_kam) (by rw [← a_utm]; exact t_utm) ?_ ?_ ?_).1
      · intro hb
        rw [← a_kam, ← a_utm] at hb
        have h0 := t_iff.mpr hb
        rw [a_idle, hid] at h0
        cases h0
      · rw [← a_send]
        have := k.una_ge
        have hi := congrArg UScalar.val k.iss
        have := env.iss_le_una
        omega
      · rw [← a_os, ← a_now]; exact t_os
  have hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No := fun _ => hkao0
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases hst with h | h | h
    · intro at' hs
      exact absurd hs
        (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h hrfin at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inl h)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inl h))
  obtain ⟨⟨f_smb, f_fp⟩, f_end, f_isn⟩ := close_go_fin_rows (bufLaw laws) (runsLaw laws) env hst hrfin
    (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst
    hsyn hack hverd hgo hrun hsmb hfinpos hfin_flight
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  have hM := close_go_rowMatchesInc (r := r) (m := m) (hawaits := hawaits) (bufLaw laws) (runsLaw laws) htr env hmatch0 hst
    hrfin ((hRows.syn_una_iss_sync at_ c hslot hft).2) hseg hrst hsyn hack hverd hxa hact hacc hgo hrun hes hnxt hq
    hle hiss_max hsmb hfinpos hfin_flight hkao hshift named cubic hscRx hscEs
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hncl' : c'.state ≠ .Closed := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have rc :=
    TcpLayerTopCloseArriveClosingGoRow.close_go_row_clauses
      (inc' := procInc inc (Entry.received x m :: es)) (s' := s') hRows hNB hslot hmatch0 env hst
      hrfin hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_un, g_nm, g_mw, g_rv, g_rb, g_tx, g_cw, g_sb⟩ :=
    close_go_slot_rows hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  -- the ACK deadlines
  have hactive : ActiveRowInc deviceMtu mem laws s cs l at_ c inc := ⟨hslot, hncl, hlast, hmatch0⟩
  have hold : AckArmed c inc.agreed inc.proto l (slotRecordId at_ c) s.clock.val :=
    fun idx rx h1 h2 h3 => hDue.ack_deadline_armed at_ c inc idx rx hactive h1 h2 h3
  have harm := close_go_ack_armed_owed (x := x) (l' := l) (clock' := s'.clock.val)
    (bufLaw laws) (runsLaw laws) env hmatch0 hst hrfin hseg hrst hsyn hack hverd hgo hrun
    (fun _ h => h) hclk hold (close_finAck_of_reads hreads hst hrfin)
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hreact := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react (row := c')
    (clock := s'.clock.val) (l0 := l) (l' := l ++ r) (nm := slotRecordId at_ c) (inc := inc)
    (x := x) (m := m) hes (fun e he => List.mem_append_left _ he) (by rw [hp0]; exact harm)
  -- TIME-WAIT
  have hws := cwndOnly_proj hes
  -- CLOSE-WAIT: `owes` is not forced (our FIN is not queued)
  have hcw_ready : c.state = .CloseWait →
      (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
      (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
      (rxInWin c arv.segment = false → c'.owes = true) := fun hcw => by
    obtain ⟨-, -, hr, hu, hout, -⟩ :=
      TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready (bufLaw laws) (runsLaw laws) env hcw
        hrfin hseg hrst hsyn hack hverd hgo hrun
    exact ⟨hr, hu, hout⟩
  have h_rto : c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    intro hlt
    by_cases hcw : c.state = .CloseWait
    · exact hcw_rto hcw hlt
    · exact Or.inl (Or.inl (rc.owes_of_ne_closeWait hcw))
  have h_ocr : TcpProtoSpec.owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto ≠ [] → RowReadyOrDeferred c' := by
    by_cases hcw : c.state = .CloseWait
    · intro hne
      obtain ⟨hr, -, hout⟩ := hcw_ready hcw
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; unfold rowPhase; rw [hcw]
      rcases hverd with hv | ⟨hv, -⟩
      · have owedBefore : owedReplies inc.agreed inc.proto ≠ [] := by
          have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
          obtain ⟨-, -, -, howed⟩ :=
            TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
              hact (hacc.trans hv) hph hmatch0.not_ended
          rwa [hagrI, proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws,
            howed] at hne
        rcases hDue.owed_conn_replies at_ c inc hactive owedBefore with ready | held
        · exact hr ready
        · exact absurd held.state_eq (by rw [hcw]; nofun)
      · exact Or.inl (hout (rxInWin_of_outside hv))
    · exact rc.owed_conn_replies hcw
  refine
    { cold_mask_sound := rc.cold_mask_sound
      live_no_reset := rc.live_no_reset
      live_no_close_report := rc.live_no_close_report
      est_fin_none := rc.est_fin_none
      est_recv_fin := fun h => by rcases k.state with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      rx_shift_eq := rc.rx_shift_eq
      retrans_limits_wf := rc.retrans_limits_wf
      next_rtt_default := rc.next_rtt_default
      syn_una_iss_sync := fun four => ?_
      ts_offset_sync := rc.ts_offset_sync
      receive_shift_sync := rc.receive_shift_sync
      pre_sync_clean := rc.pre_sync_clean
      send_max_le_buf := fun _ => f_smb
      slot_wf := ⟨by rw [k.recv_buffer]; exact w_rr, g_sr,
        by rw [k.recv_buffer]; exact w_rc, g_sc, by rw [k.early]; exact w_ec,
        g_kc, g_sb, by rw [k.early, k.recv, k.recv_buffer]; exact w_er,
        g_ad, g_ch, t_kam, t_utm,
        by rw [k.settings]; exact (hRows.slot_wf at_ c hslot).keep_alive_intvl_ms_ok,
        by rw [k.settings]; exact (hRows.slot_wf at_ c hslot).keep_alive_probes_ok,
        t_iff,
        fun h => absurd h hncl',
        fun h => absurd h hnl', fun _ => ⟨by rw [k.iss]; exact o_ci,
          by have := k.una_ge; have hi := congrArg UScalar.val k.iss; omega,
          g_un, g_nm, by rw [k.max]; exact o_ml,
          ⟨by
            have := k.una_ge; have hx := congrArg UScalar.val k.max
            have hfr : finRoom c'.send.fin = finRoom c.send.fin := by rw [k.fin]
            have := o_fl.1
            omega, by
            have := o_fl.2
            rw [isnRoom_congr f_isn]
            omega⟩,
          close_go_window hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun,
          g_mw, by rw [k.agreed]; exact o_ss,
          by rw [k.agreed]; exact o_rs, by rw [k.recv]; exact o_cirs, by rw [k.recv]; exact o_in,
          by rw [k.recv]; exact hle, by rw [k.recv]; exact o_ew, by rw [k.recv, k.agreed]; exact o_es,
          by rw [k.recv]; exact o_el, g_rv, g_rb, t_rlo, t_rhi, t_kaf,
          t_us, t_os, t_lh, g_tx, g_cw, f_fp,
          by rw [k.recv, k.recv_buffer]; exact o_er2, t_ps, by rw [hrid]; exact hM,
          by rw [k.generation]; exact o_gen⟩,
        (close_go_flight (bufLaw laws) (runsLaw laws) env hst hrfin hseg hrst hsyn hack hverd
          hgo hrun).slot⟩
      rto_floor := t_rto
      persist_floor := t_persist
      persist_at_una := t_pw
      time_wait_exact := fun htw => ?_
      time_wait_only := t_two
      user_timeout_valid := t_ut
      idle_positive_and_eligible := t_idle
      idle_deadlines_exact := ⟨t_ide.1, t_ide.2.1, t_ide.2.2.1, t_ide.2.2.2, KaOwedDue.of_no hkao0⟩
      rtt_min_floor := rc.rtt_min_floor
      timers_wake_eq := t_wake
      owed_conn_replies := fun owed => Or.inl (h_ocr owed)
      active_open_syn_due := fun state next => Or.inl (rc.active_open_syn_due state next)
      ack_deadline_armed := by rw [hrid]; exact hreact
      unacked_rto_armed := fun t0 ht0 => ?_
      unacked_retransmit_armed := hretx
      zwp_armed := fun b peer buffered => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          exact ⟨fun same => Or.inl (Or.inl (hu (by rw [same]; omega))),
            fun hlt => h_rto (Nat.lt_of_lt_of_le hlt g_nm)⟩
        · obtain ⟨persist, retransmit⟩ := rc.zwp_armed hcw b peer buffered
          exact ⟨fun same => (persist same).imp id
              (fun armed => armed.imp id (fun near => Or.inr (Or.inl near))),
            fun hlt => (retransmit hlt).imp id (fun h => h.imp id Or.inl)⟩
      fin_queued_progress := rc.fin_queued_progress
      fin_queued_ready := fun q u e _ => rc.fin_queued_ready q u e
      unsent_progress := fun four nss buffered same => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          refine Or.inl (Or.inl (hu ?_))
          have e : c'.send.una.val = c'.send.max.val := by rw [same]
          have := g_nm
          omega
        · exact rc.unsent_progress hcw four nss buffered same
      pending_reset_tracked := rc.pending_reset_tracked
      pending_report_pullable := fun h => absurd named.no_pending_obl h
      from_tw_clear := t_ftw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases k.state with h0 | h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }
  · by_cases htw : c'.state = .TimeWait
    · refine ⟨fun h => (by rw [htw] at h; rcases h with h | h <;> cases h), fun hui => ?_⟩
      exfalso
      have hum := (hM.tw_una_max htw)
      have hm1 := congrArg UScalar.val k.max
      have hi1 := congrArg UScalar.val k.iss
      have hu1 := congrArg UScalar.val hui
      have hu2 := congrArg UScalar.val hum
      omega
    · exact rc.syn_una_iss_sync htw four
  · obtain ⟨htw0, hfar0⟩ := t_tw htw
    have hpost : timeWait inc.agreed (inc.proto ++ [.received x] ++ proj es) = true := by
      have h0 := (hM.state_sync hft').1
      rw [proto_procInc, htw] at h0
      exact h0
    rw [← hxt] at htw0 hfar0
    have e := TcpLayerTopCloseArriveClosingGoTimers.closing_time_wait_exact inc.agreed inc.proto
      (proj es) x c' env.time_wait hws hpost htw0 hfar0
    rw [proto_procInc]
    exact e
  · suffices hlt : c'.send.una.val < c'.send.max.val from ⟨hlt, h_rto hlt⟩
    have hiss' : c'.send.iss.val < c'.send.max.val := by rw [k.iss, k.max]; exact hiss_max
    obtain ⟨-, s_una, s_nxt, -⟩ := hM.snd_sync hft' hiss'
    have hne : (sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto).una ≠
        (sndState (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto).nxt := by
      intro he
      simp [TcpProtoSpec.earliestOutstanding, he] at ht0
    rw [s_una, s_nxt] at hne
    have hle' := k.una_le
    by_contra hlt
    apply hne
    have heq : c'.send.una.val = c'.send.max.val := by omega
    rw [heq]

#print axioms close_go_procRowOk

end ProcRow
end TcpLayerTopCloseArriveClosingGoRest
