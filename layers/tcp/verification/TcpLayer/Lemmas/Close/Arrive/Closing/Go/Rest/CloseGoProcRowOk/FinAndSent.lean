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

end TcpLayerTopCloseArriveClosingGoRest
