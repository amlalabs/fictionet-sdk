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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Cookie.Tag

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

section Cover

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The rest of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoRest`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Eighth check, CLOSING and LAST-ACK: "Remain in the ... state."

The facts about the old row `c` that the processed row's proofs
(`TcpLayerTopCloseArriveClosingGoMatch`) take, and fields of `RowMatchesInc`
for the processed row `c'` against the new last log
`procInc inc (.received x m :: es)`:

* `close_fin_flight` (now `TcpLayerTopDataGeneralGoTakesText.close_fin_flight`): on a CLOSING, LAST-ACK or FIN-WAIT-1 row our sent FIN is not yet
  acknowledged and SND.MAX is just past it (`hfin_flight` of
  `close_go_state_fields`), from `RowsInv` and the endpoint trace of the
  record's last log (`TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position`).
* `close_hcover`: a segment that needs an acknowledgment none of our later
  segments gives has its ACK owed on the old row (`hcover` of
  `close_go_ack_armed`), from the old row's ACK deadline clause and the row
  fact `hfinAck`: once the peer's FIN is taken, a running delayed-ACK timer
  has its ACK owed (taking the FIN owes an ACK at once, and every write that
  clears the ACK owed also stops the timer).
* `close_go_ack_armed_owed`: `close_go_ack_armed` with `hcover` so discharged.
* `close_go_crossing_offers`: `crossing_offers` of `c'`: a received segment
  without SYN keeps our and the peer's SYNs and the crossing, keeps the
  acknowledgment of our SYN, and only settles the crossing options.
-/

/-! ## The ACK owed across CLOSING -> TIME-WAIT -/

/-- **A segment owed an acknowledgment has its ACK owed on the old row**, given
that a running delayed-ACK timer has its ACK owed (`hfinAck`). The old row's
ACK deadline clause covers the segment by the ACK owed, or by the delayed-ACK
timer. -/
theorem close_hcover {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {l : List (CallsEv Msg)} {nm clock : Nat}
    (hold : AckArmed c a p l nm clock)
    (hfinAck : c.timers.ack ≠ seq.FAR → c.ack_owed = true) :
    ∀ idx rx, p[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck a (p.take idx) rx = true →
      (∀ k tx, idx < k → p[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx a (p.take idx) rx tx = false) →
      c.ack_owed = true := by
  intro idx rx hrx hneed hnone
  obtain ⟨-, -, -, h⟩ := hold idx rx hrx hneed hnone
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h
  · exact hfinAck h

#print axioms close_hcover

/-- **A CLOSING or LAST-ACK row with a running delayed-ACK timer owes the ACK**,
read off the row reads (`TcpLayerTopRowReads.RowReads.fin_ack_owed`): the
peer's FIN is taken in these states. This is `hfinAck` of `close_hcover`. -/
theorem close_finAck_of_reads {c : conn.Conn B E} {inc : Inc Msg}
    (hreads : TcpLayerTopRowReads.RowReads deviceMtu c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true) :
    c.timers.ack ≠ seq.FAR → c.ack_owed = true :=
  hreads.fin_ack_owed (by rcases hst with h | h | h <;> rw [h] <;> trivial)
    (by rcases hst with h | h | h <;> rw [h] <;> exact nofun) hrfin

#print axioms close_finAck_of_reads

end Cover

section Fields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `crossing_offers` -/

private theorem quiet_cwnd (t : Nat) : TcpProtoSpec.Progress.Quiet (.cwndReduced t) := ⟨rfl, rfl⟩

/-- `cwndReduced` events leave the peer's SYNs as they were. -/
theorem peerSyns_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    peerSyns (p ++ ws) = peerSyns p :=
  TcpLayerTopDataGeneralGoAdvRow.cwnd_list peerSyns
    (fun q t => TcpProtoSpec.Progress.peerSyns_quiet (quiet_cwnd t) q) p ws hws

/-- `cwndReduced` events leave the crossing options' settlement as it was. -/
theorem crossingOptionsSettled_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    crossingOptionsSettled (p ++ ws) = crossingOptionsSettled p :=
  TcpLayerTopDataGeneralGoAdvRow.cwnd_list crossingOptionsSettled
    (fun q t => by
      unfold crossingOptionsSettled
      rw [TcpProtoSpec.Progress.crossingAckSeen_quiet (quiet_cwnd t) q,
        TcpProtoSpec.Progress.ourSyns_quiet (quiet_cwnd t) q,
        TcpProtoSpec.Progress.peerSyns_quiet (quiet_cwnd t) q]) p ws hws

/-- `probe_at_sync` after an arrival and its `cwndReduced` reactions, for a row whose recorded
probe the arrival kept (`arrive_ack_with_go_probe_at`) and whose SND.UNA did not fall: SND.UNA
moved past the probe (`probeAt_advance`), or it stayed and so did the specification's SND.UNA
(`hsame`), which keeps the latch over the arrival and the reactions (`probeAt_same`). -/
theorem probeAt_after_rx {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {a : Agreed}
    {p ws : List Event} {x : Rx}
    (h : ProbeAtSync row a p) (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row.send.una.val ≤ row'.send.una.val) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hws : CwndOnly ws)
    (hsame : row'.send.una = row.send.una →
      (sndState a (p ++ [.received x])).una = (sndState a p).una)
    (hdiff : row.send.una.val < row'.send.una.val →
      (sndState a (p ++ [.received x])).una ≠ (sndState a p).una) :
    ProbeAtSync row' a (p ++ [.received x] ++ ws) := by
  have hcw : probeLatched a (p ++ [.received x] ++ ws) = probeLatched a (p ++ [.received x]) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (probeLatched a)
      (fun q t => probeLatched_snoc_of a q _ (fun _ h0 => by cases h0) (fun _ h0 => by cases h0)
        (fun _ _ h0 => by cases h0)) _ ws hws
  by_cases hadv : row.send.una.val < row'.send.una.val
  · exact TcpLayerTopFrame.probeAt_advance h hft hntw hpa hadv hst hpre
      (hcw.trans (probeLatched_snoc_received_false a p x (hdiff hadv)))
  · have he : row'.send.una = row.send.una := UScalar.eq_of_val_eq (by omega)
    exact TcpLayerTopFrame.probeAt_same h hft hntw hpa he hmax hst hpre
      (hcw.trans (probeLatched_snoc_received_iff a p x (hsame he)))

/-- A received segment without SYN settles the crossing options at most. -/
theorem crossingOptionsSettled_mono_rx (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false)
    (h : crossingOptionsSettled p = true) :
    crossingOptionsSettled (p ++ [.received x]) = true := by
  obtain ⟨-, hpss, -, hos, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  unfold crossingOptionsSettled at h ⊢
  rw [hos, hpss]
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx p x) id

/-- **`crossing_offers` of the processed CLOSING or LAST-ACK row.** -/
theorem close_go_crossing_offers (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {sg : arrive.Seg}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {s : Segment}
    (k : CloseGoKeep c c' sg s) (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hno_syn : x.seg.header.flags.syn = false) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.crossing_offers.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hws := cwndOnly_proj hes
  have hag : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  obtain ⟨hps, hpss, hcs, hos, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  dsimp only [Fld.holds]
  rw [hag, proto_procInc]
  intro _ hest hcross hset
  have hest0 : established inc.agreed inc.proto = false := by
    cases h0 : established inc.agreed inc.proto with
    | false => rfl
    | true =>
      exfalso
      unfold established at h0 hest
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws, hps] at hest
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
      rw [h1, TcpLayerTopCloseArriveClosingGoMatch.synAcked_snoc_rx _ _ _ h2] at hest
      cases hest
  have hcross0 : crossingSyns inc.proto = true := by
    rw [TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcs] at hcross
    exact hcross
  have hset0 : crossingOptionsSettled inc.proto = false := by
    rw [crossingOptionsSettled_cwnd _ _ hws] at hset
    cases h0 : crossingOptionsSettled inc.proto with
    | false => rfl
    | true => rw [crossingOptionsSettled_mono_rx inc.agreed _ x hno_syn h0] at hset; cases hset
  rw [TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hos, peerSyns_cwnd _ _ hws, hpss,
    k.agreed]
  exact hm.crossing_offers hft hest0 hcross0 hset0

#print axioms close_go_crossing_offers

end Fields

section SentBefore

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The send side of the processed CLOSING or LAST-ACK row after the ACK stage
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`):
the lifted SEG.ACK `ack` is at most SND.MAX; ISS and SND.MAX are kept; SND.UNA
moves up to `ack` when it advances, and the text below it leaves the front of
the send buffer. -/
theorem close_go_send_after (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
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
    ∃ ack : U64, ack.val ≤ c.send.max.val ∧ c'.send.iss = c.send.iss ∧
      c'.send.max = c.send.max ∧
      c'.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) ∧
      c'.send_buffer.len.val =
        (if c.send.una.val < ack.val then
          c.send_buffer.len.val -
            min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
              c.send_buffer.len.val
        else c.send_buffer.len.val) ∧ seq.lift_seq c.send.una sg.ack = ok ack := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', lifted, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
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
  have inRangeFacts := hin2 hrangeInside
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrangeInside
  refine ⟨ack, hrange.2, by rw [hsend]; exact h2iss, by rw [hsend]; exact h2max,
    by rw [hsend, h2una]; split <;> rfl, ?_, lifted⟩
  rw [hbuf]
  by_cases hadv : c.send.una.val < ack.val
  · have h := (hadvbuf hadv).1
    simp only [hadv, ↓reduceIte]
    cases hf : c.send.fin <;>
      simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
  · simp only [hadv, ↓reduceIte]
    rw [hnoadv hadv]

#print axioms close_go_send_after

end SentBefore

section Assemble

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The match of the processed row -/

open TcpLayerTopCloseArriveClosingGoMatch in
/-- A receive records at most one congestion state while it keeps a CUBIC
epoch. A record of a nondecreasing window preserves the preceding bound. -/
theorem cubic_bounds_close_reaction (a : Agreed) (base es : List (Entry Msg))
    (old new : CongestionVars) (before : congestionNow base = some old)
    (after : congestionNow (base ++ es) = some new) (window : old.cwnd ≤ new.cwnd)
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : (es.filter Entry.isCongestion).length ≤ 1) :
    cubicCaBounds a (base ++ es) = cubicCaBounds a base := by
  have noRestart {e : Entry Msg} (react : ReactEntry e) :
      ∀ t c, e ≠ .idleRestart t c := by
    rcases react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact fun _ _ => nofun
  have quiet {e : Entry Msg} (react : ReactEntry e) :
      (∀ x m, e ≠ .received x m) ∧ (∀ t, e ≠ .timerExpired t) := by
    rcases react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ _ => nofun, fun _ => nofun⟩
  have keepLog (prior tail : List (Entry Msg))
      (kind : ∀ e ∈ tail, ReactEntry e) (absent : tail.filter Entry.isCongestion = []) :
      congestionNow (prior ++ tail) = congestionNow prior ∧
        cubicCaBounds a (prior ++ tail) = cubicCaBounds a prior := by
    have noRecord (e : Entry Msg) (member : e ∈ tail) : ∀ t c, e ≠ .congestion t c := by
      intro t c equal
      subst e
      have found : (Entry.congestion t c : Entry Msg) ∈ tail.filter Entry.isCongestion :=
        List.mem_filter.mpr ⟨member, rfl⟩
      rw [absent] at found
      cases found
    exact ⟨TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong prior tail noRecord
      (fun e member => noRestart (kind e member)),
      TcpLayerTopCubicSync.cubicCaBounds_append_quiet a prior tail (fun e member =>
        ⟨(quiet (kind e member)).1, noRecord e member, (quiet (kind e member)).2⟩)⟩
  induction es generalizing base with
  | nil => rw [List.append_nil]
  | cons e es ih =>
    have tailKind : ∀ e ∈ es, ReactEntry e :=
      fun entry member => reactions entry (List.mem_cons_of_mem _ member)
    have kind := reactions e List.mem_cons_self
    rw [show base ++ e :: es = (base ++ [e]) ++ es by simp] at after ⊢
    by_cases record : e.isCongestion = true
    · obtain ⟨t, cv, rfl⟩ : ∃ t cv, e = .congestion t cv := by
        cases e <;> simp [Entry.isCongestion] at record
        exact ⟨_, _, rfl⟩
      have noFurther : es.filter Entry.isCongestion = [] := by
        simp only [List.filter_cons, Entry.isCongestion, ↓reduceIte, List.length_cons] at single
        exact List.length_eq_zero_iff.mp (by omega)
      obtain ⟨congestionRead, bounds⟩ := keepLog (base ++ [.congestion t cv]) es tailKind noFurther
      rw [congestionRead, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion] at after
      obtain rfl := Option.some.inj after
      rw [bounds]
      exact TcpLayerTopCubicSync.cubicCaBounds_snoc_congestion_ge _ _ _ _ _ before window
    · have noRecord : ∀ t c, e ≠ .congestion t c := fun t c eq => record (by rw [eq]; rfl)
      have previous : congestionNow (base ++ [e]) = some old := by
        rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ noRecord (noRestart kind)]
        exact before
      have limit : (es.filter Entry.isCongestion).length ≤ 1 := by
        simpa only [List.filter_cons, record, Bool.false_eq_true, ↓reduceIte] using single
      rw [ih (base ++ [e]) previous after tailKind limit]
      exact TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ e (quiet kind).1 noRecord (quiet kind).2

theorem close_go_received_sender (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (fin : c.recv.fin = true) (issued : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (seg : SegRel sg arv.segment)
    (rst : arv.segment.header.flags.rst = false) (syn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (reactions : ∀ e ∈ es, ReactEntry e)
    (four' : HasFourTuple c'.state) (newIssMax : c'.send.iss.val < c'.send.max.val)
    (keepIss : c'.send.iss = c.send.iss) (unaGe : c.send.una.val ≤ c'.send.una.val) :
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have newIssued : c'.send.iss.val < c'.send.una.val := by
    rw [keepIss]
    exact issued.trans_le unaGe
  have snd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync
    (l' := l') (nm' := nm') (m := m) lwB lwE env matched state fin (Or.inl issued) shift
      seg rst syn ackFlag verdict arrival process go run reactions four' newIssMax
  have sameSnd := TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reactions
  have unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val := by
    have read := snd.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at read
    exact read
  have synAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have read := snd.2.2.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, decide_eq_true newIssued] at read
    exact read
  have synRx : x.seg.header.flags.syn = false := by
    change x.arrival.segment.header.flags.syn = false
    rw [arrival]
    exact syn
  have establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true := by
    obtain ⟨peer, _⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x synRx
    unfold established
    rw [peer, env.peer_syn, synAcked]
    rfl
  exact ⟨unaRx, establishedRx⟩

/-- The fields of `RowMatchesInc` of the processed CLOSING or LAST-ACK row that
`close_go_rowMatchesInc` takes as named inputs, each named by its `Fld`. -/
structure CloseGoOpenFields (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  no_pending_obl : Fld.no_pending_obl.holds deviceMtu lwB lwE l nm row inc
  ts_sync : Fld.ts_sync.holds deviceMtu lwB lwE l nm row inc
  cong_sync : Fld.cong_sync.holds deviceMtu lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds deviceMtu lwB lwE l nm row inc
  owed_sync : Fld.owed_sync.holds deviceMtu lwB lwE l nm row inc
  urgent_sync : Fld.urgent_sync.holds deviceMtu lwB lwE l nm row inc
  alive_sync : Fld.alive_sync.holds deviceMtu lwB lwE l nm row inc
  syn_probe_unanswered : Fld.syn_probe_unanswered.holds deviceMtu lwB lwE l nm row inc
  retrans_sync : Fld.retrans_sync.holds deviceMtu lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds deviceMtu lwB lwE l nm row inc
  retrans_timer_ge_lastSend : Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l nm row inc
  last_send_rto : Fld.last_send_rto.holds deviceMtu lwB lwE l nm row inc
  karn_sync : Fld.karn_sync.holds deviceMtu lwB lwE l nm row inc

/-- The row parts a CLOSING or LAST-ACK ACK arrival may change (`close_go_rowMatchesInc`):
every part but those `CloseGoKeep` keeps. -/
def closeGoChanged : List TcpLayerTopFrame.Part :=
  [.state, .bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext, .sendWindow, .sendWl, .sendMaxWindow, .sendBuffer, .recvColdTs, .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed, .retransState, .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .lastHeard, .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .crossing, .resend, .recvColdInvalidAck]

/-- The groups of log observers a CLOSING or LAST-ACK ACK arrival keeps: the record
names and the bytes sent (an arrival and its reactions send nothing). -/
def closeGoKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent, .settingsRead]

end Assemble

section ProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `ProcRowOk` of the processed row -/

variable {M Bf Rn Rw Ow : Type}

/-- **The rows of `slot_wf` the ACK stage keeps** for the processed CLOSING or
LAST-ACK row: the send buffer and its capacity, the SACK table's capacity, the
delayed-ACK delay, the challenge count, SND.UNA =< SND.NXT =< SND.MAX, the
largest peer window, the RTT estimator, the cached checksum and segment
length, the congestion variables and the SACK scoreboard, from the ACK stage
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`)
and the receive tail (`TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`). -/
theorem close_go_slot_rows {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c')) :
    RingWf (bufLaw laws) c'.send_buffer ∧
    config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
    c'.ack_delay_ms.val ≤ 200 ∧
    c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
    c'.send.una.val ≤ c'.send.next.val ∧
    c'.send.next.val ≤ c'.send.max.val ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    TxChecksumAndMtuOk c' ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have w_sc := (hRows.slot_wf at_ c hslot).send_storage
  have w_kc := (hRows.slot_wf at_ c hslot).sacked_rows
  have w_ad := (hRows.slot_wf at_ c hslot).ack_delay_le
  have w_ch := (hRows.slot_wf at_ c hslot).challenge_le
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, o_un, o_nm, -, -, -, -, -, -, -, -, -, -, -, -, o_rv, -, -, -, -, -, -, -, o_tx,
    -, -, -, -, -, -, -, -⟩ := w_four hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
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
  have inRangeFacts := hin2 hrangeInside
  have a_cong := inRangeFacts.congestion_wf
  have a_rb := inRangeFacts.rtt_bounded
  have a_rcfg := inRangeFacts.rtt_config_kept
  have a_ring := inRangeFacts.send_ring
  have a_slen := inRangeFacts.send_storage_length
  have a_sack := inRangeFacts.sacked_runs
  have a_klen := inRangeFacts.sack_storage_length
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_next := inRangeFacts.next_after
  have a_mw := inRangeFacts.max_window_after
  have a_ends := inRangeFacts.ends_kept
  have a_sum := inRangeFacts.tx_base_sum_kept
  have a_len := inRangeFacts.tx_max_len_kept
  have a_ad := inRangeFacts.ack_delay_kept
  have a_ch := inRangeFacts.challenge_kept
  have a_settings := inRangeFacts.settings_kept
  have e_sb : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have e_sk : c'.sacked = c2.sacked := by rw [hshape]
  have e_ad : c'.ack_delay_ms = c2.ack_delay_ms := by rw [hshape]
  have e_ch : c'.challenge = c2.challenge := by rw [hshape]
  have e_set : c'.settings = c2.settings := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  have e_rcfg : c'.rtt_config = c2.rtt_config := by rw [hshape]
  have e_rtt : c'.rtt = c2.rtt := by rw [hshape]
  have e_cong : c'.congestion = c2.congestion := by rw [hshape]
  have e_cc : c'.cc = c2.cc := by rw [hshape]
  have e_ends : c'.ends = c2.ends := by rw [hshape]
  have e_sum : c'.tx_base_sum = c2.tx_base_sum := by rw [hshape]
  have e_len : c'.tx_max_len = c2.tx_max_len := by rw [hshape]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by norm_num
  refine ⟨by rw [e_sb]; exact a_ring, by rw [e_sb, a_slen]; exact w_sc,
    by rw [e_sk, a_klen]; exact w_kc, by rw [e_ad, a_ad]; exact w_ad,
    by rw [e_ch, e_set, a_ch, a_settings]; exact w_ch, ?_, ?_,
    by rw [e_send, a_mw]; exact max_le env.max_window_le hprod,
    by rw [e_rcfg, a_rcfg]; exact o_rv, by rw [e_rtt]; exact a_rb,
    by unfold TxChecksumAndMtuOk; rw [e_ends, e_sum, e_len, a_ends, a_sum, a_len]; exact o_tx,
    by rw [e_cong, e_cc]; exact a_cong,
    by show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked (c'.send.una.val + 1) c'.send.max.val
       rw [e_sk, e_send]; exact a_sack⟩
  · rw [e_send, a_una, a_next]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact le_refl _
      · simp only [h2, ↓reduceIte]
        have h3 : ¬ c.send.next.val < ack.val := h2
        omega
    · simp only [h1, ↓reduceIte]; exact o_un
  · rw [e_send, a_next, a_max]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact hrange.2
      · simp only [h2, ↓reduceIte]; exact o_nm
    · simp only [h1, ↓reduceIte]; exact o_nm

#print axioms close_go_slot_rows

/-- **The send window row of `slot_wf` for the processed CLOSING or LAST-ACK
row**: the ACK stage takes SND.WND from the segment (at most 65535 scaled by at
most 14), keeps it, or shrinks it by the octets the ACK covers (RFC 9293
section 3.10.7.4, fifth check: "If SND.UNA =< SEG.ACK =< SND.NXT, the send
window should be updated"). -/
theorem close_go_window {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c')) :
    c'.send.window.val ≤ 1073741824 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have o_wn := ((hRows.slot_wf at_ c hslot).connected hft).send_window_limit
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, -, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  obtain ⟨hw1, hw2, -, -⟩ := hwinp hrangeInside
  have hsend : c'.send = c2.send := by rw [hshape]
  rw [hsend]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073741824 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ ≤ 1073741824 := by norm_num
  by_cases hle : c.send.una.val ≤ ack.val
  · obtain ⟨pos, -, hT, hF⟩ := hw1 hle
    by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · rw [(hT (Or.inl hs)).1]; exact hprod
    · cases hcb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
          (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) with
      | true => rw [(hT (Or.inr hcb)).1]; exact hprod
      | false =>
        rw [(hF hs hcb).1]
        split_ifs <;> omega
  · rw [(hw2 (by omega)).1]; exact o_wn

#print axioms close_go_window

/-- `snd_shift_now` on a CLOSING or LAST-ACK row: the log is synchronized, so
it has our SYN and the peer's. -/
theorem close_shift {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hlast : (cs nm).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; rcases hst with h | h | h <;> simp only [rowPhase, h]
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  exact TcpLayerTopSndShift.snd_shift_now hR hlast hm hft hnss
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hm.not_ended hph)
    (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hoff

#print axioms close_shift

/-- **The old CLOSE-WAIT, CLOSING or LAST-ACK row with data outstanding** is ready,
has its retransmission timer running or the clock past the RTO (`DueInv.unacked_rto_armed`):
the log's earliest outstanding octet is SND.UNA (`snd_sync`, SND.MAX past ISS by
`iss_lt_max_of_slot`, the flight below 2^32). The `hold` premise of
`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed`. -/
theorem close_go_old_rto {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) :
    c.send.una.val < c.send.max.val →
      RowReadyOrDeferred c ∨ c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c s.clock := by
  intro hlt
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hncl : c.state ≠ .Closed := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  obtain ⟨n_iss, n_una, n_nxt, -⟩ := hmatch0.snd_sync hft hiss_max
  have hne : (UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val) = true :=
    TcpLayerTopDataGeneralGoAdvRow.ofNat32_bne hlt (by have := env.flight_le; omega)
  have heo : TcpProtoSpec.earliestOutstanding inc.agreed inc.proto =
      some (UInt32.ofNat c.send.una.val) := by
    show (if (sndState inc.agreed inc.proto).iss.isSome &&
        (sndState inc.agreed inc.proto).una != (sndState inc.agreed inc.proto).nxt
      then some (sndState inc.agreed inc.proto).una else none) = _
    rw [n_iss, n_una, n_nxt, hne]
    rfl
  exact (hDue.unacked_rto_armed at_ c inc _ ⟨hslot, hncl, hlast, hmatch0⟩ heo).2

#print axioms close_go_old_rto

end ProcRow
end TcpLayerTopCloseArriveClosingGoRest
