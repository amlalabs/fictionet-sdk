import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Reset.ProbePutOff
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # The row and its log after the layer below puts a segment off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowDeferredPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

private theorem prefixes_snoc_ld {α : Type} (xs : List α) (x : α) :
    prefixes (xs ++ [x]) = prefixes xs ++ [(xs, x)] :=
  TcpLayerUser.prefixes_snoc xs x

private theorem takeWhile_snoc_nonReaction (xs : List (Entry Msg)) (e : Entry Msg)
    (hne : Entry.isReaction e = false) :
    (xs ++ [e]).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction := by
  induction xs with
  | nil => simp [List.takeWhile, hne]
  | cons a xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · rw [ih]
    · rfl

private theorem reactionEnd_snoc_nonReaction_ld (tr : List (Entry Msg)) (e : Entry Msg)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega), takeWhile_snoc_nonReaction _ e hnr]

private theorem rtoAtReaction_snoc_nonReaction_ld (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (e : Entry Msg) (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction rto a (tr ++ [e]) j = rtoAtReaction rto a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction_ld tr e hnr hj,
    List.take_append_of_le_length (TcpLayerTopDataRfc.reactionEnd_le_length tr j hj)]

open TcpLayerTopFrame in
private theorem cong_sync_snoc_lowerDeferred
    {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {y : UInt32} {syn : Bool}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (unaMax : marked.send.una = marked.send.max)
    (l' : List (CallsEv Msg)) :
    let entry : Entry Msg := .lowerDeferred t y syn
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm marked
      (Inc.appendOwn inc [.entry entry]) := by
  intro entry
  dsimp only [TcpLayerTopFrame.Fld.holds]
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := by
    change proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log)
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  intro hft hest
  rw [hag2, hproto'] at hest
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hp_loss, _, hrep_hist⟩ :=
    hm.cong_sync hft hest
  have hcong_now : congestionNow (entries (Inc.appendOwn inc [.entry entry]).log) =
      congestionNow (entries inc.log) := by
    unfold congestionNow; rw [htr', List.reverse_append]; rfl
  have hdup : dupAcks (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hinrec : inRecovery (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hloss : lossEpisode (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      lossEpisode inc.agreed (entries inc.log) := by
    unfold lossEpisode; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrtorec : rtoRecoveryPoint (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint; rw [hag2, htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨by rw [hcong_now]; exact c1, c2, by rw [hag2]; exact c3,
    by rw [hdup]; exact c4, by rw [hdup]; exact c5,
    by rw [hinrec, hloss]; exact c6, by rw [hinrec, hloss]; exact c7,
    fun ep hep => by
      rw [hloss] at hep
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := c8 ep hep
      have ⟨p6', p7'⟩ := round_part_append (a := inc.agreed) (tr := entries inc.log) (es := [entry])
        (fun e he _ _ => by simp only [List.mem_singleton] at he; subst he; exact nofun)
        p6 p7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)
      rw [hag2, htr']
      exact ⟨p1, p2, p3, p4, p5, p6', p7'⟩,
    by rw [hrtorec]; exact c9,
    by rw [hproto']; exact c10,
    by rw [hproto']; exact c11,
    by unfold rowPreviousLoss at hp_loss ⊢; rw [hloss]; exact hp_loss,
    by
      unfold rowAvoidanceHistory
      dsimp only
      intro _ _ _ _ _ _ _ hy1 hy2
      rw [unaMax] at hy1; omega, ?_⟩
  unfold rowRepairHistory at hrep_hist ⊢
  dsimp only at hrep_hist ⊢
  intro i x0 m0 _hi hget hrep hno_end
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    rw [htr', List.getElem?_append_right (Nat.le_of_not_lt hge)] at hget
    have hmem := List.mem_of_getElem? hget
    rw [List.mem_singleton] at hmem
    dsimp only [entry] at hmem; cases hmem
  rw [htr', List.getElem?_append_left hilt] at hget
  rw [hag2, htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hrep
  have hre_eq : reactionEnd (entries (Inc.appendOwn inc [.entry entry]).log) i =
      reactionEnd (entries inc.log) i := by
    rw [htr']; exact reactionEnd_snoc_nonReaction_ld (entries inc.log) entry rfl hilt
  obtain ⟨hr_ss, _⟩ := hrep_hist i x0 m0 hilt hget hrep (fun k hk1 hk2 e' hgk => by
    have h0 := hno_end k hk1 (by rw [htr', List.length_append]; omega) e'
      (by rw [htr', List.getElem?_append_left hk2]; exact hgk)
    cases e' with
    | lossDetected _ _ => exact h0
    | timerExpired _ => exact h0
    | congestion _ _ =>
      intro hre pc' hcn
      rw [← hre_eq] at hre
      exact h0 hre pc' (by rw [htr', List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hcn)
    | _ => trivial)
  exact ⟨hr_ss, fun _ _ _ _ _ _ _ _ hy1 hy2 => by rw [unaMax] at hy1; omega⟩

open TcpLayerTopFrame in
private theorem ecn_sync_snoc_lowerDeferred
    {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {y : UInt32} {syn : Bool} (now : U64)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (l' : List (CallsEv Msg)) :
    let entry : Entry Msg := .lowerDeferred t y syn
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm (TcpEffect.armDeferredRow marked now)
      (Inc.appendOwn inc [.entry entry]) := by
  intro entry
  dsimp only [TcpLayerTopFrame.Fld.holds]
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj' : proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log) := by
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := hproj'
  intro hft
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, e12⟩ := hm.ecn_sync hft
  have hlro : lastReductionOffset inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsn : sentNew inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_ld, List.map_append, List.sum_append]; simp [entry]
  have hred : reducedThisWindow (Inc.appendOwn inc [.entry entry]).agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [hag2, hlro, hproj', hsn]
  refine ⟨by rw [hproto']; exact e1, by rw [hproto']; exact e2,
    by rw [hproto']; exact e3, by rw [hproto']; exact e4,
    by rw [hag2, hproto']; exact e5, by rw [hag2, hproto']; exact e6,
    by rw [hred]; exact e7, fun ntw => ?_,
    fun hdisj => by rw [hag2, hlro, hsn, hproto']; exact e10 hdisj, e11,
    fun g off hoff => Nat.le_trans (e12 g off (hlro.symm.trans hoff)) (Nat.le_of_eq hsn.symm)⟩
  have e9' := e9 ntw
  dsimp only at e9' ⊢
  intro i x m hget hact hece hmay hredf c hcur hbel hno_te
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    rw [htr', List.getElem?_append_right (Nat.le_of_not_lt hge)] at hget
    have hmem := List.mem_of_getElem? hget
    rw [List.mem_singleton] at hmem
    dsimp only [entry] at hmem; cases hmem
  rw [htr', List.getElem?_append_left hilt] at hget
  rw [htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hcur
  rw [hag2, htr', List.take_append_of_le_length (Nat.le_of_lt hilt)] at hredf
  obtain ⟨hh, hrto_le⟩ := e9' i x m hget hact hece hmay hredf c hcur hbel (fun k hk1 hk2 ev0 hgk =>
    hno_te k hk1 (by rw [htr', List.length_append]; omega) ev0
      (by rw [htr', List.getElem?_append_left hk2]; exact hgk))
  refine ⟨hh, ?_⟩
  rw [hag2, htr', rtoAtReaction_snoc_nonReaction_ld tcpEndpointConfig.rto inc.agreed
    (entries inc.log) entry rfl hilt]
  exact ⟨hrto_le.1.trans (by exact_mod_cast (congrArg UScalar.val (TcpEffect.armDeferredDeadline_held now hh)).ge), hrto_le.2⟩

private theorem cubic_sync_snoc_lowerDeferred {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : rowCubicSync row inc) (t : Nat) (y : UInt32) (syn : Bool) :
    rowCubicSync row (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.lowerDeferred t y syn)]) := by
  let next := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.lowerDeferred t y syn)]
  have agreed : next.agreed = inc.agreed := rfl
  have entriesNext : entries next.log = entries inc.log ++ [.lowerDeferred t y syn] := by
    unfold next
    rw [TcpLayerTopFrame.appendOwn_entries]
    rfl
  have protocol : next.proto = inc.proto := by
    change proj (entries next.log) = proj (entries inc.log)
    rw [entriesNext]
    exact proj_snoc_lowerDeferred _ _ _ _
  have bounds : cubicCaBounds next.agreed (entries next.log) =
      cubicCaBounds inc.agreed (entries inc.log) := by
    rw [agreed, entriesNext]
    exact cubicCaBounds_snoc_quiet _ _ (.lowerDeferred t y syn)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)
  change rowCubicSync row next
  intro four live active
  rw [protocol, bounds, agreed]
  exact h four live active

private theorem lowerDeferred_noSegment (t : Nat) (y : UInt32) (syn : Bool) :
    TcpLayerTopLogKeepAlive.NoSegment (.lowerDeferred t y syn : Entry Msg) :=
  ⟨fun _ _ => nofun, fun _ _ => nofun⟩

open TcpLayerTopFrame in
/-- The row whose timer or count starts (`armDeferredRow`) matches the log with the segment or the probe put off
(`lowerDeferred`). -/
theorem rowMatches_put_off {mid : List (CallsEv Msg)} {nm : Nat} {marked : conn.Conn Bf Rn} {inc : Inc Msg}
    {plan : output.Plan} (now : U64) (y : UInt32) (syn : Bool)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) mid nm marked inc)
    (why : TcpEffect.ArmsDeferred marked plan) (early : now ≠ seq.FAR)
    (asks : Shut inc.agreed (entries inc.log) →
      TcpEffect.probing marked = true ∧ windowWaits inc.agreed (entries inc.log) = true)
    (four : HasFourTuple marked.state) (issUna : marked.send.iss.val ≤ marked.send.una.val)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.lowerDeferred now.val y syn]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let entry : Entry Msg := .lowerDeferred now.val y syn
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry entry⟩)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (mid ++ [ev]) nm (TcpEffect.armDeferredRow marked now) inc2 := by
  intro entry ev
  have unaMax : marked.send.una = marked.send.max := why.empty.symm
  dsimp only
  have hag2 : (Inc.appendOwn inc [.entry entry]).agreed = inc.agreed := rfl
  have hst2 : (Inc.appendOwn inc [.entry entry]).start = inc.start := rfl
  have htr' : entries (Inc.appendOwn inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj' : proj (entries (Inc.appendOwn inc [.entry entry]).log) = proj (entries inc.log) := by
    rw [htr']; exact proj_snoc_lowerDeferred _ _ _ _
  have hproto' : (Inc.appendOwn inc [.entry entry]).proto = inc.proto := hproj'
  have hlc_call : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries (Inc.appendOwn inc [.entry entry]).log) f = lastCall (entries inc.log) f := fun f => by
    unfold lastCall; rw [htr', List.reverse_append]; rfl
  have hsendS : sendStream (entries (Inc.appendOwn inc [.entry entry]).log) = sendStream (entries inc.log) := by
    unfold sendStream; rw [htr', List.filterMap_append]; simp [entry]
  have hrecvS : receivedStream (entries (Inc.appendOwn inc [.entry entry]).log) = receivedStream (entries inc.log) := by
    unfold receivedStream; rw [htr', List.filterMap_append]; simp [entry]
  have hsn : sentNew inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) = sentNew inc.agreed (entries inc.log) := by
    unfold sentNew; rw [htr', prefixes_snoc_ld, List.map_append, List.sum_append]; simp [entry]
  have hurg : urgentEndOffset (entries (Inc.appendOwn inc [.entry entry]).log) = urgentEndOffset (entries inc.log) := by
    unfold urgentEndOffset
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [htr']
    exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
      (entries inc.log) entry rfl (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)
  have hwhole : TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed
      (entries (Inc.appendOwn inc [.entry entry]).log) =
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [htr'] at hrto ⊢
    exact TcpLayerRtoWhole.wholeRto_same hrto (by simp [entry, Entry.isRtt])
  have hlSend : ∀ z, lastSend tcpEndpointConfig.rto inc.agreed (entries (Inc.appendOwn inc [.entry entry]).log) z =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) z := fun z => by
    unfold lastSend
    rw [htr', prefixes_snoc_ld, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have haw : awaitsAt nm (toHostLog (mid ++ [ev])) = awaitsAt nm (toHostLog mid) := by
    rw [toHostLog_append]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm ⟨some inc.pair, none, .entry entry⟩ (toHostLog mid) rfl
  refine rowMatchesInc_frame hm
    (fun _ => ⟨issUna, by rw [unaMax], by rw [unaMax]; simp⟩)
    [.retransState, .timersRetransmit, .retrySince, .probes]
    (fun p same => by cases p <;> first
      | exact absurd (by decide) same
      | rfl
      | exact Nat.le_refl _
      | ((repeat' apply And.intro) <;> rfl))
    [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns, .stateFlags,
     .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .pfx, .karnF, .pathRoom,
     .ackAllowance, .settingsRead, .ackSince, .newest]
    ?_ ?_
  · intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro n hn; rw [toHostLog_append]; exact TcpLayerTopTimersTickLogParts.names_subset_append _ _ hn
    · exact haw
    · dsimp only [Obs.Kept, keptOf]
      rw [hproto']
      refine ⟨id, id, id,
        fun ha => by rw [htr', List.any_append]; simpa [Entry.abortCall, entry] using ha,
        fun hc => ?_⟩
      have hopen : (entries (Inc.appendOwn inc [.entry entry]).log).any Entry.openCall =
          (entries inc.log).any Entry.openCall := by
        rw [htr', List.any_append]; simp [Entry.openCall, entry]
      unfold connectionLive at hc ⊢
      rwa [hopen, hproj']
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]; intro _; rw [htr']; exact (by exact_flag pending)
    · dsimp only [Obs.Kept, keptOf]; intro _; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]
      refine ⟨by unfold listening; rw [hlc_call, hproj'],
        by unfold listens lastCall; rw [htr', List.reverse_append]; rfl,
        by rw [htr', List.any_append]; simp [Entry.closeCall, entry],
        by simp [nagleOn, hlc_call],
        by simp [cubicOn, hlc_call],
        by simp [r2Now, hlc_call],
        by simp [userTimeoutNow, hlc_call],
        by simp [keepAliveNow, hlc_call],
        by simp [reportsOn, hlc_call],
        by simp [diffservNow, hlc_call],
        by simp [ttlNow, hlc_call],
        by simp [openedPassively, hlc_call]⟩
    · dsimp only [Obs.Kept, keptOf]
      simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hlc_call]
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]
      exact ⟨hsendS, by unfold written; rw [hsendS], hsn, hrecvS, hurg⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, fun _ _ _ hs => hs, fun _ hs => hs⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨id, fun tc' htc => ⟨tc', htc, rfl, rfl, rfl, rfl⟩⟩
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact ⟨rfl, rfl⟩
    · have none := lowerDeferred_noSegment now.val y syn
      dsimp only [Obs.Kept, keptOf]
      rw [hproto', htr', TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ none,
        TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ none]
      exact ⟨rfl, rfl, rfl⟩
    · dsimp only [Obs.Kept, keptOf]; exact ⟨hrto, hwhole, hlSend⟩
    · exact ⟨[entry], htr'⟩
    · exact karn_kept_snoc (fun _ _ h => by dsimp only [entry] at h; cases h)
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact id
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']
    · dsimp only [Obs.Kept, keptOf]
      rw [htr']
      exact settingsReads_append_noSettings inc.agreed inc.agreed
        inc.start.isReopened inc.start.isReopened (entries inc.log) [entry]
        (by simp [Entry.setting, entry])
    · dsimp only [Obs.Kept, keptOf]
      rw [htr']
      exact readSinceAck_append (by simp [AckSend, entry])
    · dsimp only [Obs.Kept, keptOf]; rw [hproto']; exact fun _ h => h
  · frame_rest
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro (hlis : marked.state = .Listen); rw [hlis] at four; exact False.elim four
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro (hsr : marked.state = .SynReceived) hp
      have hph : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
        intro hst
        rw [show proj (entries inc.log) = inc.proto from rfl, hm.phase_eq] at hst
        simp [rowPhase, hsr] at hst
      have hlc : listenCarried (Inc.appendOwn inc [.entry entry]).agreed
          (Inc.appendOwn inc [.entry entry]).log = listenCarried inc.agreed inc.log := by
        rw [hag2, appendOwn_log]
        exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart inc.agreed inc.log entry hph
          (fun _ _ h => by dsimp only [entry] at h; cases h)
          (fun _ h => by simp [Entry.event?, entry] at h)
      rw [hst2, hlc, haw]
      exact hm.syn_recv_listen_carried hsr hp
    · exact cong_sync_snoc_lowerDeferred hm unaMax (mid ++ [ev])
    · exact cubic_sync_snoc_lowerDeferred hm.cubic_sync now.val y syn
    · exact ecn_sync_snoc_lowerDeferred now hm (mid ++ [ev])
    · exact fun over => absurd over why.live.2.2
    · exact fun _ flight => absurd (congrArg UScalar.val unaMax) flight.ne
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      rw [htr']
      exact TcpLayerTopTimersReset.windowProbeSync_put_off hm.window_probe_sync why early asks y syn
    · exact fun _ _ flight => absurd (congrArg UScalar.val unaMax) flight.ne
    · exact (TcpLayerTopStreamClosed.closures_kept_one (nm := 0) (l := []) (l' := []) (e := entry) trivial)
        hm.stream_closed
    · dsimp only [TcpLayerTopFrame.Fld.holds]
      intro four' rb k
      rw [hag2, hproto']
      exact hm.invalid_ack_sync four' rb k

end RowDeferredPlus

end TcpLayerTopRowsInvPlusPrepare
