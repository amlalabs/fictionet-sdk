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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

/-! # The advancing ACK's RTT sample and retransmission timer (`TcpLayerTopDataGeneralGoAdvRtt`)

An advancing ACK updates the native estimator with the sample `ackRttSample`
selects (`advance_una_inner` through `sample_from_ack`: the echoed timestamp,
or Karn's timed segment), and the record logs that sample as the first
reaction entry `optEntry optRtt (.rtt t)`, before the urgent report, the
congestion step, the window cut and the further reactions (none of them an
RTT sample).

* `advancing_ack_rto_sync`: with `optRtt` the run's own sample (or none when
  the run takes none), `RowMatchesInc.rto_sync` and the estimator containment
  hold after the receive and its reaction (RFC 6298 sections 2 and 5:
  `rtoAfter` against the row's RTO). The sample case is
  `TcpLayerTopDataProcBurstObs.rtoAfter_snoc_rtt_observe` on the run's
  `Estimator::observe`; the no-sample case is
  `TcpLayerTopDataGeneralGoHost.advancing_ack_rto_sync_without_sample`.
* `advancing_ack_retrans_timer`: `RowMatchesInc.retrans_timer_ge_lastSend`
  of a row whose retransmission timer is off, restarted at now plus its RTO
  (RFC 6298 section 5.3), or whose data is all acknowledged. With a sample in
  the reaction, `lastSend`'s RTO is `rtoAfter` after that sample; without
  one, it is the old log's, and `lastRto` bounds it by the old `rtoAfter`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj sndState_cwnd rxs_cwnd)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvRtt

/-! ## The log: reactions without an RTT sample -/

/-- Reaction entries add only `cwndReduced` protocol events, which
`established` ignores. -/
theorem established_append_react (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) (h : established a (proj tr) = true) :
    established a (proj (tr ++ es)) = true := by
  rw [TcpProtoSpec.SendStream.proj_append]
  unfold established peerSyn
  rw [sndState_cwnd _ _ _ (cwndOnly_proj hes), rxs_cwnd _ _ (cwndOnly_proj hes)]
  exact h

/-- Reaction entries without an RTT sample keep the RTO state of an
established log. -/
theorem rtoAfter_append_react (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hest : established a (proj tr) = true)
    (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre, ReactEntry y := fun y hy => hes y (List.mem_append_left _ hy)
    have hpre' : ∀ y ∈ pre, y.isRtt = false := fun y hy => hno y (List.mem_append_left _ hy)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have he' := hno e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est p a _ e
      (established_append_react a tr pre hpre hest) (by
        rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
        · cases he'
        all_goals trivial), ih hpre hpre']

/-- The estimator containment kept by a receive that takes no RTT sample (RFC 6298
section 2): the row keeps its estimator, and the receive and reactions without a sample
leave the RTO state of an established log. -/
theorem rtoEst_append_noSample {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : TcpLayerTopRowRecovery.RtoEst row inc) (four : HasFourTuple row.state)
    (rtt : row'.rtt = row.rtt)
    (hestL : established inc.agreed inc.proto = true)
    (hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    TcpLayerTopRowRecovery.RtoEst row' (procInc inc (.received x m :: es)) := by
  intro _
  have hrec : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.received x m]) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
    TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est tcpEndpointConfig.rto inc.agreed
      (entries inc.log) (.received x m) hestL trivial
  have hestRec : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact hestAfter
  have hlog : entries (procInc inc (.received x m :: es)).log =
      (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [procInc_entries]; simp
  show RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries (procInc inc (.received x m :: es)).log)).estimate
  rw [hlog, rtoAfter_append_react tcpEndpointConfig.rto inc.agreed _ es hestRec hes hno, hrec, rtt]
  exact old four

/-- Reaction entries without an RTT sample send nothing and keep `lastSend`. -/
theorem lastSend_append_react (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    lastSend p a (tr ++ es) y = lastSend p a tr y := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ z ∈ pre, ReactEntry z := fun z hz => hes z (List.mem_append_left _ hz)
    have hpre' : ∀ z ∈ pre, z.isRtt = false := fun z hz => hno z (List.mem_append_left _ hz)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have he' := hno e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt p a _ e y
      (by
        rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩
        · cases he'
        all_goals trivial)
      (by rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩ <;> trivial),
      ih hpre hpre']

/-- The time `lastSend` reports is the time of an entry of the log. -/
theorem lastSend_time (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    {t0 : Nat} {r0 : Rat} (h : lastSend p a tr y = some (t0, r0)) :
    ∃ e ∈ tr, e.time = t0 := by
  induction tr using List.reverseRecOn generalizing r0 with
  | nil =>
    have hnil : lastSend p a ([] : List (Entry Msg)) y = none := rfl
    rw [hnil] at h
    cases h
  | append_singleton pre e ih =>
    have hstep : lastSend p a (pre ++ [e]) y = (match e with
        | .sent x _ =>
          if streamSend a (proj pre) x.seg && occupies x.seg y then
            some (x.t, (rtoAfter p a pre).rto)
          else lastSend p a pre y
        | .rtt _ _ =>
          (lastSend p a pre y).map fun (t0, _) => (t0, (rtoAfter p a (pre ++ [e])).rto)
        | .received _ _ =>
          if synRtoReinit p a pre e then
            (lastSend p a pre y).map fun (t0, _) => (t0, (rtoAfter p a (pre ++ [e])).rto)
          else lastSend p a pre y
        | _ => lastSend p a pre y) := by
      conv_lhs => unfold lastSend
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e <;> rfl
    rw [hstep] at h
    have older : ∀ {r1 : Rat}, lastSend p a pre y = some (t0, r1) → ∃ e' ∈ pre ++ [e], e'.time = t0 :=
      fun h1 => by
        obtain ⟨e', he', ht⟩ := ih h1
        exact ⟨e', List.mem_append_left _ he', ht⟩
    cases e
    case sent x n =>
      dsimp only at h
      split at h
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
      · exact older h
    case rtt t r =>
      dsimp only at h
      cases hp : lastSend p a pre y with
      | none => rw [hp] at h; cases h
      | some v =>
        obtain ⟨a0, b0⟩ := v
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact older hp
    case received x n =>
      dsimp only at h
      split at h
      · cases hp : lastSend p a pre y with
        | none => rw [hp] at h; cases h
        | some v =>
          obtain ⟨a0, b0⟩ := v
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact older hp
      · exact older h
    all_goals exact older h

#print axioms established_append_react
#print axioms rtoAfter_append_react
#print axioms lastSend_append_react
#print axioms lastSend_time

/-! ## The run's sample -/

open TcpLayerTopCloseArriveAckSpec in
/-- The sample `ackRttSample` selects is one the estimator takes (RFC 6298
section 3: never retransmitted, and acknowledged no earlier than sent). -/
theorem ackRttSample_eligible {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {stamps : Option (U32 × U32)} {una ack : U64} {tv : U32}
    {s : fictionet_core.rtt.TcpSample}
    (h : ackRttSample eR eM c stamps una ack tv = some s) : (RttProofs.sample s).Eligible := by
  unfold ackRttSample at h
  split at h
  · rename_i own
    cases h
    exact ⟨ownSentAt_le eR eM own, Or.inl rfl⟩
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact ⟨Nat.zero_le _, Or.inl rfl⟩
      · cases h
    · cases h

#print axioms ackRttSample_eligible

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataProcBurstObs in
/-- `RowMatchesInc.rto_sync` and the estimator containment of the row an
advancing ACK left, for the record's new last log: the receive, the run's own
sample (`optRtt`, the duration of `ackRttSample`'s observation, none when it
selects none), then reaction entries without a sample. -/
theorem advancing_ack_rto_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    {valid : (RttProofs.config c.rtt_config).Valid}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es2, ReactEntry e) (noSamples : ∀ e ∈ es2, e.isRtt = false)
    (observation : AckRttObservation iR iM eR eM c stamps c.incarnation.send.una ack row.rtt valid)
    (clock : c.now.val < seq.FAR.val) (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (native : optRtt = (ackRttSample eR eM c stamps c.incarnation.send.una ack tv).map
      fun s => s.acknowledged_at.val - s.sent_at.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    Fld.holds deviceMtu lwB lwE l' nm' row
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) .rto_sync ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have update := observation clock tv tsval
  cases hs : ackRttSample eR eM c stamps c.incarnation.send.una ack tv with
  | none =>
    rw [hs] at native
    subst native
    exact TcpLayerTopDataGeneralGoHost.advancing_ack_rto_sync_without_sample (es := es2)
      matched four beforeEstablished afterEstablished reaction noSamples observation clock tsval hs
      contained
  | some sample =>
    rw [hs] at native update
    simp only [Option.map_some] at native
    subst native
    let r := sample.acknowledged_at.val - sample.sent_at.val
    let received := entries inc.log ++ [Entry.received x m]
    have establishedReceived : established inc.agreed (proj received) = true := by
      rw [show proj received = inc.proto ++ [.received x] from
        TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
      exact afterEstablished
    have keep : rtoAfter tcpEndpointConfig.rto inc.agreed received =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
      rtoAfter_snoc_unchanged_est _ _ _ _ beforeEstablished trivial
    have horizon : (rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r])).rto
        ≤ (RttSpec.clockLimit : Rat) := by
      rw [rtoAfter_snoc_rtt_est _ _ _ _ _ establishedReceived]
      dsimp only
      change min (60000 : Rat) _ ≤ _
      exact le_trans (min_le_left _ _) (by decide)
    obtain ⟨estimate, short, conservative, whole⟩ := rtoAfter_snoc_rtt_observe _
      inc.agreed received t r ⟨RttProofs.config c.rtt_config, valid⟩
      (RttProofs.tcp c.rtt) (RttProofs.tcp row.rtt) (RttProofs.sample sample)
      establishedReceived rfl rfl (by dsimp; rw [config]; rfl)
      (by dsimp; rw [config]; rfl) (by dsimp; rw [config]; rfl)
      (by rw [keep]; exact contained) (by rw [keep]; exact (matched.rto_sync four).2.1)
      (ackRttSample_eligible hs) rfl update horizon
    have sampleReact : ∀ e ∈ [Entry.rtt (Message := Msg) t r], ReactEntry e := by
      intro e he
      rw [List.mem_singleton] at he
      exact Or.inl ⟨t, r, he⟩
    have suffix : rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r] ++ es2) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt t r]) :=
      rtoAfter_append_react _ _ _ _
        (established_append_react _ _ _ sampleReact establishedReceived) reaction noSamples
    have logEq : entries (procInc inc (.received x m ::
        (optEntry (some r) (Entry.rtt t) ++ es2))).log = received ++ [.rtt t r] ++ es2 := by
      rw [procInc_entries]
      simp [received, optEntry]
    have agreement : (procInc inc (.received x m ::
        (optEntry (some r) (Entry.rtt t) ++ es2))).agreed = inc.agreed := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [Fld.holds]
      intro _
      rw [logEq, agreement]
      exact TcpLayerRtoWhole.stored_kept suffix noSamples ⟨conservative, short, whole⟩
    · rw [logEq, agreement, suffix]
      exact estimate

#print axioms advancing_ack_rto_sync

/-! ## The retransmission timer -/

/-- `RowMatchesInc.retrans_timer_ge_lastSend` of a row whose retransmission
timer is off, at least `now` plus the row's RTO (RFC 6298 section 5.3:
restarted on an ACK of new data), or whose data is all acknowledged, for the
record's new last log: the receive, the optional sample, then reaction entries
without a sample. `rto` is the row's `rto_sync` against the new log; `htime`:
the old log's entries are no later than `now`; `lastRto`: without a sample,
the RTO `lastSend` gives SND.UNA, while data is outstanding, is at most the old log's
`rtoAfter`. -/
theorem advancing_ack_retrans_timer {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {now : U64}
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es2, ReactEntry e) (noSamples : ∀ e ∈ es2, e.isRtt = false)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (rto : (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).rto
      ≤ (row.rtt.rto.val : Rat))
    (lastRto : optRtt = none → row.send.una.val < row.send.max.val → ∀ t0 r0,
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
    (timer : row.timers.retransmit = seq.FAR ∨
      (core.num.U64.saturating_add now (TcpEffect.rtoMs row)).val ≤
        row.timers.retransmit.val ∨
      row.send.una = row.send.max) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' row
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  dsimp only [Fld.holds]
  intro _ running outstanding t0 r0 last
  let received := entries inc.log ++ [Entry.received x m]
  have logEq : entries (procInc inc (.received x m ::
      (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      received ++ optEntry optRtt (Entry.rtt t) ++ es2 := by
    rw [procInc_entries]
    simp [received]
  have agreement : (procInc inc (.received x m ::
      (optEntry optRtt (Entry.rtt t) ++ es2))).agreed = inc.agreed := rfl
  rw [logEq, agreement] at last rto
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact afterEstablished
  have optReact : ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t), ReactEntry e := by
    intro e he
    cases optRtt with
    | none => cases he
    | some r =>
      rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl,
        List.mem_singleton] at he
      exact Or.inl ⟨t, r, he⟩
  rw [lastSend_append_react _ _ _ _ _ reaction noSamples] at last
  rw [rtoAfter_append_react _ _ _ _
    (established_append_react _ _ _ optReact establishedReceived) reaction noSamples] at rto
  have recvKeep : lastSend tcpEndpointConfig.rto inc.agreed received
      (UInt32.ofNat row.send.una.val) =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) :=
    TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ _ trivial
      (synRtoReinit_false_of_established _ beforeEstablished)
  -- the send time is an old entry's, and the RTO is at most the row's
  obtain ⟨r1, old, bound⟩ : ∃ r1, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) = some (t0, r1) ∧ r0 ≤ (row.rtt.rto.val : Rat) := by
    cases optRtt with
    | none =>
      rw [show optEntry none (Entry.rtt (Message := Msg) t) = [] from rfl,
        List.append_nil] at last rto
      rw [recvKeep] at last
      rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ beforeEstablished
        trivial] at rto
      exact ⟨r0, last, le_trans (lastRto rfl outstanding t0 r0 last) rto⟩
    | some r =>
      rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl] at last rto
      rw [TcpLayerTopDataProcRetransObs.lastSend_snoc_rtt, recvKeep] at last
      cases hp : lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat row.send.una.val) with
      | none => rw [hp] at last; cases last
      | some v =>
        obtain ⟨a0, b0⟩ := v
        rw [hp] at last
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at last
        obtain ⟨rfl, rfl⟩ := last
        exact ⟨b0, rfl, rto⟩
  obtain ⟨e, he, het⟩ := lastSend_time _ _ _ _ old
  have sentBy : t0 ≤ now.val := het ▸ htime e he
  rcases timer with far | deadline | allAcked
  · exact absurd far running
  · rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
      at deadline
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp [U64.max, U64.numBits]
    rw [hmax, hfar] at deadline
    have below : row.timers.retransmit.val < 18446744073709551616 := by
      have := UScalar.hmax row.timers.retransmit
      rw [UScalarTy.U64_numBits_eq] at this
      exact this
    have notFar : row.timers.retransmit.val ≠ 18446744073709551615 := by
      intro hv
      apply running
      apply UScalar.eq_of_val_eq
      rw [hv, hfar]
    have restart : t0 + row.rtt.rto.val ≤ row.timers.retransmit.val := by
      have _rtt_1 : row.rtt.rto.val = row.incarnation.rtt.rto.val := rfl
      simp only [conn.Conn.rtt] at *; omega
    have cast : ((t0 + row.rtt.rto.val : Nat) : Rat) ≤ (row.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr restart
    push_cast at cast
    linarith
  · exact absurd (congrArg UScalar.val allAcked) (Nat.ne_of_lt outstanding)

#print axioms advancing_ack_retrans_timer

/-- `RowMatchesInc.last_send_rto` after the receive, the optional sample and reaction
entries without a sample, from the old log's: every position outstanding after the ACK was
outstanding before; without a sample neither `lastSend` nor the RTO of the established log
moves, and a sample sets both to the RTO after it (RFC 6298 section 2). -/
theorem advancing_ack_last_send_rto {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es2, ReactEntry e) (noSamples : ∀ e ∈ es2, e.isRtt = false)
    (old : ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
    (shrinks : ∀ y, outstanding (sndState inc.agreed
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).proto) y = true →
      outstanding (sndState inc.agreed inc.proto) y = true) :
    Fld.last_send_rto.holds deviceMtu lwB lwE l' nm' row
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  dsimp only [Fld.holds]
  intro _ _ y t0 r0 outNew last
  have outOld := shrinks y outNew
  let received := entries inc.log ++ [Entry.received x m]
  have logEq : entries (procInc inc (.received x m ::
      (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      received ++ optEntry optRtt (Entry.rtt t) ++ es2 := by
    rw [procInc_entries]
    simp [received]
  have agreement : (procInc inc (.received x m ::
      (optEntry optRtt (Entry.rtt t) ++ es2))).agreed = inc.agreed := rfl
  rw [logEq, agreement] at last ⊢
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact afterEstablished
  have optReact : ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t), ReactEntry e := by
    intro e he
    cases optRtt with
    | none => cases he
    | some r =>
      rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl,
        List.mem_singleton] at he
      exact Or.inl ⟨t, r, he⟩
  rw [lastSend_append_react _ _ _ _ _ reaction noSamples] at last
  rw [rtoAfter_append_react _ _ _ _
    (established_append_react _ _ _ optReact establishedReceived) reaction noSamples]
  have recvKeep : lastSend tcpEndpointConfig.rto inc.agreed received y =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y :=
    TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ _ trivial
      (synRtoReinit_false_of_established _ beforeEstablished)
  cases optRtt with
  | none =>
    rw [show optEntry none (Entry.rtt (Message := Msg) t) = [] from rfl,
      List.append_nil] at last ⊢
    rw [recvKeep] at last
    rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ beforeEstablished
      trivial]
    exact old y t0 r0 outOld last
  | some r =>
    rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl]
      at last ⊢
    rw [TcpLayerTopDataProcRetransObs.lastSend_snoc_rtt, recvKeep] at last
    cases hp : lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y with
    | none => rw [hp] at last; cases last
    | some v =>
      rw [hp] at last
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at last
      rw [← last.2]

#print axioms advancing_ack_last_send_rto

/-! ## The retransmission bookkeeping (`retrans_sync`) -/

/-- An entry a reaction adds keeps the stall clock of a position that stays
outstanding (it sends nothing and receives nothing). -/
private theorem stalledSince_snoc_react (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (he : ReactEntry e) :
    stalledSince a (tr ++ [e]) y =
      if outstanding (sndState a (proj (tr ++ [e]))) y then stalledSince a tr y else none := by
  conv_lhs => unfold stalledSince
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩ <;> rfl

private theorem probeTransmissions_snoc_react (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (he : ReactEntry e) :
    probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj (tr ++ [e]))) y then probeTransmissions a tr y
      else (0, none) := by
  conv_lhs => unfold probeTransmissions
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩ <;> rfl

/-- After a processed receive that moves SND.UNA with `y` still outstanding,
the stall clock of `y` is the receive's time (RFC 9293 section 3.8.3: the
clock restarts when an ACK advances SND.UNA), and reaction entries keep it. -/
theorem stalledSince_received_react (a : Agreed) (tr : List (Entry Msg)) (r : Rx) (m : RecvMore)
    (es : List (Entry Msg)) (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e)
    (hout : outstanding (sndState a (proj (tr ++ [.received r m]))) y = true)
    (hmoved : ((sndState a (proj tr)).una != (sndState a (proj (tr ++ [.received r m]))).una) = true) :
    stalledSince a (tr ++ [.received r m] ++ es) y = some r.t := by
  induction es using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [hout, hmoved, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
  | append_singleton pre e ih =>
    have hpre : ∀ z ∈ pre, ReactEntry z := fun z hz => hes z (List.mem_append_left _ hz)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have hsame : sndState a (proj (tr ++ [.received r m] ++ pre ++ [e])) =
        sndState a (proj (tr ++ [.received r m])) := by
      rw [show tr ++ [Entry.received r m] ++ pre ++ [e] =
          (tr ++ [Entry.received r m]) ++ (pre ++ [e]) by simp,
        TcpProtoSpec.SendStream.proj_append (tr ++ [Entry.received r m]) (pre ++ [e])]
      exact sndState_cwnd _ _ _ (cwndOnly_proj (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hpre z hz
        · rw [List.mem_singleton.mp hz]; exact he))
    rw [← List.append_assoc, stalledSince_snoc_react a _ e y he, hsame, hout]
    simp only [↓reduceIte]
    exact ih hpre

/-- After a processed ACK while the peer's effective window was or became
zero, the zero-window probe count of `y` restarts (RFC 9293 section 3.8.6.1,
MUST-37), and reaction entries keep it at zero. -/
theorem probeTransmissions_received_react (a : Agreed) (tr : List (Entry Msg)) (r : Rx)
    (m : RecvMore) (es : List (Entry Msg)) (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e)
    (hack : r.seg.header.flags.ack = true) (hproc : r.d.action = .process)
    (hzero : zeroWindowRegime a (proj (tr ++ [.received r m])) = true) :
    probeTransmissions a (tr ++ [.received r m] ++ es) y = (0, none) := by
  induction es using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    unfold probeTransmissions
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [hack, hproc, hzero, beq_self_eq_true, Bool.and_true, Bool.or_true, ↓reduceIte]
  | append_singleton pre e ih =>
    have hpre : ∀ z ∈ pre, ReactEntry z := fun z hz => hes z (List.mem_append_left _ hz)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, probeTransmissions_snoc_react a _ e y he, ih hpre, ite_self]

/-- A reaction entry is no received segment, lower-layer deferral or close, so
it keeps the deferred origin. -/
theorem reactEntry_keeps_origin {e : Entry Msg} (he : ReactEntry e) :
    (∀ x m, e ≠ .sent x m) ∧ (∀ x m, e ≠ .received x m) ∧ (∀ t y s, e ≠ .lowerDeferred t y s) ∧
      (∀ t c, e ≠ .wire (.closed t c)) := by
  rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩ <;>
    exact ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- After a processed ACK while the peer's effective window was or became
zero, and reaction entries, the probe clock is off: the ACK restarts the
probe count and drops the probe clock of a deferred origin. -/
theorem rtoProbeSince_received_react (a : Agreed) (tr : List (Entry Msg)) (r : Rx)
    (m : RecvMore) (es : List (Entry Msg)) (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e)
    (hack : r.seg.header.flags.ack = true) (hproc : r.d.action = .process)
    (hzero : zeroWindowRegime a (proj (tr ++ [.received r m])) = true) :
    rtoProbeSince a (tr ++ [.received r m] ++ es) y = none := by
  have hzw : (r.seg.header.flags.ack && r.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received r m])))) = true := by
    rw [hack, hproc, hzero, Bool.or_true]
    all_goals rfl
  exact (TcpLayerTopInv.rtoProbeSince_append_keep a (tr ++ [Entry.received r m]) es y
      (fun e he => reactEntry_keeps_origin (hes e he))
      ((probeTransmissions_received_react a tr r m es y hes hack hproc hzero).trans
        (TcpLayerTopInv.probeTransmissions_snoc_received_zw a tr r m y hzw).symm)).trans
    (TcpLayerTopInv.rtoProbeSince_snoc_received_zw a tr r m y hzw)

open TcpLayerTopDataGeneralGoAckObs (proto_procInc) in
/-- `RowMatchesInc.retrans_sync` of the row a partial advancing ACK left, for
the record's new last log (the receive, then reaction entries): SND.UNA's stall
clock is the receive's time, with idle on the outstanding time is SND.UNA's,
with the send window zero the probe clock is off (the ACK answered the
zero-window regime), and the R1 advice is cleared. -/
theorem advancing_ack_retrans_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' row (procInc inc (.received x m :: es)))
    (hmoved : ((sndState inc.agreed inc.proto).una !=
      (sndState inc.agreed (inc.proto ++ [.received x])).una) = true)
    (hiss : row.send.iss.val < row.send.una.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (notTw : row.state ≠ .TimeWait)
    (hrxack : x.seg.header.flags.ack = true) (hproc : x.d.action = .process)
    (since : row.retrans.una_since.val = x.t)
    (r1 : row.retrans.r1_advised = false)
    (probe : row.send.window = 0#u64 → row.retrans.probe_since = seq.FAR) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' row (procInc inc (.received x m :: es)) := by
  dsimp only [Fld.holds]
  intro four outstandingRow
  have hproto : (procInc inc (.received x m :: es)).proto = inc.proto ++ [.received x] ++ proj es :=
    proto_procInc inc x m es
  have hagreed : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
  have hentries : entries (procInc inc (.received x m :: es)).log =
      entries inc.log ++ [Entry.received x m] ++ es := by
    rw [procInc_entries]; simp
  have hprojRx : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m
  obtain ⟨sIss, sUna, sNxt, sSyn, -, sWnd, -⟩ := hsnd four (Nat.lt_trans hiss outstandingRow)
  rw [hproto, hagreed, sndState_cwnd _ _ _ (cwndOnly_proj hes)] at sIss sUna sNxt sSyn sWnd
  have hissSome : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true := by
    rw [sIss]; rfl
  have hout : outstanding (sndState inc.agreed (inc.proto ++ [.received x]))
      (UInt32.ofNat row.send.una.val) = true :=
    TcpLayerTopFrame.outstanding_una_of _ _ _ hissSome sUna sNxt outstandingRow hflight
  rw [hagreed, hentries]
  refine ⟨?_, ?_, fun h => by rw [r1] at h; cases h⟩
  · rw [stalledSince_received_react inc.agreed (entries inc.log) x m es _ hes
      (by rw [hprojRx]; exact hout) (by rw [hprojRx]; exact hmoved), since]
  · intro hw
    rw [probe hw]
    simp only [↓reduceIte]
    have hsynAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      rw [sSyn]
      exact decide_eq_true (by omega)
    obtain ⟨⟨wl1, wl2, wnd⟩, hw0⟩ := Option.isSome_iff_exists.mp
      (TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _ hsynAcked)
    have heff := (sWnd notTw wl1 wl2 wnd hw0).2.2
    rw [hw] at heff
    have hzero : zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
      rw [hprojRx]
      unfold zeroWindowRegime adoptedZero effectiveWindow
      simp [hsynAcked, hw0, heff]
    rw [rtoProbeSince_received_react inc.agreed (entries inc.log) x m es _ hes hrxack hproc
      hzero]

#print axioms stalledSince_received_react
#print axioms rtoProbeSince_received_react
#print axioms probeTransmissions_received_react
#print axioms advancing_ack_retrans_sync

end TcpLayerTopDataGeneralGoAdvRtt
