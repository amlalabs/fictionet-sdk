import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # SYN-SENT: the log facts the `<SYN,ACK>` step reads

RFC 9293 section 3.10.7.3: before the peer's SYN is processed the connection
is in SYN-SENT. The log of a SYN-SENT row (no processed arrival, `NoProc`)
meeting the endpoint rules has:

* `synSent_ourFinSeq_none`: no FIN of ours: SND.NXT = ISS + 1 leaves no room
  for one (`SendStream.seqState`'s `HasIss`: SND.NXT is ISS + 1 + the new
  octets + the FIN).
* `receivedStream_nil_of_noProc`: RECEIVE returned nothing (no octet was
  received, `ReceiveDataOk`).
* `congestionNow_none_of_noProc`: no congestion record (records start at
  establishment, `CongestionRecordsOk`).
* `no_lossDetected_of_noProc`: no loss notification (`LossDetectedOk`: the
  first needs duplicate ACKs, SACK, or a loss episode, none of which exists
  before a processed arrival).
* `synSent_rtoRecoveryPoint`: a post-RTO RecoveryPoint is ISS + 1 (the SYN
  is the only octet sent), from `RowRecovery.rto_sync`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery TcpLayerTopHandshakeSynSentAgreedUserCommon
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc peerSyn_none_of_noProc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstPreLog

private theorem prefixesAux_mem_of_getElem? {α : Type} :
    ∀ (acc xs : List α) (k : Nat) (x : α),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ prefixesAux acc xs
  | acc, [], k, x, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [prefixesAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [prefixesAux, List.mem_cons]
    right
    have h := prefixesAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

section
variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}

/-- No octet is received before a processed arrival. -/
theorem rcvdData_zero_of_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    rcvdData a p = 0 := by
  unfold rcvdData
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
  have h2 := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  cases e with
  | received r =>
    dsimp only
    rw [TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a _ h2]
    cases receiveState a q <;> rfl
  | _ => rfl

/-- RECEIVE returns nothing before a processed arrival. -/
theorem receivedStream_nil_of_noProc
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoProc (proj tr)) : receivedStream tr = [] := by
  have hrd : ReceiveDataOk a tr :=
    htr.receive_data
  have hle := TcpLayerTopDataUserHelpers.receivedStream_le_rcvdData_of_trace hrd
  rw [rcvdData_zero_of_noProc a hnp] at hle
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)

/-- No congestion record before establishment. -/
theorem congestionNow_none_of_noProc
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoProc (proj tr)) : congestionNow tr = none := by
  have h := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    htr.congestion_records
    (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false a hnp) tr.length
  rwa [List.take_length] at h

/-- No congestion record in any prefix before establishment. -/
theorem congestionNow_take_none_of_noProc
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoProc (proj tr)) : ∀ j, congestionNow (tr.take j) = none :=
  TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    htr.congestion_records
    (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false a hnp)

/-- No loss notification before a processed arrival (RFC 5681 section 3.2,
RFC 6675 section 4): the first one would need three duplicate ACKs, a SACK
agreement or a running loss episode. -/
theorem no_lossDetected_of_noProc
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoProc (proj tr)) : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y := by
  classical
  have hld : LossDetectedOk a tr :=
    htr.loss_detected
  intro e he ti y hey
  subst hey
  have hex : ∃ i : Nat, ∃ (ti : Nat) (y : UInt32), tr[i]? = some (Entry.lossDetected ti y) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨i, ti, y, hi⟩
  let i := Nat.find hex
  obtain ⟨t0, y0, hi⟩ := Nat.find_spec hex
  have hmin : ∀ j < i, ∀ t1 y1, tr[j]? ≠ some (Entry.lossDetected t1 y1) :=
    fun j hj t1 y1 hj' => Nat.find_min hex hj ⟨t1, y1, hj'⟩
  have hnoPre : ∀ z ∈ tr.take i, ∀ t1 y1, z ≠ Entry.lossDetected t1 y1 := by
    intro z hz t1 y1 hzl
    subst hzl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    have hjlt : j < i := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt hjlt] at hj
    exact hmin j hjlt t1 y1 hj
  have hep : lossEpisode a (tr.take i) = (none, none) :=
    TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none a _ hnoPre
  have hnpi : NoProc (proj (tr.take i)) :=
    TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take hnp i
  have hok := hld _ (mem_prefixes_of_getElem? hi)
  dsimp only at hok
  obtain ⟨-, hev, -⟩ := hok
  have hsack : sackAgreed (proj (tr.take i)) = false := by
    unfold sackAgreed
    rw [peerSyn_none_of_noProc hnpi]
    simp
  rcases hev with ⟨hs, -⟩ | ⟨-, hfr⟩ | ⟨hle, -⟩
  · rw [hsack] at hs; cases hs
  · unfold fastRetransmitLoss at hfr
    split at hfr
    · rename_i j x m htrig
      have hj := lastTrigger_getElem? htrig
      have hjlt : j < (tr.take i).length := (List.getElem?_eq_some_iff.mp hj).1
      have hdup : isDuplicateAck a (proj ((tr.take i).take j)) x = true := by
        unfold entersFastRecovery at hfr
        simp only [Bool.and_eq_true] at hfr
        exact hfr.1.1.1.1.1
      have hproc : x.d.action = .process := by
        unfold isDuplicateAck at hdup
        simp only [Bool.and_eq_true, beq_iff_eq] at hdup
        exact hdup.1.1.1.1.1.1.1.1.1
      have hxmem : x ∈ rxs (proj (tr.take i)) := by
        have hm : Entry.received x m ∈ tr.take i := List.mem_of_getElem? hj
        unfold rxs proj
        exact List.mem_filterMap.mpr ⟨.received x, List.mem_filterMap.mpr ⟨_, hm, rfl⟩, rfl⟩
      exact hnpi x hxmem hproc
    · cases hfr
  · rw [hep] at hle; cases hle

end

/-- No FIN of ours on a SYN-SENT log whose SYN was sent and is not
acknowledged, with SND.NXT = ISS + 1 (RFC 9293 section 3.10.7.3: the SYN is
the only octet sent). -/
theorem synSent_ourFinSeq_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened staleOffer handedOff cookie) :
    ourFinSeq inc.proto = none := by
  have h4t : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨hst_iss, hst_una, hst_nxt, hst_syn, -⟩ := hm.snd_sync h4t hsent
  have hev : ∀ pe ∈ withPrefix (proj (entries inc.log)), EventOk net (cfgOf secret) inc.agreed pe :=
    htr.events_ok
  rcases TcpProtoSpec.SendStream.seqState (fun _ _ => True) (entries inc.log) htr.1 hev
      (fun pe _ => by split <;> intros <;> trivial) with
    ⟨_, noSyn, _⟩ | ⟨s, U, hs, hI⟩
  · exact noSyn.fin
  cases hof : ourFinSeq inc.proto with
  | none => rfl
  | some f =>
    exfalso
    have hs_eq : s = UInt32.ofNat c.send.iss.val := by
      change (sndState inc.agreed inc.proto).iss = some s at hs
      rw [hst_iss] at hs
      exact (Option.some.inj hs).symm
    have hU : U = 0 := hI.uZero (by
      show (sndState inc.agreed inc.proto).synAcked = false
      rw [hst_syn, huna0]; simp)
    have hspan := hI.span
    have hnxt := hI.nxt
    change (sndState inc.agreed inc.proto).nxt = _ at hnxt
    have hofp : ourFinSeq (proj (entries inc.log)) = some f := hof
    rw [hst_nxt, hofp, hs_eq] at hnxt
    have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
    rw [hmaxEq] at hnxt
    have h0 := congrArg UInt32.toNat hnxt
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', Option.isSome_some, Bool.toNat_true] at h0
    omega

/-- The post-RTO RecoveryPoint of a SYN-SENT row whose SYN is the only octet
sent is ISS + 1 (`RowRecovery.rto_sync`: it is the native `recover + 1`, with
SND.UNA = ISS at or below `recover` and `recover + 1` at most SND.MAX). -/
theorem synSent_rtoRecoveryPoint {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc) (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) :
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1) := by
  intro rp hrp
  have h4t : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨hrp', hle, hle2⟩ := hrec.rto_sync h4t hsent rp hrp
  rw [huna0] at hle
  have hu0 := congrArg UScalar.val huna0
  have : c.congestion.recover.val = c.send.iss.val := by omega
  rw [hrp', this]

/-- With no processed arrival, our SYN is never acknowledged (`sndStep` sets
`synAcked` only on a processed ACK). -/
private theorem synAcked_false_of_noProc (a : Agreed) :
    ∀ p : List Event, NoProc p → (sndState a p).synAcked = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hnp
    have ih' := ih (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hnp)
    rw [TcpProtoSpec.ZeroWindow.sndState_append]
    cases e with
    | received x =>
      have hne := TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hnp
      have hb : (x.d.action == .process) = false := beq_false_of_ne hne
      simp [sndStep, hb, ih']
    | sent t =>
      simp only [sndStep]
      split
      · exact ih'
      · split
        · split <;> exact ih'
        · exact ih'
    | _ => exact ih'

/-- With no processed arrival, a sent SYN stays outstanding: SND.UNA stays at
the ISS (the SYN is unacknowledged, `HasIss.uZero`) and SND.NXT is past it by
at most the SYN, the new octets and a FIN (`SendStream.seqState`). -/
private theorem earliestOutstanding_of_noProc {net : Network} {cfg : LocalConfig}
    (a : Agreed) (tr : List (Entry Msg)) (shaped : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (quiet : NoProc (proj tr)) (issSome : (sndState a (proj tr)).iss.isSome = true) :
    (earliestOutstanding a (proj tr)).isSome = true := by
  rcases TcpProtoSpec.SendStream.seqState (net := net) (cfg := cfg) (a := a)
      (fun _ _ => True) tr shaped events (fun pe _ => by split <;> simp) with
    ⟨none_, _, _⟩ | ⟨s, U, hs, h⟩
  · rw [none_] at issSome; cases issSome
  · have u0 := h.uZero (synAcked_false_of_noProc a _ quiet)
    have hn := h.nxt
    have hu := h.una
    have hspan := h.span
    have hfin : (ourFinSeq (proj tr)).isSome.toNat ≤ 1 := by
      cases (ourFinSeq (proj tr)).isSome <;> simp
    subst u0
    have ne : (sndState a (proj tr)).una ≠ (sndState a (proj tr)).nxt := by
      rw [hn, hu]
      intro heq
      have h0 := congrArg UInt32.toNat heq
      simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at h0
      omega
    simp [earliestOutstanding, hs, ne]

/-- With no processed response, loss notification or outstanding retransmission timeout,
once our SYN is sent it is the only event that has set NewReno's recovery end. (A held SYN's
expiry before the SYN is sent sets the end too, `[.lowerDeferred t iss true, .timerExpired t']`;
the SYN's send then resets it to ISS + 1.) -/
private theorem newRenoRecoveryEnd_noProc_noRto {net : Network} {cfg : LocalConfig}
    (a : Agreed) (tr : List (Entry Msg)) (shaped : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (quiet : NoProc (proj tr)) (noLoss : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (noRto : rtoRecoveryPoint a tr = none) (issSome : (sndState a (proj tr)).iss.isSome = true) :
    newRenoRecoveryEnd a tr = (sndState a (proj tr)).iss.map (· + 1) := by
  induction tr using List.reverseRecOn with
  | nil => simp [proj, sndState, withPrefix, withPrefixAux, SndState.init] at issSome
  | append_singleton pre e ih =>
    have member : e ∈ pre ++ [e] := List.mem_append_right _ (by simp)
    have shapePre : ShapeOk pre := fun z hz => shaped z (List.mem_append_left _ hz)
    have lossPre := fun z hz => noLoss z (List.mem_append_left [e] hz)
    have quietPre := noProc_proj_append_left quiet
    have eventsPre : ∀ pe ∈ withPrefix (proj pre), EventOk net cfg a pe := by
      rw [proj_append] at events
      exact fun pe hm => events pe (TcpProtoSpec.SendStream.withPrefix_append_mem hm)
    have step := ih shapePre eventsPre quietPre lossPre
    cases e with
    | sent x m =>
      have point : rtoRecoveryPoint a (pre ++ [.sent x m]) = rtoRecoveryPoint a pre := by
        unfold rtoRecoveryPoint
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [point] at noRto
      rw [newRenoRecoveryEnd_snoc_sent, proj_snoc_sent]
      rw [proj_snoc_sent] at issSome
      cases hiss : (sndState a (proj pre)).iss with
      | some seq =>
        rw [step noRto (by rw [hiss]; rfl), hiss, TcpProtoSpec.SendStream.iss_stays _ _ hiss]; rfl
      | none =>
        cases syn : x.seg.isSyn with
        | false =>
          rw [TcpProtoSpec.ZeroWindow.sndState_append] at issSome
          simp [hiss, syn, sndStep] at issSome
        | true =>
          rw [proj_snoc_sent] at events
          have tx : x ∈ txs (proj pre ++ [.sent x]) := by
            rw [TcpProtoSpec.Handshake.txs_snoc]
            simp [Event.tx?]
          have newIss := TcpProtoSpec.SendStream.syn_seq_iss _ events x tx syn
          rw [newIss]
          rfl
    | received x m =>
      rw [proj_snoc_received] at quiet issSome ⊢
      have unprocessed := TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received quiet
      have ack := TcpLayerTopDataArriveRfcCore.acksNew_false_of_ne_process a (proj pre) x unprocessed
      have duplicate := TcpLayerTopDataArriveRfcCore.isDuplicateAck_false_of_ne_process a (proj pre) x unprocessed
      rw [rtoRecoveryPoint_snoc_received, ack] at noRto
      have point : rtoRecoveryPoint a pre = none := by
        cases h : rtoRecoveryPoint a pre <;> simp_all
      rw [TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ unprocessed] at issSome
      rw [newRenoRecoveryEnd_snoc_received,
        TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ unprocessed, step point issSome]
      simp [ack, duplicate]
    | timerExpired t =>
      rw [rtoRecoveryPoint_snoc_timer] at noRto
      have issPre : (sndState a (proj pre)).iss.isSome = true := by
        rw [proj_append] at issSome
        change (sndState a (proj pre ++ [])).iss.isSome = true at issSome
        rwa [List.append_nil] at issSome
      have out := earliestOutstanding_of_noProc a pre shapePre eventsPre quietPre issPre
      simp only [out, ↓reduceIte] at noRto
      cases point : rtoRecoveryPoint a pre <;> simp [point] at noRto
    | lossDetected t y => exact False.elim (noLoss _ member t y rfl)
    | wire event =>
      have acceptable := shaped (.wire event) member
      have issPre : (sndState a (proj pre)).iss.isSome = true := by
        rw [proj_append] at issSome
        cases event
        all_goals first
          | exact False.elim acceptable
          | change (sndState a (proj pre ++ [_])).iss.isSome = true at issSome
            rw [TcpProtoSpec.ZeroWindow.sndState_append] at issSome
            exact issSome
      unfold newRenoRecoveryEnd at *
      unfold rtoRecoveryPoint at noRto
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at noRto ⊢
      rw [proj_append]
      cases event
      all_goals first
        | exact False.elim acceptable
        | change _ = (sndState a (proj pre ++ [_])).iss.map (· + 1)
          rw [TcpProtoSpec.ZeroWindow.sndState_append]
          exact step noRto issPre
    | user t call =>
      unfold newRenoRecoveryEnd at *
      unfold rtoRecoveryPoint at noRto
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at noRto ⊢
      rw [proj_append] at issSome ⊢
      cases call
      all_goals first
        | change _ = (sndState a (proj pre ++ [])).iss.map (· + 1)
          change (sndState a (proj pre ++ [])).iss.isSome = true at issSome
          rw [List.append_nil] at issSome ⊢
          exact step noRto issSome
        | change _ = (sndState a (proj pre ++ [_])).iss.map (· + 1)
          change (sndState a (proj pre ++ [_])).iss.isSome = true at issSome
          rw [TcpProtoSpec.ZeroWindow.sndState_append] at issSome ⊢
          exact step noRto issSome
    | _ =>
      unfold newRenoRecoveryEnd at *
      unfold rtoRecoveryPoint at noRto
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at noRto ⊢
      rw [proj_append] at issSome ⊢
      change _ = (sndState a (proj pre ++ [])).iss.map (· + 1)
      change (sndState a (proj pre ++ [])).iss.isSome = true at issSome
      rw [List.append_nil] at issSome ⊢
      exact step noRto issSome

/-- The outstanding initial SYN leaves the native recovery point at the ISS. -/
theorem synSent_recover_iss {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (recovery : TcpLayerTopRowRecovery.RowRecovery c inc)
    (state : c.state = .SynSent) (sent : c.send.iss.val < c.send.max.val)
    (maxOne : c.send.max.val ≤ c.send.iss.val + 1) (una : c.send.una = c.send.iss)
    (quiet : NoProc inc.proto)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened staleOffer handedOff cookie) :
    c.congestion.recover = c.send.iss := by
  have four : HasFourTuple c.state := by rw [state]; trivial
  apply UScalar.eq_of_val_eq
  cases point : rtoRecoveryPoint inc.agreed (entries inc.log) with
  | some p =>
    obtain ⟨_, lo, hi⟩ := recovery.rto_sync four sent p point
    rw [una] at lo
    have hu0 := congrArg UScalar.val una
    omega
  | none =>
    obtain ⟨iss, _, _, _, _⟩ := matched.snd_sync four sent
    have events := trace.events_ok
    have bound := newRenoRecoveryEnd_noProc_noRto inc.agreed (entries inc.log) trace.1 events quiet
      (no_lossDetected_of_noProc trace quiet) point (by
        change (sndState inc.agreed inc.proto).iss.isSome = true
        rw [iss]; rfl)
    change _ = (sndState inc.agreed inc.proto).iss.map (· + 1) at bound
    rw [iss] at bound
    change newRenoRecoveryEnd inc.agreed (entries inc.log) =
      some (UInt32.ofNat c.send.iss.val + 1) at bound
    obtain ⟨same, lo, hi⟩ := (recovery.newreno_sync four sent).1 _ bound
    rw [una] at lo
    rw [← UInt32.ofNat_one, ← UInt32.ofNat_add] at same
    have projected := congrArg UInt32.toNat same
    simp only [UInt32.toNat_ofNat'] at projected
    omega

end TcpLayerTopHandshakeSynSentEstPreLog

#print axioms TcpLayerTopHandshakeSynSentEstPreLog.rcvdData_zero_of_noProc
#print axioms TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc
#print axioms TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_none_of_noProc
#print axioms TcpLayerTopHandshakeSynSentEstPreLog.no_lossDetected_of_noProc
#print axioms TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none
#print axioms TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint

#print axioms TcpLayerTopHandshakeSynSentEstPreLog.synSent_recover_iss
