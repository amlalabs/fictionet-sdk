import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil

/-! # The protocol log after an ACK's burst (`TcpLayerTopDataGeneralGoAckObs`)

A `.process` arrival appends to the record's last log the `.received x m`
entry and then its reaction (`ReactEntry`): an RTT sample, an urgent report,
a congestion record, a `cwndReduced` and a loss detection. Of these only
`cwndReduced` is a protocol event, so the protocol log grows by
`.received x` and some `cwndReduced` events (`CwndOnly`), which no send-side
observer reads.

* `proto_procInc`: the protocol log of the record's new last log.
* `observers_after`: SND.UNA/SND.NXT/SND.WND (`sndState`), our SYNs and FIN,
  the octets sent and the segments received after it.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataGeneralGoLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAckObs

/-- An entry of the reaction a `.process` arrival's burst adds after its
`.received` entry. -/
def ReactEntry (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
  (∃ t y, e = .lossDetected t y)

/-- Protocol events that are all `cwndReduced`. -/
def CwndOnly (ws : List Event) : Prop := ∀ e ∈ ws, ∃ t, e = .cwndReduced t

theorem burstEntry_of_react {e : Entry Msg} (h : ReactEntry e) : BurstEntry e := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem cwndOnly_proj {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    CwndOnly (proj es) := by
  intro ev hev
  unfold proj at hev
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hev
  rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
  · cases hev
  · cases hev
  · cases hev
  · simp only [Entry.event?, Option.some.injEq] at hev
    exact ⟨t, hev.symm⟩
  · cases hev

/-- The protocol log of `inc` with the `.received x m` entry and the reaction
`es` appended. -/
theorem proto_procInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) :
    (procInc inc (.received x m :: es)).proto = inc.proto ++ [.received x] ++ proj es := by
  show proj (entries (procInc inc (.received x m :: es)).log) = proj (entries inc.log) ++ _ ++ _
  rw [procInc_entries, proj_append, List.append_assoc]
  rfl

theorem txs_cwnd (p ws : List Event) (hws : CwndOnly ws) : txs (p ++ ws) = txs p := by
  rw [txs_append]
  have : txs ws = [] := by
    unfold txs
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨t, rfl⟩ := hws e he
    rfl
  rw [this, List.append_nil]

theorem rxs_cwnd (p ws : List Event) (hws : CwndOnly ws) : rxs (p ++ ws) = rxs p := by
  rw [rxs_append]
  have : rxs ws = [] := by
    unfold rxs
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨t, rfl⟩ := hws e he
    rfl
  rw [this, List.append_nil]

theorem sndState_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws) :
    sndState a (p ++ ws) = sndState a p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc]
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change sndStep a (sndState a (p ++ w)) (p ++ w, .cwndReduced t) = sndState a p
    rw [ih hw]
    rfl

/-- The send-side observers of the protocol log after `.received x` and
`cwndReduced` events. -/
theorem observers_after (a : Agreed) (p : List Event) (x : Rx) (ws : List Event)
    (hws : CwndOnly ws) :
    sndState a (p ++ [.received x] ++ ws) = sndStep a (sndState a p) (p, .received x) ∧
    ourSyns (p ++ [.received x] ++ ws) = ourSyns p ∧
    ourFinSeq (p ++ [.received x] ++ ws) = ourFinSeq p ∧
    (∀ t, bytesSent (p ++ [.received x] ++ ws) t = bytesSent p t) ∧
    rxs (p ++ [.received x] ++ ws) = rxs p ++ [x] := by
  have htxs : txs (p ++ [.received x] ++ ws) = txs p := by
    rw [txs_cwnd _ _ hws, txs_snoc_received]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sndState_cwnd a _ ws hws]
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · unfold ourSyns; rw [htxs]
  · unfold ourFinSeq; rw [htxs]
  · intro t; unfold bytesSent; rw [htxs]
  · rw [rxs_cwnd _ _ hws, rxs_snoc_received]

/-- A selected Karn marker identifies a real send newly acknowledged by
this receive, with the same elapsed time as the native observation. -/
theorem karn_sample_history {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {ack : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (four : HasFourTuple c.state) (active : c.karn.active = true)
    (issUna : c.send.iss.val ≤ c.send.una.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (ackMarker : c.karn.seq.val ≤ ack) (ackMax : ack ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack)
    (clock : x.t = c.now.val) :
    acksNew inc.agreed inc.proto x = true ∧
      ∃ i s n, i < (entries inc.log).length ∧ (entries inc.log)[i]? = some (.sent s n) ∧
        streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true ∧
        (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed inc.proto) y = true ∧
          lt32 y (sndState inc.agreed (inc.proto ++ [.received x])).una = true) ∧
        c.now.val - c.karn.sent_at.val = x.t - s.t ∧ sentOnce inc.agreed (entries inc.log) i s := by
  obtain ⟨unaMarker, markerMax, i, sent, n, index, entry, time, stream, once, occupies⟩ :=
    (matched.karn_sync four).1 active
  obtain ⟨iss, una, maxSeq, _⟩ := matched.snd_sync four (by omega)
  have serial (a b : Nat) (ordered : a < b) (span : b - a < 2147483648) :
      lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt ordered) (by omega),
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  refine ⟨?_, i, sent, n, index, entry, stream,
    ⟨UInt32.ofNat (c.karn.seq.val - 1), occupies, ?_, ?_⟩, ?_, once⟩
  · unfold acksNew
    rw [una, postUna]
    exact serial _ _ (by omega) (by omega)
  · unfold outstanding
    rw [iss, una, maxSeq]
    simp only [Option.isSome_some, Bool.true_and]
    rw [TcpLayerTopDataProcPos.inRange32_iff_nat,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (by omega) (by omega),
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (by omega) (by omega)]
    omega
  · rw [postUna]
    exact serial _ _ (by omega) (by omega)
  · rw [clock, time]

#print axioms karn_sample_history

/-- An established receive followed by its reaction entries without a sample
preserves the complete RFC retransmission-timeout observation. -/
theorem rtoAfter_receive_react_no_sample (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) (es : List (Entry Msg))
    (beforeEstablished : established a (proj tr) = true)
    (afterEstablished : established a (proj (tr ++ [.received x m])) = true)
    (reaction : ∀ e ∈ es, ReactEntry e)
    (noSamples : ∀ e ∈ es, e.isRtt = false) :
    rtoAfter p a (tr ++ .received x m :: es) = rtoAfter p a tr := by
  have suffix : rtoAfter p a ((tr ++ [.received x m]) ++ es) =
      rtoAfter p a (tr ++ [.received x m]) := by
    induction es using List.reverseRecOn with
    | nil => rw [List.append_nil]
    | append_singleton pre e ih =>
      have preReaction : ∀ entry ∈ pre, ReactEntry entry :=
        fun entry member => reaction entry (List.mem_append_left _ member)
      have preNoSamples : ∀ entry ∈ pre, entry.isRtt = false :=
        fun entry member => noSamples entry (List.mem_append_left _ member)
      have allowed := reaction e (List.mem_append_right _ List.mem_cons_self)
      have noSample := noSamples e (List.mem_append_right _ List.mem_cons_self)
      have currentEstablished : established a (proj ((tr ++ [.received x m]) ++ pre)) = true := by
        rw [proj_append]
        unfold established peerSyn
        rw [sndState_cwnd _ _ _ (cwndOnly_proj preReaction),
          rxs_cwnd _ _ (cwndOnly_proj preReaction)]
        exact afterEstablished
      have unchanged := TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est p a
        ((tr ++ [.received x m]) ++ pre) e currentEstablished (by
          rcases allowed with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
          · cases noSample
          all_goals trivial)
      rw [← List.append_assoc, unchanged, ih preReaction preNoSamples]
  rw [show tr ++ .received x m :: es = (tr ++ [.received x m]) ++ es by simp,
    suffix, TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ beforeEstablished trivial]

open TcpLayerTopFrame in
/-- Exact native RTT retention transports the timeout relation and estimator
containment through an established receive and its sample-free reaction. -/
theorem rto_sync_receive_react_no_sample {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es, ReactEntry e) (noSamples : ∀ e ∈ es, e.isRtt = false)
    (native : row.rtt = c.rtt)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    let logged := procInc inc (.received x m :: es)
    Fld.holds deviceMtu lwB lwE l' nm' row logged .rto_sync ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate := by
  have observation : rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: es)).agreed
        (entries (procInc inc (.received x m :: es)).log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [procInc_entries]
    exact rtoAfter_receive_react_no_sample tcpEndpointConfig.rto inc.agreed
      (entries inc.log) x m es beforeEstablished
      (by rw [proj_append]; exact afterEstablished) reaction noSamples
  constructor
  · dsimp only [Fld.holds]
    intro _
    rw [procInc_entries] at observation ⊢
    rw [native]
    exact TcpLayerRtoWhole.stored_kept observation
      (List.forall_mem_cons.mpr ⟨rfl, noSamples⟩) (matched.rto_sync four)
  · rw [observation, native]
    exact contained

#print axioms rtoAfter_receive_react_no_sample
#print axioms rto_sync_receive_react_no_sample

/-- `ack_owed_read` after an arrival and its reaction, which sends and receives nothing: an
arrival whose reply is not withheld leaves ACK credit (RFC 5681 section 4.2). One whose reply
the pacing withheld gives none, and leaves the ACK owed as it was on the row `before`. -/
theorem ackOwedRead_procInc_of {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) (hes : ∀ e ∈ es, ReactEntry e)
    {before : conn.Conn Bf Rn}
    (held : TcpLayerTopFrame.Fld.ack_owed_read.holds deviceMtu lwB lwE l nm before inc)
    (four : HasFourTuple before.state) (notSent : before.state ≠ .SynSent)
    (replies : x.replyWithheld = true →
      (owedReplies inc.agreed (inc.proto ++ [.received x] ++ proj es)).any Reply.isAck = false →
      (owedReplies inc.agreed inc.proto).any Reply.isAck = false)
    (kept : x.replyWithheld = true → row.ack_owed = before.ack_owed) :
    TcpLayerTopFrame.Fld.ack_owed_read.holds deviceMtu lwB lwE l nm row
      (TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)) := by
  intro _ _ owed h0 noAck
  rw [proto_procInc] at h0 noAck
  change (ackAllowance inc.agreed (inc.proto ++ [.received x] ++ proj es)).1 = 0 at h0
  change (owedReplies inc.agreed (inc.proto ++ [.received x] ++ proj es)).any Reply.isAck = false
    at noAck
  have hcw := cwndOnly_proj hes
  cases withheld : x.replyWithheld
  · have := TcpLayerTopInv.ackAllowance_received_quiet_pos inc.agreed
      inc.proto (proj es) x withheld (fun e he => by
        obtain ⟨t, rfl⟩ := hcw e he
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
    omega
  · have quiet : ∀ q, CwndOnly q → ackAllowance inc.agreed (inc.proto ++ [.received x] ++ q) =
        ackAllowance inc.agreed inc.proto := by
      intro q hq
      induction q using List.reverseRecOn with
      | nil =>
        rw [List.append_nil]
        unfold ackAllowance
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [withheld, ↓reduceIte]
      | append_singleton q e ih =>
        have before := ih (fun e' h => hq e' (List.mem_append_left _ h))
        obtain ⟨t, rfl⟩ := hq e (by simp)
        rw [← List.append_assoc]
        unfold ackAllowance at before ⊢
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact before
    have since := held four notSent ((kept withheld).symm.trans owed)
      (by rw [← quiet _ hcw]; exact h0) (replies withheld noAck)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    refine TcpLayerTopInv.readSinceAck_append (fun e member => ?_) since
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · rcases hes e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- `ka_owed_rxs_due` after a `.process` arrival and its reaction: `alive_sync`
forces `probes_unanswered = 0`, since `keepAlivesUnanswered` clears on `.received x`. -/
theorem kaOwedRxsDue_of_alive_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hact : x.d.action = .process) (hes : ∀ e ∈ es, ReactEntry e)
    (halive : TcpLayerTopFrame.Fld.alive_sync.holds deviceMtu lwB lwE l nm row
      (procInc inc (Entry.received x m :: es))) :
    TcpLayerTopFrame.Fld.ka_owed_rxs_due.holds deviceMtu lwB lwE l nm row
      (procInc inc (Entry.received x m :: es)) := by
  intro hft _ _ hpos
  have h1 := (halive hft).1
  have h0 : keepAlivesUnanswered (procInc inc (Entry.received x m :: es)).agreed
      (entries (procInc inc (Entry.received x m :: es)).log) = 0 := by
    rw [procInc_entries]
    have base : keepAlivesUnanswered (procInc inc (Entry.received x m :: es)).agreed
        (entries inc.log ++ [Entry.received x m]) = 0 := by
      unfold keepAlivesUnanswered
      rw [prefixes_append_singleton, List.foldl_append]
      simp [hact]
    have aux : ∀ p : List (Entry Msg), (∀ e ∈ p, ReactEntry e) →
        keepAlivesUnanswered (procInc inc (Entry.received x m :: es)).agreed
          ((entries inc.log ++ [Entry.received x m]) ++ p) = 0 := by
      intro p hp
      induction p using List.reverseRecOn with
      | nil => rwa [List.append_nil]
      | append_singleton w e ih =>
        have hw : ∀ u ∈ w, ReactEntry u := fun u hu => hp u (List.mem_append_left [e] hu)
        have he := hp e (List.mem_append_right _ List.mem_cons_self)
        rw [← List.append_assoc]
        have := ih hw
        unfold keepAlivesUnanswered at this ⊢
        rw [prefixes_append_singleton, List.foldl_append]
        rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          simpa using this
    simpa using aux es hes
  rw [h0] at h1
  omega

end TcpLayerTopDataGeneralGoAckObs
