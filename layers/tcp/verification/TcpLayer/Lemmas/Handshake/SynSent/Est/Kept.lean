import TcpLayer.Lemmas.OurSynsWs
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
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Log.ReleasedIn

/-! # SYN-SENT `<SYN,ACK>`: the log reads the swapped `Agreed` keeps (`TcpLayerTopHandshakeSynSentEstKept`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: the record of a SYN-SENT
row takes the `<SYN,ACK>` (`.received x`, processed) and its reaction
entries (`estBurst`: an RTT sample, the congestion values, an urgent
report), and from then on the log is read under the `Agreed` the peer's
`<SYN,ACK>` fixes (`synAckInc`).

`synAck_fieldKept`: each field `synAckKept` lists holds of the
new record for every row it held of before (`FieldKept`), given the facts
of the SYN-SENT log the old row's match and the trace give: no segment
processed yet (`NoProc`), no passive OPEN in force, no FIN of ours sent, the
SYN,ACK leaves no CLOSING log, and the acknowledged stream offset is
unchanged (`ackedStreamOffset_synAck`: SEG.ACK acknowledges only our SYN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim TcpLayerTopHandshakeIcmpTrace
  TcpLayerTopHandshakeTickTrace
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received sndState_agreed_noProc
  receiveState_none_of_noProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstKept

/-! ## The record after the `<SYN,ACK>` -/

/-- The record `inc` after the `<SYN,ACK>` `x` and its reactions, read under `a'`. -/
def synAckInc (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) (rtt : Option Nat)
    (cg : CongestionVars) (urg : Option Nat) : Inc Msg :=
  { inc with agreed := a', own := inc.own ++ (estBurst Msg x m rtt cg urg).map TcpProtoSpec.Ev.entry }

section
variable {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
  {cg : CongestionVars} {urg : Option Nat}

@[simp] theorem synAckInc_agreed : (synAckInc inc a' x m rtt cg urg).agreed = a' := rfl
@[simp] theorem synAckInc_start : (synAckInc inc a' x m rtt cg urg).start = inc.start := rfl
@[simp] theorem synAckInc_pair : (synAckInc inc a' x m rtt cg urg).pair = inc.pair := rfl
@[simp] theorem synAckInc_carried : (synAckInc inc a' x m rtt cg urg).carried = inc.carried := rfl

theorem entries_map_entry (xs : List (Entry Msg)) :
    entries (xs.map TcpProtoSpec.Ev.entry) = xs := by
  induction xs with
  | nil => rfl
  | cons e rest ih => simp [entries, ih]

theorem synAckInc_entries :
    entries (synAckInc inc a' x m rtt cg urg).log = entries inc.log ++ estBurst Msg x m rtt cg urg := by
  show entries (inc.carried ++ (inc.own ++ _)) = entries (inc.carried ++ inc.own) ++ _
  rw [← List.append_assoc, HostCalls.Uniq.entries_append, entries_map_entry]

theorem synAckInc_proto :
    (synAckInc inc a' x m rtt cg urg).proto = inc.proto ++ [.received x] := by
  show proj (entries (synAckInc inc a' x m rtt cg urg).log) = proj (entries inc.log) ++ _
  rw [synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.estBurst_proj]

end

/-- A SYN-SENT row has sent no SYN,ACK (`syn_ack_ts_stamps`), and the SYN,ACK it takes sends
none, so the field holds for any row and Agreed after it. -/
theorem synAck_syn_ack_ts_stamps {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent) :
    TcpLayerTopFrame.Fld.syn_ack_ts_stamps.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ s hf
  rw [synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx] at hf
  exact ((hm.syn_ack_ts_stamps (by rw [hst]; trivial) s hf).1 hst).elim

/-! ## Readings of the log with the burst appended -/

section
variable {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) (rtt : Option Nat)
  (cg : CongestionVars) (urg : Option Nat)

theorem settings_estBurst (d : Settings) :
    Settings.read d (tr ++ estBurst M x m rtt cg urg) = Settings.read d tr := by
  simp only [Settings.read, TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst]

theorem urgentEndOffset_estBurst :
    urgentEndOffset (tr ++ estBurst M x m rtt cg urg) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [prefixes_append, List.foldl_append]
  cases rtt <;> cases urg <;> simp [estBurst, prefixes, prefixesAux]

end

theorem listening_false_of_listens {L : List (TcpProtoSpec.Ev Msg)} (h : listens L = false) :
    listening (entries L) = false := by
  cases hl : listening (entries L)
  · rfl
  · unfold listening at hl
    simp only [Bool.and_eq_true] at hl
    have h2 : listens L = true := hl.1.1.1
    rw [h] at h2
    cases h2

theorem listening_estBurst_false {L : List (TcpProtoSpec.Ev Msg)} (h : listens L = false)
    (x : Rx) (m : RecvMore) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    listening (entries L ++ estBurst Msg x m rtt cg urg) = false := by
  cases hl : listening (entries L ++ estBurst Msg x m rtt cg urg)
  · rfl
  · unfold listening at hl
    rw [TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst] at hl
    simp only [Bool.and_eq_true] at hl
    have h2 : listens L = true := hl.1.1.1
    rw [h] at h2
    cases h2

theorem crossingSyns_of_snoc_rx {p : List Event} {x : Rx}
    (h : crossingSyns (p ++ [.received x]) = false) : crossingSyns p = false := by
  simp only [crossingSyns, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx,
    TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.any_append, Bool.and_eq_false_iff,
    Bool.or_eq_false_iff] at h ⊢
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-! ## The acknowledged stream offset -/

theorem foldl_keep {α β : Type} (f : β → α → β) (b : β) :
    ∀ (xs : List α), (∀ y ∈ xs, ∀ acc, f acc y = acc) → xs.foldl f b = b
  | [], _ => rfl
  | y :: ys, h => by
    rw [List.foldl_cons, h y List.mem_cons_self b]
    exact foldl_keep f b ys (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- No octet is acknowledged while no segment has been processed. -/
theorem ackedStreamOffset_zero_of_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    ackedStreamOffset a p = 0 := by
  unfold ackedStreamOffset
  apply foldl_keep
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  have hc : ((sndState a q).iss.isSome &&
      lt32 (sndState a q).una (sndStep a (sndState a q) (q, e)).una) = false := by
    cases e with
    | received r =>
      have hne := noProc_snoc_received hq
      have hb : (r.d.action == .process) = false := beq_false_of_ne hne
      simp [sndStep, hb, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
    | sent t =>
      cases hi : (sndState a q).iss with
      | none => simp
      | some i =>
        simp only [sndStep, hi]
        split <;> simp [TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
    | _ => simp [sndStep, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  dsimp only
  simp [hc]

theorem sub_succ_toNat (u : UInt32) : (u + 1 - u).toNat = 1 := by
  have hu := u.toNat_lt
  rw [UInt32.toNat_sub, UInt32.toNat_add]
  simp only [UInt32.toNat_one]
  omega

theorem lt32_succ (u : UInt32) : lt32 u (u + 1) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [sub_succ_toNat]

/-- A `<SYN,ACK>` whose SEG.ACK acknowledges only our SYN (SND.UNA = ISS,
SND.NXT = ISS + 1, SEG.ACK = ISS + 1) acknowledges no stream octet, under
either `Agreed`. -/
theorem ackedStreamOffset_synAck {a a' : Agreed} {p : List Event} {x : Rx}
    (hnp : NoProc p) (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hsa : (sndState a p).synAcked = false)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1) :
    ackedStreamOffset a' (p ++ [.received x]) = ackedStreamOffset a p := by
  have hs : sndState a' p = sndState a p := (sndState_agreed_noProc a a' p hnp).symm
  have hiss' : (sndState a' p).iss.isSome = true := by rw [hs, hiss]; rfl
  have hafter := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack a' p x hact
    hackf hiss'
  rw [TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received,
    ackedStreamOffset_zero_of_noProc a hnp, ackedStreamOffset_zero_of_noProc a' hnp]
  dsimp only at hafter ⊢
  rw [hafter]
  simp [hs, hak, hnxt, hsa, hiss, lt32_succ, le32, sub_succ_toNat]

/-! ## Kept fields -/

/-- The fields `synAckKept` lists hold of the record after the `<SYN,ACK>`
for every row they held of before. -/
theorem synAck_fieldKept {nm : Nat} {l es : List (CallsEv Msg)} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hnp : NoProc inc.proto)
    (hact : x.d.action = .process)
    (hlisten : listens inc.log = false)
    (hfin : ourFinSeq inc.proto = none)
    (hclose : peerFinSeq a' (inc.proto ++ [.received x]) = none ∨
      activeClose a' (inc.proto ++ [.received x]) = false)
    (hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto) :
    ∀ f ∈ TcpLayerTopHandshakeSynSentEstStep.synAckKept,
      FieldKept deviceMtu f nm l (l ++ es) inc (synAckInc inc a' x m rtt cg urg) := by
  have hfa : ∀ (b : Agreed) (p : List Event), ourFinSeq p = none → ourFinAcked b p = false := by
    intro b p hp
    unfold ourFinAcked
    rw [hp]
  have hfs : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto := by
    unfold ourFinSeq
    rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hfin' : ourFinSeq (inc.proto ++ [.received x]) = none := hfs.trans hfin
  have hpf : peerFinSeq inc.agreed inc.proto = none := by
    unfold peerFinSeq
    rw [receiveState_none_of_noProc _ _ hnp]
    rfl
  have htw : timeWait a' (inc.proto ++ [.received x]) = timeWait inc.agreed inc.proto := by
    unfold timeWait
    rw [hfa _ _ hfin', hfa _ _ hfin]
    simp
  have hcl : closing a' (inc.proto ++ [.received x]) = closing inc.agreed inc.proto := by
    unfold closing
    rw [hpf]
    rcases hclose with hc | hc <;> rw [hc] <;> simp
  have hla : lastAck a' (inc.proto ++ [.received x]) = lastAck inc.agreed inc.proto := by
    unfold lastAck
    rw [hfin', hfin]
    simp
  have hfk : ourFinAcked a' (inc.proto ++ [.received x]) = ourFinAcked inc.agreed inc.proto := by
    rw [hfa _ _ hfin', hfa _ _ hfin]
  intro f hf
  simp only [TcpLayerTopHandshakeSynSentEstStep.synAckKept, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  intro Bf Rn bR bM eR eM lwB lwE row h
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- in_names
    simp only [Fld.holds] at h ⊢
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ h
  · -- not_ended
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, h, hact]
    rfl
  · -- not_awaiting_rst
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]
    rfl
  · -- not_pending_abort
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto, synAckInc_agreed]
    exact TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx a' _ x
  · -- no_abort_call
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.any_abortCall_estBurst]
    exact h
  · -- path_room
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto]
    intro e he t n hen
    rcases List.mem_append.mp he with he | he
    · exact h e he t n hen
    · simp only [List.mem_singleton] at he
      subst he
      rcases hen with h1 | h1 <;> cases h1
  · -- our_syns_ws
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto]
    exact h.append (TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx _ _)
  · -- settings_sync
    simpa only [Fld.holds, synAckInc_entries, nagleOn, cubicOn, r2Now, userTimeoutNow,
      keepAliveNow, reportsOn, diffservNow, ttlNow, settingsNow, settings_estBurst,
      openedPassively, TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst] using h
  · -- settings_reads
    simpa only [Fld.holds, synAckInc_entries, synAckInc_start, tsOfferSetting, challengeLimitNow,
      challengeIntervalNow, settingsNow, settings_estBurst,
      TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst] using h
  · -- pair_eq
    exact h
  · -- listening_eq
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_entries, listening_estBurst_false hlisten, ← h,
      listening_false_of_listens hlisten]
  · -- state_sync
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_agreed, synAckInc_proto, htw, hcl, hla, hfk]
    exact h
  · -- fin_called_iff
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.any_closeCall_estBurst]
    exact h
  · -- fin_sent_iff
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_proto, hfs]
    exact h
  · -- urgent_sync
    simp only [Fld.holds] at h ⊢
    rw [synAckInc_entries, urgentEndOffset_estBurst, synAckInc_agreed, synAckInc_proto, hoff]
    exact h
  · -- sent_le_now
    simpa only [Fld.holds, synAckInc_proto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]
      using h
  · intro four notTw hasFin released
    rw [synAckInc_entries]
    exact (h four notTw hasFin released).append rfl
  · -- invalid_ack_sync
    simp only [Fld.holds] at h ⊢
    intro hft rb k
    rw [synAckInc_proto, synAckInc_agreed, TcpLayerTopInv.invalidAckAt_snoc_agreed_of_peerSyn_none _ inc.agreed _ _ _
      (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp)]
    exact h hft rb k
  · -- passive_binding_sync: the record's last OPEN stays active
    have hl' : listens (synAckInc inc a' x m rtt cg urg).log = false := by
      simpa only [listens, synAckInc_entries, TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst]
        using hlisten
    simp only [Fld.holds] at h ⊢
    exact ⟨fun ht => absurd ht (by rw [hl']; decide), fun _ => h.2 hlisten⟩
  · -- release_orphaned: the SYN,ACK's entries hold no RELEASE
    simpa only [Fld.holds, TcpLayerLogReleased.releasedIn_eq_lastCall, synAckInc_entries,
      TcpLayerTopHandshakeEstRxTrace.lastCall_estBurst] using h

end TcpLayerTopHandshakeSynSentEstKept

#print axioms TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept
#print axioms TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck
