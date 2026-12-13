import TcpProtoSpec.SendStream
import RfcFormTcpUniq
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 1 (`Handshake`), SYN-SENT: what the log holds before the peer's SYN

RFC 9293 §3.10.7.3 drops a segment that reaches a SYN-SENT connection in three
cases: an unacceptable ACK with RST set, a RST without an acceptable ACK, and a
segment with neither SYN nor RST. Before the peer's SYN is processed the log has
no timestamp state (`tsState_none_of_peerSyn_none`) and no peer SYN
(`peerSyn_none_of_synSent`) and, with no arrival taken, no receive state
(`receiveState_none_of_untaken`); no FIN of ours has gone (`fin_unsent_of_synSent`,
`fin_none_of_synSent`). A dropped segment is an arrival of class `RxQuiet`, so the
row's match after it comes from the frame
(`TcpLayerTopDataArriveRfcCore.rowMatchesInc_snoc_nonProcess_open`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDropRow

/-- No timestamp state exists before the peer's SYN is processed: TS.Recent
starts from the peer's SYN (RFC 7323 section 4.3). -/
theorem tsState_none_of_peerSyn_none (a : Agreed) :
    ∀ (p : List Event), peerSyn p = none → tsState a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro hps
    have hp := TcpLayerTopHandshakeSynSentOwed.peerSyn_none_of_snoc hps
    have ih' := ih hp
    unfold tsState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x =>
      have hx := TcpLayerTopHandshakeSynSentOwed.peerSyn_snoc_received_none hps
      simp [tsStep, rxEffect, hp, hx]
    | sent t => simp [tsStep]
    | _ => simp [tsStep]

/-- With no arrival taken there is no receive state: `receiveArrival` keeps the state for an
arrival not taken, and it starts at none. -/
theorem receiveState_none_of_untaken (a : Agreed) :
    ∀ (p : List Event), (∀ rx, Event.received rx ∈ p → rx.taken = false) →
      receiveState a p = none := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    intro h
    have ih' := ih (fun rx hr => h rx (List.mem_append_left _ hr))
    unfold receiveState at ih' ⊢
    rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
    cases e with
    | received x => simp [receiveStep, receiveArrival, h x (by simp)]
    | sent t => simp [receiveStep]
    | _ => simp [receiveStep]

theorem peerSyn_none_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synSent ∨ phase a p = .start) : peerSyn p = none := by
  cases hp : peerSyn p with
  | none => rfl
  | some r =>
    exfalso
    have h2 : phase a p = .synchronized ∨ phase a p = .synReceived := by
      unfold phase
      simp only [hp, Option.isSome_some, Bool.true_and]
      split <;> simp
    rcases h with h | h <;> rcases h2 with h2 | h2 <;> rw [h] at h2 <;> cases h2

/-- The incarnation of a SYN-SENT row has not processed the peer's SYN. -/
theorem peerSyn_none_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hss : row.state = .SynSent) (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    peerSyn inc.proto = none := by
  apply peerSyn_none_of_phase (a := inc.agreed)
  rw [hm.phase_eq]
  unfold rowPhase
  rw [hss]
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A SYN-SENT row cannot carry a sent FIN. -/
theorem fin_unsent_of_synSent {Bf Rn Secret : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolerance : Nat}
    (state : row.state = .SynSent) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (valid : ValidTraceUntimed cfgOf secret net tolerance inc.agreed inc.proto) :
    ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
  have peer := peerSyn_none_of_synSent state matched
  have fin := TcpProtoSpec.SendStream.ourFinSeq_none_of_peerSyn_none
    valid.2.2.2.2.2.2.2.2.2.2 (by rw [peer]; rfl)
  have four : HasFourTuple row.state := by rw [state]; trivial
  intro at' sent
  have recorded := (matched.fin_sent_iff four).1 at' sent
  rw [fin] at recorded
  cases recorded

#print axioms fin_unsent_of_synSent

/-- A live SYN-SENT row has no queued FIN either. A CLOSE before the peer's SYN
would have ended the incarnation. -/
theorem fin_none_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : row.state = .SynSent) (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (calls : UserCallsStateOk inc.agreed (entries inc.log) inc.start.isReopened)
    (closes : CloseCallOk inc.agreed (entries inc.log) inc.start.isReopened) :
    row.send.fin = .None := by
  by_contra hasFin
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨entry, member, close⟩ := List.any_eq_true.mp ((matched.fin_called_iff four).mp hasFin)
  have found : ∃ i time : Nat, (entries inc.log)[i]? = some (Entry.user time .close) := by
    obtain ⟨i, indexed⟩ := List.mem_iff_getElem?.mp member
    cases entry <;> simp [Entry.closeCall] at close
    case user time call =>
      cases call <;> simp [Entry.closeCall] at close
      exact ⟨i, time, indexed⟩
  obtain ⟨i, time, indexed⟩ := found
  let trace := entries inc.log
  have before : (trace.take i, Entry.user time .close) ∈ prefixes trace := by
    have taken : trace.take (i + 1) = trace.take i ++ [.user time .close] := by
      rw [List.take_add_one, indexed, Option.toList_some]
    have inPrefix : (trace.take i, Entry.user time .close) ∈ prefixes (trace.take (i + 1)) := by
      rw [taken, TcpLayerTopHandshakeUserTrace.prefixes_snoc]
      simp
    have extended := TcpProtoSpec.SendStream.prefixes_append _ (trace.drop (i + 1)) inPrefix
    simpa only [List.take_append_drop] using extended
  have prefixPeer : peerSyn (proj (trace.take i)) = none := by
    have fullPeer := peerSyn_none_of_synSent state matched
    have traceSplit : inc.proto = proj (trace.take i) ++ proj (trace.drop i) := by
      rw [← TcpProtoSpec.SendStream.proj_append, List.take_append_drop]
      rfl
    rw [traceSplit] at fullPeer
    unfold peerSyn rxs at fullPeer ⊢
    rw [List.filterMap_append, List.find?_append] at fullPeer
    cases foundPeer : (List.filterMap Event.rx? (proj (trace.take i))).find? _ with
    | none => rfl
    | some p => simp [foundPeer] at fullPeer
  have phase := TcpLayerTopHandshakeSynSentOwed.phase_ne_synced_of_peerSyn_none
    (a := inc.agreed) prefixPeer
  have live := (calls _ before).1
  have later := (matched.no_pending_obl.2.2.2.2.1 i time indexed live phase).1
  obtain ⟨j, t, _, closed⟩ := (closes.2 i time indexed live phase).1 later
  have recorded : Event.closed t .userClose ∈ inc.proto :=
    List.mem_filterMap.mpr ⟨.wire (.closed t .userClose), List.mem_of_getElem? closed, rfl⟩
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp recorded
  have endedTrace : ended inc.proto = true := by
    unfold ended
    exact List.any_eq_true.mpr ⟨(inc.proto.take k, .closed t .userClose),
      TcpProtoSpec.HostCalls.Uniq.mem_withPrefix_of_getElem? inc.proto at_, rfl⟩
  rw [matched.not_ended] at endedTrace
  cases endedTrace

#print axioms fin_none_of_synSent

end TcpLayerTopHandshakeSynSentDropRow
