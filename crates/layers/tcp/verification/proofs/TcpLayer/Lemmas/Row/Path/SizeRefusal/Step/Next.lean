import RfcFormTcpCalls.HostSackedSkip
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Host.Reopens
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Input.Observers
import TcpLayer.Lemmas.Late.AnsweredKept

/-! # The connection's last log after a lowering size refusal

A size refusal whose limit `L` lowers the send MSS logs, at time `t`, the
call `pathLimited nm pair t L tx more false` (IP's refusal, then the
reduction, RFC 1191 section 6.4, RFC 8201 section 5.4) and, when a congestion
state is in force, the congestion record of the SMSS it leaves. The
connection's last log `inc` becomes `sizeNext inc t L current`: its own events
gain IP's refusal, the reduction and the record. These lemmas read that log: its entries, its protocol events (the
reduction alone) and the protocol readings the reduction leaves alone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The connection's last log after the reduction and its congestion record. -/
def sizeNext (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) : Inc Msg :=
  extendOwn inc ((sizeReductionHostTags inc.pair t L current).map Tagged.ev)

/-- The calls a lowering size refusal logs: the path reduction, then the
congestion record when there is one. -/
def sizeCalls (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat) (tx : Tx)
    (more : SendMore) (current : Option CongestionVars) : List (CallsEv Msg) :=
  .pathLimited nm pair t L tx more false ::
    (sizeCongestionTail t current).map (fun entry => .host (.conn nm ⟨none, none, .entry entry⟩))

theorem sizeCalls_hostLog (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
    (tx : Tx) (more : SendMore) (current : Option CongestionVars) :
    toHostLog (sizeCalls nm pair t L tx more current) =
      (sizeReductionHostTags pair t L current).map (HostEv.conn nm) := by
  cases current <;> rfl

theorem sizeCalls_sendsNoText (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
    (tx : Tx) (more : SendMore) (current : Option CongestionVars) :
    SendsNoText (sizeCalls nm pair t L tx more current) := by
  cases current <;> rfl

theorem sizeCalls_time (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) (t L : Nat)
    (tx : Tx) (more : SendMore) (current : Option CongestionVars) :
    ∀ e ∈ sizeCalls nm pair t L tx more current, e.time = some t := by
  intro e member
  cases current <;>
    simp only [sizeCalls, sizeCongestionTail, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.mem_cons, List.not_mem_nil, or_false] at member
  · subst e; rfl
  · rcases member with rfl | rfl <;> rfl

theorem sizeNext_agreed (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    (sizeNext inc t L current).agreed = inc.agreed := rfl

theorem sizeNext_pair (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    (sizeNext inc t L current).pair = inc.pair := rfl

theorem sizeNext_rebuilt (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    (sizeNext inc t L current).own.any Ev.isRebuilt = inc.own.any Ev.isRebuilt := by
  cases current <;>
    simp [sizeNext, extendOwn, sizeReductionHostTags, sizeCongestionTail, List.any_append,
      Ev.isRebuilt]

/-- The suffix IP's refusal, the reduction and its record add to the log's
entries. -/
def sizeSuffix (t L : Nat) (current : Option CongestionVars) : List (Entry Msg) :=
  sizeTagEntries t L current

theorem sizeNext_entries (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    entries (sizeNext inc t L current).log = entries inc.log ++ sizeSuffix t L current := by
  change entries (inc.carried ++ (inc.own ++ _)) = _
  rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append, sizeReductionHostTags_entries]
  rfl

theorem sizeNext_entries_snoc (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    entries (sizeNext inc t L current).log =
      ((entries inc.log ++ [.sizeRefusal t L]) ++ [.wire (.pathMtuReduced t L)]) ++
        sizeCongestionTail t current := by
  rw [sizeNext_entries]
  simp [sizeSuffix, sizeTagEntries]

theorem sizeNext_proto (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    (sizeNext inc t L current).proto = inc.proto ++ [.pathMtuReduced t L] := by
  change proj (entries (inc.carried ++ (inc.own ++ _))) = _
  rw [← List.append_assoc]
  exact sizeReduction_proj inc.log inc.pair t L current

theorem sizeNext_log (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars) :
    (sizeNext inc t L current).log = inc.log ++ (sizeSuffix t L current).map Ev.entry := by
  change inc.carried ++ (inc.own ++ _) = (inc.carried ++ inc.own) ++ _
  rw [List.append_assoc]
  cases current <;> rfl

theorem sizeSuffix_cases {t L : Nat} {current : Option CongestionVars} {entry : Entry Msg}
    (member : entry ∈ sizeSuffix t L current) :
    entry = .sizeRefusal t L ∨ entry = .wire (.pathMtuReduced t L) ∨
      ∃ record, entry = .congestion t record := by
  cases current with
  | none =>
    simp only [sizeSuffix, sizeTagEntries, sizeCongestionTail, Option.toList_none, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second
    · exact Or.inl first
    · exact Or.inr (Or.inl second)
  | some c =>
    simp only [sizeSuffix, sizeTagEntries, sizeCongestionTail, Option.toList_some, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third
    · exact Or.inl first
    · exact Or.inr (Or.inl second)
    · exact Or.inr (Or.inr ⟨c, third⟩)

/-! ## Protocol readings the reduction leaves alone -/

section Reads

variable (inc : Inc Msg) (t L : Nat) (current : Option CongestionVars)

theorem sizeQuiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t L) := ⟨rfl, rfl⟩

theorem sizeNext_syns :
    ourSyns (sizeNext inc t L current).proto = ourSyns inc.proto ∧
    peerSyns (sizeNext inc t L current).proto = peerSyns inc.proto ∧
    crossingSyns (sizeNext inc t L current).proto = crossingSyns inc.proto := by
  rw [sizeNext_proto]
  exact TcpLayerTopDataGeneralGoSyns.syns_snoc_quiet _ _
    ⟨rfl, fun _ impossible => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome impossible).elim⟩

theorem sizeNext_established :
    established (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      established inc.agreed inc.proto := by
  rw [sizeNext_agreed, sizeNext_proto]
  unfold established
  rw [TcpProtoSpec.Progress.peerSyn_quiet (sizeQuiet t L),
    TcpProtoSpec.Progress.sndState_quiet (sizeQuiet t L)]

theorem sizeNext_settled :
    crossingOptionsSettled (sizeNext inc t L current).proto =
      crossingOptionsSettled inc.proto := by
  unfold crossingOptionsSettled
  rw [(sizeNext_syns inc t L current).1, (sizeNext_syns inc t L current).2.1]
  have ackRead : crossingAckSeen (sizeNext inc t L current).proto = crossingAckSeen inc.proto := by
    rw [sizeNext_proto]
    exact TcpProtoSpec.Progress.crossingAckSeen_quiet (sizeQuiet t L) _
  rw [ackRead]

theorem sizeNext_peerSyn :
    peerSyn (sizeNext inc t L current).proto = peerSyn inc.proto := by
  rw [sizeNext_proto]
  exact TcpProtoSpec.Progress.peerSyn_quiet (sizeQuiet t L) _

theorem sizeNext_rxs : rxs (sizeNext inc t L current).proto = rxs inc.proto := by
  rw [sizeNext_proto]
  exact TcpProtoSpec.Progress.rxs_quiet (sizeQuiet t L) _

theorem sizeNext_fields :
    let p := inc.proto
    let q := (sizeNext inc t L current).proto
    sndState inc.agreed q = sndState inc.agreed p ∧
      receiveState inc.agreed q = receiveState inc.agreed p ∧
      ourSyns q = ourSyns p ∧ peerSyns q = peerSyns p ∧
      ourFinAcked inc.agreed q = ourFinAcked inc.agreed p ∧
      peerFinSeq inc.agreed q = peerFinSeq inc.agreed p ∧
      lastAck inc.agreed q = lastAck inc.agreed p ∧ timeWait inc.agreed q = timeWait inc.agreed p ∧
      ended q = ended p ∧ owedReplies inc.agreed q = owedReplies inc.agreed p ∧
      pendingAbort inc.agreed q = false ∧
      phase inc.agreed q = phase inc.agreed p := by
  have fields := size_reduction_protocol_fields inc.agreed (entries inc.log ++ [.sizeRefusal t L])
    (sizeCongestionTail t current) t L (sizeCongestionTail_neutral t current)
  dsimp only at fields ⊢
  rw [proj_snoc_input] at fields
  have read : (sizeNext inc t L current).proto =
      proj ((entries inc.log ++ [.sizeRefusal t L]) ++ [.wire (.pathMtuReduced t L)] ++
        sizeCongestionTail t current) := by
    change proj (entries (sizeNext inc t L current).log) = _
    rw [sizeNext_entries_snoc]
  rw [read]
  exact fields

theorem sizeNext_snd :
    sndState (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      sndState inc.agreed inc.proto := (sizeNext_fields inc t L current).1

/-- A path reduction keeps every expiry answered. -/
theorem sizeNext_answered (answered : RetransmittedOnExpiry inc.agreed (entries inc.log)) :
    RetransmittedOnExpiry (sizeNext inc t L current).agreed (entries (sizeNext inc t L current).log) :=
  TcpLayerLetGo.answered_kept (sizeNext_entries inc t L current)
    (by cases current <;> simp [sizeSuffix, sizeTagEntries, sizeCongestionTail])
    (by rw [sizeNext_snd]; exact fun _ => id) answered

theorem sizeNext_rcv :
    receiveState (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      receiveState inc.agreed inc.proto := (sizeNext_fields inc t L current).2.1

theorem sizeNext_phase :
    phase (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      phase inc.agreed inc.proto := (sizeNext_fields inc t L current).2.2.2.2.2.2.2.2.2.2.2

theorem sizeNext_ended :
    ended (sizeNext inc t L current).proto = ended inc.proto :=
  (sizeNext_fields inc t L current).2.2.2.2.2.2.2.2.1

theorem sizeNext_replies :
    owedReplies (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      owedReplies inc.agreed inc.proto := (sizeNext_fields inc t L current).2.2.2.2.2.2.2.2.2.1

theorem sizeNext_sentAcks :
    sentAcks (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      sentAcks inc.agreed inc.proto := by
  rw [sizeNext_proto, sizeNext_agreed]
  unfold sentAcks
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  rfl

theorem sizeNext_allowance :
    ackAllowance (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      ackAllowance inc.agreed inc.proto := by
  rw [sizeNext_proto, sizeNext_agreed]
  unfold ackAllowance
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  rfl

theorem sizeNext_ts :
    tsState (sizeNext inc t L current).agreed (sizeNext inc t L current).proto =
      tsState inc.agreed inc.proto := by
  rw [sizeNext_proto, sizeNext_agreed]
  unfold tsState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  rfl

theorem sizeNext_bytesSent :
    bytesSent (sizeNext inc t L current).proto = bytesSent inc.proto := by
  rw [sizeNext_proto]
  exact TcpProtoSpec.Progress.bytesSent_quiet (sizeQuiet t L) _

end Reads

end TcpLayerSizeRefusal
