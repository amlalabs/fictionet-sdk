import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # A connection past SYN-SENT whose own SYN is not acknowledged took the peer's initial SYN

It came from LISTEN, or its SYNs crossed (RFC 9293 sections 3.10.7.2 and 3.10.7.3). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {deviceMtu : Aeneas.Std.U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem peerInitialSyn_of_unacked {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (valid : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto) (four : HasFourTuple row.state)
    (una : row.send.una = row.send.iss) (past : row.state ≠ .SynSent) :
    ∃ syn, peerInitialSyn inc.proto = some syn := by
  cases first : peerInitialSyn inc.proto with
  | some syn => exact ⟨syn, rfl⟩
  | none =>
    exfalso
    have plain : crossingSyns inc.proto = false := by
      cases crossed : crossingSyns inc.proto
      · rfl
      · obtain ⟨syn, is⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing crossed
        rw [first] at is; cases is
    have events : ∀ pe ∈ withPrefix inc.proto, EventOk net (cfgOf secret) inc.agreed pe := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := valid
      exact events
    by_cases unsent : ourSyns inc.proto = []
    · have notSync : phase inc.agreed inc.proto ≠ .synchronized := fun sync =>
        TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized valid matched.not_ended sync unsent
      have waits : phase inc.agreed inc.proto = .synReceived := by
        rw [matched.phase_eq] at notSync ⊢
        unfold rowPhase at notSync ⊢
        cases state : row.state <;> simp only [state] at notSync four past ⊢ <;> simp_all [HasFourTuple]
      have some_ : (peerSyn inc.proto).isSome = true := by
        unfold phase at waits
        split at waits
        · cases waits
        · split at waits
          · assumption
          · split at waits <;> cases waits
      obtain ⟨r, took⟩ := Option.isSome_iff_exists.mp some_
      have head := TcpLayerPeerFirstSyn.peerSyns_head events took
      rw [peerSyns_unsent events unsent (ourFinSeq_none_of_phase_synReceived waits), first] at head
      cases head
    · obtain ⟨s, inside⟩ := List.exists_mem_of_ne_nil _ unsent
      cases lacks : s.wsValues.isEmpty with
      | true =>
        obtain ⟨syn, is, -⟩ := matched.our_syns_ws.2.1 s inside lacks
        rw [first] at is; cases is
      | false =>
        obtain ⟨answers, -⟩ := matched.syn_unacked_syn_acks four una past plain s inside
        obtain ⟨p, q, x, split_, rfl⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns inside
        have sent := (events (p, .sent x) (by
          rw [split_]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid p q _)).2.2.2.2.2.2
        obtain ⟨-, ⟨-, -, -, -, -, -, -, -, scale, -⟩, -⟩ := sent
        obtain ⟨v, value⟩ := List.exists_mem_of_ne_nil x.seg.wsValues (by
          intro nil_; rw [nil_] at lacks; cases lacks)
        have had := TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append (q := Event.sent x :: q)
          ((scale v value).2.1 (by unfold Segment.isSynAck at answers; exact ((Bool.and_eq_true _ _).mp answers).2))
        rw [← split_] at had
        unfold peerInitialSynHas at had
        rw [first] at had
        cases had

end TcpLayerTopRowEmitRecords
