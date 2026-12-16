import StackProofs.Top.Glue.PollUdpArriveTxFrame
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalBody
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative

/-! # Native UDP arrival while a cold wildcard send is queued

Any returned `Udp.arrive` (a datagram for the tracked row or another row, an
ICMP report, a refusal, a silent drop, or a path probe notice) is one ordinary
UDP event. The tracked occurrence keeps its row, position, phase and log. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardArrival

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The queued cold wildcard over one actual native arrival. `ev` is the RFC
event of the answer `a` to the record `b`; nothing is taken from above. -/
theorem coldWildcardAdmission_arrive_of_run {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent} {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (st : ColdWildcardTableState mem c₀ facts₀ n s l h q tagged occ pos phase wcLog)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ (ev : Udp.Host.Ev Msg) (udp' : Udp.Host.Run),
      ev.Factual (effectiveConfigFacts facts₀ c₀ q.live) q.res.udp ∧
      Udp.Host.RunStep (Message := Msg) q.res.udp ev udp' ∧
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
      udp'.sending = q.res.udp.sending ∧ udp'.errors = q.res.udp.errors ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArriveRxOnly mem s next ∧ SameSendQueues mem s.rows next.rows ∧
      ColdWildcardTableState mem c₀ facts₀ n next
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) (h ++ .below b :: answer a)
        { q with res := { q.res with udp := udp' } } tagged occ pos phase wcLog := by
  have rows := udpRowsOkOfLawful storage.rows
  have rxOnly := udp_arrive_rxOnly_of_run rows run
  have live := layerFactsOf_effective layerFacts q.live
  obtain ⟨before, reads⟩ := st.body.toNonTx hPhase
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨a', next0, native⟩ :=
    arrive_sim mem (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload) rows
      st.body.config.cfg_ok sim0 now b _ live.settings live.host_addresses live.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next', run', agree', sameTx, sameCfg⟩ := arrive_sameNonTx rows agree0 native.arrive
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run'.symm.trans run))
  obtain ⟨factual, step⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary ev) { q.res with udp := udp' } :=
    ⟨st.body.agrees, st.body.agrees, factual, step, result.pending _⟩
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) next' udp'
      (ups (projectUdpHistory (h ++ .below b :: answer a'))) n := by
    rw [projectUdpHistory_append, ups_append]
    have shadow := UdpNonTxBody.of_sim result.sim
    cases a' <;> exact shadow.with_state (s' := next') rows agree'.symm sameCfg
  have body := st.body.with_nonTx hPhase table sameTx rfl
  exact ⟨ev, udp', factual, step, result.below, result.above, rfl,
    by rw [table.errs, before.errs, rxOnly.sendError.1],
    native.not_held, native.hands, rxOnly, sameTx,
    ⟨runs, kept_append_retained_arrival st.kept ⟨_, runs⟩ result.below result.above result.up result.down,
      body.config.send_error, body, st.slotSound.ordinary resStep result.noDelivery⟩⟩

end ColdWildcardArrival

#print axioms coldWildcardAdmission_arrive_of_run

end StackGlue.Poll
