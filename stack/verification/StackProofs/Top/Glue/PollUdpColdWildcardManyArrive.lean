import StackProofs.Top.Glue.PollUdpArriveTxFrame
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveNative

/-! # Native UDP arrival while any number of cold wildcard sends are queued

Any returned `Udp.arrive` (a datagram for a tracked row or another row, an ICMP
report, a refusal, a silent drop, or a path probe notice) is one ordinary UDP
event. Every tracked wildcard keeps its row, index, phase, and octets. The
wildcard log and a pending local refusal stay as they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyArrive

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The same arrival on the state the ordinary run sees. -/
private theorem arrive_ordinaryState {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    (UdpTakes mem).arrive (coldWildcardOrdinaryState refusal s) now b =
      ok (a, coldWildcardOrdinaryState refusal next) := by
  cases refusal with
  | none => exact run
  | some _ => exact udp_arrive_with_send_error none run

/-- Read the receive-only changes and ordinary event of a native UDP arrival.
The report-slot invariant is transported separately on the same result. -/
theorem ColdWildcardManyBody.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) s q.res
      (ups (projectUdpHistory h)) n tagged tracked refusal)
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ (ev : Udp.Host.Ev Msg) (udp' : Udp.Host.Run),
      ev.Factual (effectiveConfigFacts facts₀ c₀ q.live) q.res.udp ∧
      Udp.Host.RunStep (Message := Msg) q.res.udp ev udp' ∧
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
      udp'.sending = q.res.udp.sending ∧ udp'.errors = q.res.udp.errors ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArriveRxOnly mem s next ∧ SameSendQueues mem s.rows next.rows ∧
      (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
      let q' := { q with res := { q.res with udp := udp' } }
      let l' := l ++ [.configured (.pull (.base (.ordinary ev)))]
      let h' := h ++ .below b :: answer a
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l' q' ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading l' h' ∧
      ColdWildcardManyBody mem (cfgWithLive c₀ q'.live) next q'.res
        (ups (projectUdpHistory h')) n tagged tracked refusal ∧
      (q.res.ReportSlotSound → q'.res.ReportSlotSound) := by
  have rows := udpRowsOkOfLawful storage.rows
  have rxOnly := udp_arrive_rxOnly_of_run rows run
  have sameTx := rxOnly.sameSendQueues rows
  have live := layerFactsOf_effective layerFacts q.live
  obtain ⟨before, reads⟩ := body.toNonTx
  rw [← coldWildcardOrdinaryState_rows refusal s] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨a', next0, native⟩ :=
    arrive_sim mem (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload) rows
      body.config.cfg_ok sim0 now b _ live.settings live.host_addresses live.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next', run', agree', _, sameCfg⟩ := arrive_sameNonTx rows agree0 native.arrive
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run'.symm.trans (arrive_ordinaryState refusal run)))
  obtain ⟨factual, step⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary ev) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, factual, step, result.pending _⟩
  have runs := Rfc.Runs.snoc runs
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (coldWildcardOrdinaryState refusal next) udp'
      (ups (projectUdpHistory (h ++ .below b :: answer a'))) n := by
    rw [projectUdpHistory_append, ups_append]
    have shadow := UdpNonTxBody.of_sim result.sim
    cases a' <;> exact shadow.with_state rows agree'.symm sameCfg
  obtain ⟨body, preserved⟩ := body.with_nonTx table sameTx rfl (by rw [rxOnly.fields]) rxOnly.sendError
  have sameErrors : udp'.errors = q.res.udp.errors := by
    rw [table.errs, before.errs, coldWildcardOrdinaryState_send_error rxOnly.sendError.1]
  exact ⟨ev, udp', factual, step, result.below, result.above, rfl, sameErrors,
    native.not_held, native.hands, rxOnly, sameTx, preserved, runs,
    kept_append_retained_arrival kept ⟨_, runs⟩ result.below result.above result.up result.down,
    body, fun sound => sound.ordinary resStep result.noDelivery⟩

/-- One native arrival on the table state. `ev` is the RFC event of the answer
`a` to the record `b`; `q` and `tagged` change only by that event. -/
theorem ColdWildcardManyTableState.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ (ev : Udp.Host.Ev Msg) (udp' : Udp.Host.Run),
      ev.Factual (effectiveConfigFacts facts₀ c₀ q.live) q.res.udp ∧
      Udp.Host.RunStep (Message := Msg) q.res.udp ev udp' ∧
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
      udp'.sending = q.res.udp.sending ∧ udp'.errors = q.res.udp.errors ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArriveRxOnly mem s next ∧ SameSendQueues mem s.rows next.rows ∧
      (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
      ColdWildcardManyTableState mem c₀ facts₀ n next
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) (h ++ .below b :: answer a)
        { q with res := { q.res with udp := udp' } } tagged tracked refusal wcLog := by
  obtain ⟨ev, out, factual, step, below, above, sending, errors, notHeld, hands, rx, sameQueues, keep,
    runs, kept, body, sound⟩ := st.body.arrive storage layerFacts st.run st.kept evidence run
  exact ⟨ev, out, factual, step, below, above, sending, errors, notHeld, hands, rx, sameQueues, keep,
    ⟨runs, kept, body.config.send_error, body, sound st.slotSound⟩⟩

/-- The whole relation over one actual native arrival, for any finite number of
tracked wildcards, none included, with or without a pending local refusal. -/
theorem coldWildcardMany_arrive_of_run {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ ev : Udp.Host.Ev Msg,
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArriveRxOnly mem s next ∧ SameSendQueues mem s.rows next.rows ∧
      (next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at) ∧
      (∀ t ∈ tracked, t.Kept mem s.rows next.rows) ∧
      ColdWildcardManyRel mem c₀ facts₀ n next
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) (h ++ .below b :: answer a)
        tracked refusal wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨ev, _, _, _, below, above, _, _, notHeld, hands, rxOnly, sameTx, kept, after⟩ :=
    st.arrive storage layerFacts evidence run
  exact ⟨ev, below, above, notHeld, hands, rxOnly, sameTx, rxOnly.sendError, kept, _, tagged, after⟩

end ColdWildcardManyArrive

#print axioms ColdWildcardManyTableState.arrive
#print axioms coldWildcardMany_arrive_of_run

end StackGlue.Poll
