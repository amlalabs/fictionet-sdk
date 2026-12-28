import UdpLayer.Effect.Pull
import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionConsumed
import UdpLayer.Top.ResolutionPrepare
import UdpLayer.Lemmas.Bridge
import UdpLayer.Inv.CallRel
import UdpLayer.Top.ResolutionFailed
import UdpLayer.Step.Pull
import RfcFormUdp.ResolutionReading

/-! Extending the UDP call history when a pull delivers a result and
takes the next recorded resolution debt into the result slot. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines Machines.Calls UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

open Udp.Host in
/-- Deliver the old result, then run the native scan on the cleared slot.
Both outcomes preserve the resolution-aware UDP call relation. -/
theorem ResolutionCallRel.pull_pending_ip_refusal {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged} {reason : Nr}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (pending : s.send_error = some reason) (now : U64) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    ∃ next es after tagged',
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now = ok (.Up report, next) ∧
      ResolutionCallRel mem c facts n next
        (l ++ ResolutionEvent.ordinary (.deliverError (ipSendRefusalOf reason)) :: es)
        (h ++ [.up (.record report)]) after tagged' ∧
      (es = [] ∨ es = [.refill]) ∧
      (next.send_error = none → ∀ packet ∈ after.pending, packet.resolution.isFailed = false) := by
  intro report
  let cleared : Udp X M P R AD := { s with send_error := none }
  let mid : RunWithResolution :=
    { q with udp := { q.udp with host := { q.udp.host with sent := q.udp.host.sent - 1 }, errors := [] } }
  let ev : ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf reason))
  let delivered := h ++ [.up (.record report)]
  obtain ⟨delivery, sim⟩ := deliver_pending_ip_refusal_sim mem related.sim pending
  have stepped : ResolutionEvent.step facts q ev mid :=
    ⟨related.agrees, related.agrees, trivial, delivery, rfl⟩
  have run := Rfc.Runs.snoc related.run stepped
  have read : udpResolutionReading.up (.record report)
      (.result (.sendError (.passedUp (ipSendRefusalOf reason)))) := by
    cases reason <;> rfl
  have kept := extend_kept related.kept (es := [ev]) (xs := [.up (.record report)])
    ⟨mid, run⟩ rfl rfl (.cons read .nil) .nil
  have history : ResolutionCallRel mem c facts n cleared (l ++ [ev]) delivered mid tagged :=
    related.same_send_queues (SameSendQueues.refl rows s.rows) run kept (by rw [ups_append]; exact sim) related.agrees rfl
  obtain ⟨next, es, after, tagged', scanned, result, events, clean⟩ := history.refill metaLaw payload rows
  refine ⟨next, es, after, tagged', ?_, ?_, events, clean⟩
  · rw [pull_ip_refusal_effect mem s now pending, scanned, Std.bind_ok]
  · simpa only [List.append_assoc, List.singleton_append, ev] using result

/-- A quiet pull can change sender selection and which datagrams wait. It leaves
the RFC trace and every tagged send in place. -/
theorem ResolutionCallRel.pull_nothing {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sendFacts : facts.sendFacts = sendFactsOf c) (now : U64)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Nothing, next)) :
    ResolutionCallRel mem c facts n next l h q tagged := by
  obtain ⟨p, after, native⟩ := pull_sim mem metaLaw payload rows related.sim now facts sendFacts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans run))
  obtain ⟨_, _, result⟩ := native.after
  obtain ⟨_, rfl⟩ := result.nothingRun rfl
  exact related.rewaits rows ((result.nothing rfl).rewaits rows) (by simpa only [List.append_nil] using result.sim)

/-- When the report slot is empty, an upward SEND refusal removes the
datagram the selected socket would send next. -/
theorem ResolutionCallRel.pull_unfit {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {x : Ab}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sendFacts : facts.sendFacts = sendFactsOf c) (now : U64)
    (emptySlot : s.send_error = none)
    (noDebt : ∀ packet ∈ q.pending, packet.resolution.isFailed = false)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Up x, next)) :
    ∃ events after tagged', ResolutionCallRel mem c facts n next (l ++ events) (h ++ [.up (.record x)]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, view⟩ := related.row_witness mem
  obtain ⟨p, result, native⟩ := pull_sim_from_rows mem metaLaw payload rows related.sim now facts view sendFacts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans run))
  obtain ⟨es, udp, proof, dequeue⟩ := native.after
  obtain ⟨mid, ⟨request, source, ended⟩, reason, _, _, _, retried, rfl, nextSim, consumed⟩ := dequeue emptySlot x rfl
  let ev : Udp.Host.Ev Msg :=
    refuseEv (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap request) request source ended reason
  have waits := related.rewaits rows (retried.rewaits rows) (retried.sim related.sim)
  obtain ⟨earlier, packet, later, _, position, key, finish⟩ := waits.consumed_send rows canonical consumed nextSim
  let after : Udp.Host.RunWithResolution :=
    { udp := { udp with sending := (earlier.map Prod.snd ++ later.map Prod.snd).map Udp.Host.PendingSend.taken }
      pending := earlier.map Prod.snd ++ later.map Prod.snd }
  have factual : ev.Factual facts q.udp := proof.factual ev List.mem_cons_self
  have steps := proof.steps
  change PullRun q.udp [ev] udp at steps
  have ordinary : Udp.Host.RunStep (Message := Msg) q.udp ev udp := by
    generalize hes : [ev] = es at steps
    cases steps with
    | none => cases hes
    | one e q' step =>
      obtain rfl := (List.cons.inj hes).1
      exact step
    | refill =>
      exact absurd (List.cons.inj hes).1 (refuseEv_ne_deliver _ _ _ _ _ _)
  · have kreq : packet.request = request := congrArg Udp.Host.Taken.req key
    have ksrc : packet.reportedSource = source := congrArg Udp.Host.Taken.source key
    have kend : packet.ended = ended := congrArg Udp.Host.Taken.ended key
    have actual : q.udp.sending =
        (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
          ⟨request, source, ended⟩ :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
      rw [← related.agrees, position, List.map_append, List.map_cons, key]
    have reindexed : Udp.Host.RunStep q.udp ev after.udp := by
      have hre := refuseEv_reindex ordinary actual
      rw [← List.map_append] at hre
      exact hre
    have occurrences : Udp.Host.pendingSendsStep q.udp.host ev q.pending after.pending := by
      rw [position]
      exact refuseEv_pending (by simp [Udp.Host.PendingSend.requestAndSource, kreq, ksrc]) kend
        (noDebt packet (by rw [position]; simp))
    have step : Udp.Host.ResolutionEvent.step facts q (.ordinary ev) after :=
      ⟨related.agrees, rfl, factual, reindexed, occurrences⟩
    have advanced := Rfc.Runs.snoc related.run step
    have kept := extend_kept related.kept ⟨after, advanced⟩ (xs := [.up (.record x)])
      (by
        change (refuseEv _ _ _ _ _).below.map Sum.inl ++ [] = _
        rw [(refuseEv_below _ _ _ _ _)]
        rfl)
      (by
        change (refuseEv _ _ _ _ _).above ++ [] = _
        rw [(refuseEv_above _ _ _ _ _)]
        rfl)
      (by
        change List.Forall₂ Udp.Host.udpResolutionReading.up [.record x] (ev.up ++ [])
        rw [List.append_nil]
        have visible : List.Forall₂ upRel [.record x] ev.up := by
          simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using proof.up
        exact visible.imp (fun a u reads => (udpReading_up_iff a u).2 reads))
      (by
        change List.Forall₂ _ _ ((refuseEv _ _ _ _ _).down ++ [])
        rw [(refuseEv_down _ _ _ _ _)]
        exact .nil)
    have handles : ∀ i, handlePort (ups (h ++ [.up (.record x)])) i = handlePort (ups h) i := by
      intro i
      rw [ups_append]
      change handlePort (ups h ++ [.record x]) i = _
      rw [handlePort_append]
    refine ⟨[.ordinary ev], after, earlier ++ later, ?_,
      fun stable => stable.ordinary step (fun r h => refuseEv_ne_deliver _ _ _ _ _ r h)⟩
    have finished := finish (l ++ [.ordinary ev]) _ handles (by simpa only [after, List.map_append] using advanced) kept
    simpa only [after, List.map_append] using finished

#print axioms ResolutionCallRel.pull_unfit

#print axioms ResolutionCallRel.pull_nothing
#print axioms ResolutionCallRel.pull_pending_ip_refusal

end UdpLayerTop
