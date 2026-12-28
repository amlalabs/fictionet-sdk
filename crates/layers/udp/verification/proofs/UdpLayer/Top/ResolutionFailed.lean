import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Lemmas.Sim.Refill
import UdpLayer.Top.ResolutionConsumed

/-! Apply a failure notice to the socket-indexed UDP call history. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

/-- The notice itself marks every datagram that waits for the lookup. The native
scan runs after this step and may move one debt into the report slot. -/
theorem ResolutionCallRel.mark_failure {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (token : U128) :
    ∃ marked after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem marked ∧
      ResolutionCallRel mem c facts n marked (l ++ [.notice (.failed token.val)])
        (h ++ [.failed token.val]) after tagged' := by
  let mark (packet : PendingSend) :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  let after := { q with pending := recordResolutionFailure token.val q.pending }
  obtain ⟨g, canonical, view⟩ := related.row_witness
  obtain ⟨marked, run, each, sim, sends⟩ := failed_v6_spec mem metaLaw rows related.sim view now token
  have step := ResolutionStep.failed q.pending token.val
  have committed : ResolutionEvent.step (Message := Msg) facts q (.notice (.failed token.val)) after :=
    ⟨related.agrees, step.keeps_taken.trans related.agrees, rfl, step⟩
  have log := Rfc.Runs.snoc related.run committed
  have sameUp : ups (h ++ [.failed token.val]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  have queues (i : Usize) := pendingAtRow_map i mark tagged
  refine ⟨{ s with rows := marked }, after, tagged.map fun entry => (entry.1, mark entry.2), run,
    .of_sends rows log (extend_kept related.kept (xs := [.failed token.val]) ⟨after, log⟩ rfl rfl .nil .nil)
      (by rw [sameUp]; exact sim) committed.2.1 ?_ (by rw [sameUp]; exact sends)
      (fun i _ => ?_) (fun entry member => ?_) fun i new inside read => ?_⟩
  · simp only [after, List.map_map, Function.comp_def, recordResolutionFailure, ← related.queueMap, mark]
  · rw [queues, canonical]
    exact (recordResolutionFailure_keeps_taken token.val _).symm
  · obtain ⟨old, actual, rfl⟩ := List.mem_map.mp member
    exact (related.tagPresent old actual).1
  · obtain ⟨old, was, failed⟩ := each.back inside read
    rw [queues]
    exact (related.waits i old inside was).failed metaLaw failed.marked

/-- The report scan takes one packet whose lookup failed out of the socket that
lost it, when the report slot is free. Afterwards a free slot means no failure
is left to report. -/
theorem ResolutionCallRel.refill {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    ∃ next es after tagged',
      Udp.queue_failed_v6 mem s = ok next ∧
      ResolutionCallRel mem c facts n next (l ++ es) h after tagged' ∧
      (es = [] ∨ es = [.refill]) ∧
      (next.send_error = none → ∀ packet ∈ after.pending, packet.resolution.isFailed = false) := by
  obtain ⟨g, canonical, view⟩ := related.row_witness
  obtain ⟨next, _, run, report, sim⟩ := queue_failed_v6_sim mem metaLaw payload rows related.sim view
  cases report with
  | full owed => exact ⟨s, [], q, tagged, run, by rwa [List.append_nil], .inl rfl, fun free => (owed free).elim⟩
  | clean none_failed =>
    exact ⟨s, [], q, tagged, run, by rwa [List.append_nil], .inl rfl, fun _ => related.no_debt mem none_failed⟩
  | @taken _ _ _ at_ _ old _ free owed consumed failed =>
    obtain ⟨earlier, packet, later, here, pending, _, finish⟩ := related.consumed_send rows canonical consumed sim
    obtain ⟨_, token, is, debt⟩ := failed _ (related.waits at_ old consumed.within consumed.read)
    obtain rfl := Option.some.inj (here.symm.trans is)
    let after : RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := q.udp.host.sent + 1 }
          sending := ((earlier ++ later).map Prod.snd).map PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := (earlier ++ later).map Prod.snd }
    have step : ResolutionEvent.step (Message := Msg) facts q .refill after := by
      refine ⟨related.agrees, rfl, ?_⟩
      change QueueResolutionError q.udp q.pending after.udp after.pending
      have sends := related.agrees.symm
      rw [pending] at sends ⊢
      simpa only [after, List.map_append] using
        QueueResolutionError.queue q.udp packet (earlier.map Prod.snd) (later.map Prod.snd) token debt
          (by rw [related.sim.errs, free]) sends
    have trace := Rfc.Runs.snoc related.run step
    have kept := extend_kept related.kept (es := [.refill]) (xs := []) ⟨after, trace⟩ rfl rfl .nil .nil
    rw [List.append_nil] at kept
    exact ⟨next, [.refill], after, earlier ++ later, run, finish _ h (fun _ => rfl) trace kept, .inr rfl,
      fun free => by rw [owed] at free; cases free⟩

/-- Apply the failure callback, taking a report debt only when the
existing send-result slot is free. -/
theorem ResolutionCallRel.failed {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (token : U128) :
    ∃ next after tagged' es,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok next ∧
      ResolutionCallRel mem c facts n next
        (l ++ ResolutionEvent.notice (.failed token.val) :: es) (h ++ [.failed token.val]) after tagged' ∧
      (es = [] ∨ es = [.refill]) ∧
      (next.send_error = none → ∀ packet ∈ after.pending, packet.resolution.isFailed = false) := by
  obtain ⟨_, _, _, run, mark⟩ := related.mark_failure metaLaw rows now token
  obtain ⟨next, es, after, tagged', scan, result, events, clean⟩ := mark.refill metaLaw payload rows
  exact ⟨next, after, tagged', es, run.trans scan,
    by simpa only [List.append_assoc, List.singleton_append] using result, events, clean⟩

#print axioms ResolutionCallRel.mark_failure
#print axioms ResolutionCallRel.refill
#print axioms ResolutionCallRel.failed

end UdpLayerTop
