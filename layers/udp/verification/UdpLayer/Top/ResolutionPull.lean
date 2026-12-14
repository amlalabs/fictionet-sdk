import UdpLayer.Lemmas.Bridge
import UdpLayer.Inv.CallRel
import UdpLayer.Top.ResolutionFailed
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.Sim.ResolutionHeads
import RfcFormUdp.ResolutionReading

/-! Extending the UDP call history when a pull delivers a result and
takes the next recorded resolution debt into the result slot. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines Machines.Calls UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

open Udp.Host in
theorem pull_refill_kept {facts : Facts}
    {l : List (ResolutionEvent Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    {before mid after : RunWithResolution} {reason : StackBoundary.SendRefusal} {x : Ab}
    (run : Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l before)
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l h)
    (deliver : ResolutionEvent.step (Message := Msg) facts before (.ordinary (.deliverError reason)) mid)
    (refill : ResolutionEvent.step (Message := Msg) facts mid .refill after)
    (read : udpResolutionReading.up (.record x) (.result (.sendError (.passedUp reason)))) :
    Kept (formWithResolution Msg facts) udpResolutionReading
      (l ++ [.ordinary (.deliverError reason), .refill]) (h ++ [.up (.record x)]) := by
  have afterRun := Rfc.Runs.snoc (Rfc.Runs.snoc run deliver) refill
  have advanced : (formWithResolution Msg facts).Allowed
      (l ++ [.ordinary (.deliverError reason), .refill]) :=
    ⟨after, by simpa only [List.append_assoc, List.singleton_append] using afterRun⟩
  exact extend_kept kept advanced rfl rfl (.cons read .nil) .nil

open Udp.Host in
/-- When the row reading identifies the removed occurrence, the native
refill appends both RFC steps and only one upward record. The failed
annotation comes from the selected row even when two requests are equal.
The native simulation may have split its unannotated send list at a
different equal request. The tails after removing either copy are
permutations, so the RFC history can remove the tracked occurrence. -/
theorem pull_refill_history {X M P R AD : Type}
    (mem : memory.Memory X M P R AD)
    {facts : Facts} {rows : R} {count index : Usize} {sock : Socket M P}
    {tagged : List (Usize × PendingSend)}
    (inside : index.val < count.val)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows index = ok (some sock))
    (failed : sock.wait_v6 = .Failed) (nonempty : sock.tx.len ≠ 0#usize)
    {l : List (ResolutionEvent Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    {before : RunWithResolution} {cleared : Run} {popped : TxPop}
    {c : Cfg} {s s' : Udp X M P R AD} {up : List Up'}
    {reason : StackBoundary.SendRefusal} {x : Ab}
    (rowsEq : s.rows = rows)
    (related : ResolutionCallRel mem c facts count s l h before tagged)
    (delivered : RunStep (Message := Msg) before.udp (.deliverError reason) cleared)
    (room : cleared.errors = [])
    (removed : cleared.sending = popped.pre ++ (popped.req, popped.rep) :: popped.post)
    (native : Sim mem c s'
      { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                     sending := popped.pre ++ popped.post
                     errors := [.addressUnreachable6] } up count)
    (selectedSend : ((pendingAtRow index tagged).head?).map PendingSend.requestAndSource =
      some (popped.req, popped.rep))
    (read : udpResolutionReading.up (.record x) (.result (.sendError (.passedUp reason)))) :
    ∃ occurrence, before.pending[occurrence]? = (pendingAtRow index tagged).head? ∧
    let events := [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]
    let pending := before.pending.take occurrence ++ before.pending.drop (occurrence + 1)
    let next : RunWithResolution :=
      { udp := { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                              sending := pending.map PendingSend.requestAndSource
                              errors := [.addressUnreachable6] }
        pending }
    Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) (l ++ events) next ∧
    Kept (formWithResolution Msg facts) udpResolutionReading (l ++ events) (h ++ [.up (.record x)]) ∧
    Sim mem c s' next.udp up count := by
  subst rows
  obtain ⟨packet, head, status⟩ := related.heads index sock inside row nonempty
  change (pendingAtRow index tagged).head? = some packet at head
  obtain ⟨earlierRows, _, _, _, position⟩ := pendingAtRow_head_position head
  rw [related.queueMap] at position
  refine ⟨earlierRows.length, position.trans head.symm, ?_⟩
  let occurrence := earlierRows.length
  change before.pending[occurrence]? = some packet at position
  intro events pending next
  rw [failed] at status
  obtain ⟨token, debt⟩ := status.failed_token
  rw [head] at selectedSend
  have selectedPair := Option.some.inj selectedSend
  obtain ⟨within, selected⟩ := List.getElem?_eq_some_iff.mp position
  let pre := before.pending.take occurrence
  let post := before.pending.drop (occurrence + 1)
  let pop := { popped with pre := pre.map PendingSend.requestAndSource
                           post := post.map PendingSend.requestAndSource }
  have partition : before.pending = pre ++ packet :: post := by
    rw [← selected, ← List.drop_eq_getElem_cons within]
    exact (List.take_append_drop _ _).symm
  have projected : cleared.sending = pop.pre ++ (pop.req, pop.rep) :: pop.post := by
    rw [(runStep_deliverError_iff.mp delivered).sending, ← related.agrees, partition,
      List.map_append, List.map_cons, selectedPair]
  have reordered : (popped.pre ++ popped.post).Perm (pop.pre ++ pop.post) := by
    apply (List.perm_cons (popped.req, popped.rep)).1
    have old := List.perm_middle (a := (popped.req, popped.rep)) (l₁ := popped.pre) (l₂ := popped.post)
    have aligned := List.perm_middle (a := (pop.req, pop.rep)) (l₁ := pop.pre) (l₂ := pop.post)
    rw [← removed] at old
    rw [← projected] at aligned
    exact old.symm.trans aligned
  obtain ⟨delivery, refill⟩ := pull_refill_resolution (popped := pop)
    delivered related.agrees room partition debt rfl rfl
  have sameSending : next.udp.sending = pop.pre ++ pop.post := List.map_append
  rw [← sameSending] at reordered
  have refilled := sim_sending_perm native reordered
  refine ⟨?_, ?_, refilled⟩
  · simpa only [events, List.append_assoc, List.singleton_append, List.map_append, pending, next,
      pop, pre, post, occurrence] using Rfc.Runs.snoc (Rfc.Runs.snoc related.run delivery) refill
  · exact pull_refill_kept related.run related.kept delivery refill read

open Udp.Host in
/-- Deliver the old result, then run the native scan on the cleared slot.
Both outcomes preserve the resolution-aware UDP call relation. -/
theorem ResolutionCallRel.pull_pending_ip_refusal {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged} {reason : Nr}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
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
  obtain ⟨delivery, sim, ipReport⟩ := deliver_pending_ip_refusal_sim mem related.sim pending
  have stepped : ResolutionEvent.step facts q ev mid :=
    ⟨related.agrees, related.agrees, trivial, delivery, rfl⟩
  have run := Rfc.Runs.snoc related.run stepped
  have read : udpResolutionReading.up (.record report)
      (.result (.sendError (.passedUp (ipSendRefusalOf reason)))) := by
    cases reason <;> rfl
  have kept := extend_kept related.kept (es := [ev]) (xs := [.up (.record report)])
    ⟨mid, run⟩ rfl rfl (.cons read .nil) .nil
  have history : ResolutionCallRel mem c facts n cleared (l ++ [ev]) delivered mid tagged := by
    refine ⟨run, kept, ?_, related.agrees, related.queueMap, related.heads, ?_, related.tailsReady,
      related.tagPresent, related.emptyReady⟩
    · change Sim mem c cleared mid.udp (ups (h ++ [.up (.record report)])) n
      rw [ups_append]
      exact sim
    · intro i socket inside slot
      change Row _ _ c mid.udp (ups (h ++ [.up (.record report)])) i socket
        ((pendingAtRow i tagged).map PendingSend.requestAndSource)
      rw [ups_append]
      exact row_congr (related.fifo i socket inside slot) rfl (by
        change handlePort (ups h ++ [.record report]) i = handlePort (ups h) i
        rw [handlePort_append])
  obtain ⟨next, scanned⟩ := queue_failed_resolution_returns mem rows history.sim
  obtain ⟨es, after, tagged', result, events⟩ := history.refill rows rfl scanned
  refine ⟨next, es, after, tagged', ?_, ?_, events, ?_⟩
  · change Udp.queue_failed_v6 mem { s with send_error := none } = ok next at scanned
    rw [pull_ip_refusal_effect mem s now pending ipReport, scanned, Std.bind_ok]
  · simpa only [List.append_assoc, List.singleton_append, ev] using result
  · intro emptySlot
    exact result.no_debt mem ((queue_failed_resolution_readback mem cleared next n history.sim.count scanned).2 emptySlot)

#print axioms pull_refill_kept
#print axioms pull_refill_history
#print axioms ResolutionCallRel.pull_pending_ip_refusal

end UdpLayerTop
