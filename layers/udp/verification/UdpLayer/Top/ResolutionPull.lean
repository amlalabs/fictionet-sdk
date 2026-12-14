import UdpLayer.Lemmas.Bridge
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
  refine ⟨advanced, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, kept.below, tookBelow_append, List.nil_append]
    change _ ++ [] = _ ++ []
    rfl
  · rw [List.flatMap_append, kept.above, tookAbove_append, List.nil_append]
    change _ ++ [] = _ ++ []
    rfl
  · change List.Forall₂ udpResolutionReading.up (ups (h ++ [.up (.record x)]))
      ((l ++ [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]).flatMap ResolutionEvent.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append kept.up (.cons read .nil)
  · change List.Forall₂ udpResolutionReading.down (downs (h ++ [.up (.record x)]))
      ((l ++ [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]).flatMap ResolutionEvent.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append kept.down .nil

open Udp.Host in
/-- The queue of one socket, in the order its datagrams entered UDP. -/
def pendingAtRow (i : Usize) (tagged : List (Usize × PendingSend)) : List PendingSend :=
  tagged.filterMap fun entry => if entry.1 = i then some entry.2 else none

open Udp.Host in
/-- The first packet of a socket comes from its occurrence in the tagged
history. Equal packets in other sockets cannot select that occurrence. -/
theorem pendingAtRow_head_position {i : Usize} {tagged : List (Usize × PendingSend)}
    {packet : PendingSend} (head : (pendingAtRow i tagged).head? = some packet) :
    ∃ pre post, tagged = pre ++ (i, packet) :: post ∧ pendingAtRow i pre = [] ∧
      (tagged.map Prod.snd)[pre.length]? = some packet := by
  unfold pendingAtRow at head
  rw [List.head?_filterMap, List.findSome?_eq_some_iff] at head
  obtain ⟨pre, ⟨row, entry⟩, post, split, selected, earlier⟩ := head
  dsimp only at selected
  split at selected
  · rename_i sameRow
    subst row
    cases Option.some.inj selected
    refine ⟨pre, post, split, ?_, ?_⟩
    · unfold pendingAtRow
      apply List.filterMap_eq_nil_iff.mpr
      exact earlier
    · rw [split, List.map_append, List.getElem?_append_right (by simp), List.length_map,
        Nat.sub_self]
      rfl
  · cases selected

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
    (tracked : ResolutionHeads mem rows count (fun i => (pendingAtRow i tagged).head?))
    (inside : index.val < count.val)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows index = ok (some sock))
    (failed : sock.wait_v6 = .Failed) (nonempty : sock.tx.len ≠ 0#usize)
    {l : List (ResolutionEvent Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    {before : RunWithResolution} {cleared : Run} {popped : TxPop}
    {reason : StackBoundary.SendRefusal} {x : Ab}
    (run : Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l before)
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l h)
    (agrees : before.agrees)
    (delivered : RunStep (Message := Msg) before.udp (.deliverError reason) cleared)
    (room : cleared.errors = [])
    (removed : cleared.sending = popped.pre ++ (popped.req, popped.rep) :: popped.post)
    (queueMap : tagged.map Prod.snd = before.pending)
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
    (popped.pre ++ popped.post).Perm next.udp.sending := by
  obtain ⟨packet, head, status⟩ := tracked index sock inside row nonempty
  change (pendingAtRow index tagged).head? = some packet at head
  obtain ⟨earlierRows, _, _, _, position⟩ := pendingAtRow_head_position head
  rw [queueMap] at position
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
    rw [(runStep_deliverError_iff.mp delivered).sending, ← agrees, partition,
      List.map_append, List.map_cons, selectedPair]
  have reordered : (popped.pre ++ popped.post).Perm (pop.pre ++ pop.post) := by
    apply (List.perm_cons (popped.req, popped.rep)).1
    have old := List.perm_middle (a := (popped.req, popped.rep)) (l₁ := popped.pre) (l₂ := popped.post)
    have aligned := List.perm_middle (a := (pop.req, pop.rep)) (l₁ := pop.pre) (l₂ := pop.post)
    rw [← removed] at old
    rw [← projected] at aligned
    exact old.symm.trans aligned
  obtain ⟨delivery, refill⟩ := pull_refill_resolution (popped := pop)
    delivered agrees room partition debt rfl rfl
  have sameSending : next.udp.sending = pop.pre ++ pop.post := List.map_append
  rw [← sameSending] at reordered
  refine ⟨?_, ?_, reordered⟩
  · simpa only [events, List.append_assoc, List.singleton_append, List.map_append, pending, next,
      pop, pre, post, occurrence] using Rfc.Runs.snoc (Rfc.Runs.snoc run delivery) refill
  · exact pull_refill_kept run kept delivery refill read

#print axioms pull_refill_kept
#print axioms pull_refill_history

end UdpLayerTop
