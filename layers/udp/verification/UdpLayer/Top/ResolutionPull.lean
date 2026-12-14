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
/-- When the row reading identifies the removed occurrence, the native
refill appends both RFC steps and only one upward record. The failed
annotation comes from the selected row even when two requests are equal. -/
theorem pull_refill_history {X M P R AD : Type}
    (mem : memory.Memory X M P R AD)
    {facts : Facts} {rows : R} {count index : Usize} {sock : Socket M P}
    {heads : Usize → Option PendingSend}
    (tracked : ResolutionHeads mem rows count heads)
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
    (position : before.pending[popped.pre.length]? = heads index)
    (read : udpResolutionReading.up (.record x) (.result (.sendError (.passedUp reason)))) :
    let events := [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]
    let next : RunWithResolution :=
      { udp := { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                              sending := popped.pre ++ popped.post
                              errors := [.addressUnreachable6] }
        pending := before.pending.take popped.pre.length ++ before.pending.drop (popped.pre.length + 1) }
    Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) (l ++ events) next ∧
    Kept (formWithResolution Msg facts) udpResolutionReading (l ++ events) (h ++ [.up (.record x)]) := by
  intro events next
  obtain ⟨packet, head, status⟩ := tracked index sock inside row nonempty
  rw [failed] at status
  obtain ⟨token, debt⟩ := status.failed_token
  rw [head] at position
  obtain ⟨within, selected⟩ := List.getElem?_eq_some_iff.mp position
  let pre := before.pending.take popped.pre.length
  let post := before.pending.drop (popped.pre.length + 1)
  have partition : before.pending = pre ++ packet :: post := by
    rw [← selected, ← List.drop_eq_getElem_cons within]
    exact (List.take_append_drop _ _).symm
  have projected : pre.map PendingSend.requestAndSource ++ packet.requestAndSource ::
      post.map PendingSend.requestAndSource = popped.pre ++ (popped.req, popped.rep) :: popped.post := by
    rw [← List.map_cons, ← List.map_append, ← partition]
    exact agrees.trans ((runStep_deliverError_iff.mp delivered).sending.symm.trans removed)
  have prefixLength : (pre.map PendingSend.requestAndSource).length = popped.pre.length := by
    simp [pre, Nat.min_eq_left (Nat.le_of_lt within)]
  obtain ⟨earlier, rest⟩ := List.append_inj projected prefixLength
  have later := (List.cons.inj rest).2
  obtain ⟨delivery, refill⟩ := pull_refill_resolution delivered agrees room partition debt earlier later
  refine ⟨?_, pull_refill_kept run kept delivery refill read⟩
  simpa only [events, List.append_assoc, List.singleton_append] using
    Rfc.Runs.snoc (Rfc.Runs.snoc run delivery) refill

#print axioms pull_refill_kept
#print axioms pull_refill_history

end UdpLayerTop
