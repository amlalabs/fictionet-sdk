import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionCall
import UdpLayer.Top.ResolutionSameSends
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Step.Bind
import UdpLayer.Step.BindAt

/-! A bind may refresh SEND source checks on its chosen socket. The tagged
FIFO retains the same datagrams and what each waits for. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The event of a bind is a refused BIND, or one that bound a socket. -/
private theorem bind_event {event : Udp.Host.Ev Msg} {req : Udp.Host.BindRequest} (above : event.above = [.bind req]) :
    (∃ h f d places reply, event = .step (.bind h f d req places) reply) ∨
      ∃ h f d places port slot, event = .bound h f d req places port slot := by
  cases event with
  | step command reply => cases command <;> cases above; exact .inl ⟨_, _, _, _, _, rfl⟩
  | bound => cases above; exact .inr ⟨_, _, _, _, _, _, rfl⟩
  | _ => cases above

/-- A bind answered with `answer` in state `next` (`BindStep`) keeps the call
relation, whichever row it named: the history takes the request and the
answer. -/
theorem ResolutionCallRel.bind_step {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg))
    {g : Nat → List Udp.Host.Taken}
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
    (native : BindStep mem facts c s q.udp (ups h) n g req out answer next) :
    ∃ after events,
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)), .up (.answer (answer, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨event, udp, call, keptQueues⟩ := native
  obtain ⟨sending, same_, noDelivery⟩ : udp.sending = q.udp.sending ∧
      pendingSendsStep q.udp.host event q.pending q.pending ∧ ∀ reason, event ≠ .deliverError reason := by
    rcases bind_event call.above with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact ⟨(runStep_step_iff.mp call.step).sending.trans (sending_after_eq_self (fun _ is => by cases is) _),
        (pending_after_eq_self (fun _ is => by cases is) _).symm, nofun⟩
    · exact ⟨(runStep_bound_iff.mp call.step).sending, rfl, nofun⟩
  let after : RunWithResolution := { q with udp }
  have agrees : after.agrees := related.agrees.trans sending.symm
  have step : ResolutionEvent.step facts q (.ordinary event) after :=
    ⟨related.agrees, agrees, call.factual, call.step, same_⟩
  have held := related.answered (ask := (.Bind req, out)) rfl call step
  have sim : Sim mem c next after.udp
      (ups (h ++ [.above (.call (.Bind req, out)), .up (.answer (answer, out))])) n := by
    rw [ups_append]
    exact call.sim
  refine ⟨after, [.ordinary event], ?_, fun stable => stable.ordinary step noDelivery⟩
  rcases keptQueues with sameRows | ⟨i, old, new, readOld, read, waits, nextRows⟩
  · have frame : SameSendQueues mem s.rows next.rows := by
      rw [sameRows]
      exact SameSendQueues.refl rows s.rows
    exact related.same_send_queues frame held sim agrees rfl
  · have inside : i.val < n.val := by
      by_contra outside
      cases Library.ok_inj (readOld.symm.trans (rows.past s.rows n i related.sim.count (Nat.le_of_not_lt outside)))
    exact .of_sends rows held sim agrees related.queueMap (by rw [ups_append]; exact nextRows)
      (fun j _ => canonical j) (fun entry member => (related.tagPresent entry member).1)
      (related.waits_at inside readOld read (packets := pendingAtRow i tagged)
        (fun j => by split <;> simp only [*]) (waits _))

theorem ResolutionCallRel.bind {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (rules : LayerFactsOf c facts)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next after events,
      Udp.call mem s now (.Bind req) out = ok (answer, next, out) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)), .up (.answer (answer, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨answer, next, native⟩ :=
    bind_sim_from_rows mem rules metaLaw rows cfg related.sim now rowView req out
  obtain ⟨after, events, kept⟩ := related.bind_step rows req out
    answer canonical native.after
  exact ⟨answer, next, after, events, native.returns, kept⟩

/-- `bind_at` on any unbound row keeps the call relation: the history takes the
bind request, and an answer that names that row once it is bound. -/
theorem ResolutionCallRel.bind_at {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (rules : LayerFactsOf c facts) {at_ : Usize}
    (free : Free mem s.rows at_)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ outcome next after events,
      Udp.bind_at mem s at_ req = ok (outcome, next) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)),
          .up (.answer (some (.Bound outcome (boundHandle at_ outcome)), out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨outcome, next, native⟩ :=
    bind_at_sim_from_rows mem rules metaLaw rows cfg related.sim rowView free req out
  obtain ⟨after, events, kept⟩ := related.bind_step rows req out
    _ canonical native.after
  exact ⟨outcome, next, after, events, native.returns, kept⟩

#print axioms ResolutionCallRel.bind_at
#print axioms ResolutionCallRel.bind

end UdpLayerTop
