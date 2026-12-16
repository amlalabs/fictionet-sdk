import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionClose
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Step.Bind
import UdpLayer.Step.BindAt

/-! A bind may refresh SEND source checks on its chosen socket. The tagged
FIFO retains the same datagrams and resolution markers. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- A bind answered with `answer` in state `next` (`BindStep`) keeps the call
relation, whichever row it named: the history takes the request and the
answer. -/
theorem ResolutionCallRel.bind_step {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (addresses : facts.hostAddresses = hostAddressesOf c)
    (ephemeral : facts.ephemeral = ephemeralFacts)
    (draw : facts.ephemeralDraw = ephemeralDrawOf c.ephemeralKey)
    (maxPorts : facts.maxPorts = some c.slotCount)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg))
    {g : Nat → List Udp.Host.Taken} 
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
    (native : BindStep mem c s q.udp (ups h) n g req out answer next) :
    ∃ after events,
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)), .up (.answer (answer, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨reply, host, result, keptQueues⟩ := native
  let selection := ephemeralDrawOf c.ephemeralKey q.udp.ephemeralBinds q.udp.host.ports (bindOf req)
  let command : Event Msg :=
    .bind (hostAddressesOf c) ephemeralFacts selection (bindOf req) (some c.slotCount)
  let event : Udp.Host.Ev Msg := .step command (.bind reply)
  let after : RunWithResolution :=
    { q with udp := { q.udp with
        host
        ephemeralBinds := nextEphemeralBinds (Message := Msg) q.udp.ephemeralBinds command (.bind reply) } }
  let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
    [.above (.call (.Bind req, out)), .up (.answer (answer, out))]
  have factual : event.Factual facts q.udp :=
    ⟨addresses.symm, ephemeral.symm, by rw [draw], maxPorts.symm⟩
  have noEnd : ∀ p, command = .permitBootstrap p →
      (Udp.Host.Result.bind reply : Udp.Host.Result Msg) = .bootstrap .permitted → False :=
    fun _ impossible _ => by dsimp only [command] at impossible; cases impossible
  have udpStep : RunStep q.udp event after.udp := runStep_step_iff.mpr
    { send_error_room := fun _ impossible => by dsimp only [command] at impossible; cases impossible
      unreachable := fun _ _ _ impossible => by dsimp only [command] at impossible; cases impossible
      step := result.step
      sending := (sending_after_eq_self noEnd _).symm
      errors := rfl
      ephemeral_binds := rfl }
  have step : ResolutionEvent.step facts q (.ordinary event) after :=
    ⟨related.agrees, related.agrees, factual, udpStep, (pending_after_eq_self noEnd _).symm⟩
  have trace := Rfc.Runs.snoc related.run step
  have kept := extend_kept related.kept ⟨after, trace⟩ (xs := xs)
    rfl
    (by
      change [_] = [udpReading.above (ups h) (.call (.Bind req, out))]
      rw [udpReading_above_call_eq]
      rfl)
    (.cons ((udpReading_up_iff (.answer (answer, out)) (.result (.bind reply))).2 result.answer) .nil)
    .nil
  have sim : Sim mem c next after.udp (ups (h ++ xs)) n := by
    rw [ups_append]
    exact result.sim
  refine ⟨after, [.ordinary event], ?_, ?_⟩
  swap
  · intro stable
    apply stable.ordinary step
    intro _ impossible
    dsimp only [event] at impossible
    cases impossible
  rcases keptQueues with sameRows | ⟨i, old, new, readOld, read, wait, length, nextRows⟩
  · have frame : SameSendQueues mem s.rows next.rows := by
      rw [sameRows]
      exact SameSendQueues.refl rows s.rows
    exact related.same_send_queues frame trace kept sim related.agrees rfl
  · refine ⟨trace, kept, sim, related.agrees, related.queueMap, ?_, ?_, related.tailsReady, ?_, ?_⟩
    · intro j sock inside slot nonempty
      rw [read j] at slot
      by_cases selected : j = i
      · subst j
        rw [ite_eq_left rfl] at slot
        obtain rfl := Option.some.inj (Library.ok_inj slot.symm)
        rw [length] at nonempty
        rw [wait]
        exact related.heads i old inside readOld nonempty
      · rw [ite_eq_right selected] at slot
        exact related.heads j sock inside slot nonempty
    · intro j sock inside slot
      rw [ups_append, ← canonical]
      exact nextRows.1 j sock inside slot
    · intro entry member
      obtain ⟨inside, socket, slot⟩ := related.tagPresent entry member
      refine ⟨inside, ?_⟩
      rw [read entry.1]
      by_cases selected : entry.1 = i
      · rw [ite_eq_left selected]
        exact ⟨new, rfl⟩
      · rw [ite_eq_right selected]
        exact ⟨socket, slot⟩
    · intro j sock inside slot empty
      rw [read j] at slot
      by_cases selected : j = i
      · subst j
        rw [ite_eq_left rfl] at slot
        obtain rfl := Option.some.inj (Library.ok_inj slot.symm)
        rw [length] at empty
        rw [wait]
        exact related.emptyReady i old inside readOld empty
      · rw [ite_eq_right selected] at slot
        exact related.emptyReady j sock inside slot empty

theorem ResolutionCallRel.bind {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (addresses : facts.hostAddresses = hostAddressesOf c)
    (ephemeral : facts.ephemeral = ephemeralFacts)
    (draw : facts.ephemeralDraw = ephemeralDrawOf c.ephemeralKey)
    (maxPorts : facts.maxPorts = some c.slotCount)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next after events,
      Udp.call mem s now (.Bind req) out = ok (answer, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)), .up (.answer (answer, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨answer, next, native⟩ :=
    bind_sim_from_rows mem metaLaw rows cfg related.sim now rowView req out
  obtain ⟨after, events, kept⟩ := related.bind_step rows addresses ephemeral draw maxPorts req out
    answer canonical native.after
  exact ⟨answer, next, after, events, native.returns, kept⟩

/-- `bind_at` on any unbound row keeps the call relation: the history takes the
bind request, and an answer that names that row once it is bound. -/
theorem ResolutionCallRel.bind_at {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (addresses : facts.hostAddresses = hostAddressesOf c)
    (ephemeral : facts.ephemeral = ephemeralFacts)
    (draw : facts.ephemeralDraw = ephemeralDrawOf c.ephemeralKey)
    (maxPorts : facts.maxPorts = some c.slotCount) {at_ : Usize}
    (free : Free mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows at_)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ outcome next after events,
      Udp.bind_at mem s at_ req = ok (outcome, next) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Bind req, out)),
          .up (.answer (some (.Bound outcome (boundHandle at_ outcome)), out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨outcome, next, native⟩ :=
    bind_at_sim_from_rows mem metaLaw rows cfg related.sim rowView free req out
  obtain ⟨after, events, kept⟩ := related.bind_step rows addresses ephemeral draw maxPorts req out
    _ canonical native.after
  exact ⟨outcome, next, after, events, native.returns, kept⟩

#print axioms ResolutionCallRel.bind_at
#print axioms ResolutionCallRel.bind

end UdpLayerTop
