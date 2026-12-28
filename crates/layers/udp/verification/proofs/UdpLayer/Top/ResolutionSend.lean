import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Lemmas.Bridge
import UdpLayer.Top.ResolutionSameSends
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Step.Send

/-! An accepted API send adds one ready entry for the socket chosen by the
native scan. Synchronous refusals keep the resolution ledger. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.send {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c)
    (sendFacts : facts.sendFacts = sendFactsOf c) (maxPorts : facts.maxPorts = some c.slotCount)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8) :
    ∃ x next after events nextTagged,
      Udp.call mem s now (.Send req) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))]) after nextTagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨x, next, result⟩ :=
    send_sim_from_rows mem metaLaw payload rows cfg related.sim now rowView req out facts sendFacts maxPorts
  obtain ⟨ev, udp, send, changed⟩ := result.after
  let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
    [.above (.call (.Send req, out)), .up (.answer (x, out))]
  have sim : Sim mem c next udp (ups (h ++ xs)) n := by
    rw [ups_append]
    exact send.sim
  have extend {after : RunWithResolution} (step : ResolutionEvent.step facts q (.ordinary ev) after) :
      Kept (formWithResolution Msg facts) udpResolutionReading (l ++ [.ordinary ev]) (h ++ xs) := by
    refine extend_kept related.kept ⟨after, Rfc.Runs.snoc related.run step⟩ ?_ ?_ ?_ ?_
    · change ev.below.map Sum.inl ++ [] = []
      rw [send.below]
      rfl
    · change ev.above ++ [] = [.send (sendOf req)]
      rw [send.above]
      rfl
    · change List.Forall₂ udpResolutionReading.up [.answer (x, out)] (ev.up ++ [])
      rw [List.append_nil]
      change List.Forall₂ udpReading.up ([(x, out)].map Told.answer) ev.up
      rw [List.forall₂_map_left_iff]
      exact send.up.imp (fun a u read => (udpReading_up_iff (.answer a) u).2 read)
    · change List.Forall₂ udpResolutionReading.down [] (ev.down ++ [])
      rw [send.down]
      exact .nil
  refine ⟨x, next, ?_⟩
  cases ev with
  | step cmd answer =>
    obtain ⟨rfl, reads⟩ := changed
    have noEnd : ∀ p, cmd = .permitBootstrap p → answer = .bootstrap .permitted → False := by
      intro p hp _
      subst hp
      have above := send.above
      simp [Udp.Host.Ev.above] at above
    have step : ResolutionEvent.step facts q (.ordinary (.step cmd answer)) q :=
      ⟨related.agrees, related.agrees, send.factual, send.step, (pending_after_eq_self noEnd _).symm⟩
    exact ⟨q, [.ordinary (.step cmd answer)], tagged, result.returns,
      related.same_send_queues (SameSendQueues.of_row_eq rows reads)
        (Rfc.Runs.snoc related.run step) (extend step) sim related.agrees rfl,
      fun stable => stable.ordinary step (fun _ impossible => by cases impossible)⟩
  | take f request source =>
    obtain ⟨i, sock, tx, inside, oldRead, reads, waits, nextRows⟩ := changed
    let packet : PendingSend := ⟨request, source, .ready, false⟩
    let tagged' := tagged ++ [(i, packet)]
    let after : RunWithResolution := { udp, pending := q.pending ++ [packet] }
    have advanced := (runStep_take_iff.mp send.step).sending
    have agrees : after.agrees := by
      change (q.pending ++ [packet]).map PendingSend.taken = udp.sending
      rw [List.map_append, related.agrees, advanced]
      rfl
    have step : ResolutionEvent.step facts q (.ordinary (.take f request source)) after :=
      ⟨related.agrees, agrees, send.factual, send.step, rfl⟩
    have queued (j : Usize) : pendingAtRow j tagged' =
        if j = i then pendingAtRow i tagged ++ [packet] else pendingAtRow j tagged := by
      rw [pendingAtRow_append, pendingAtRow_cons]
      split <;> simp only [*, pendingAtRow, List.filterMap_nil, List.append_nil]
    refine ⟨after, [.ordinary (.take f request source)], tagged', result.returns,
      .of_sends rows (Rfc.Runs.snoc related.run step) (extend step) sim agrees ?_ (by rw [ups_append]; exact nextRows)
        (fun j _ => ?_) (fun entry member => ?_)
        (related.waits_at inside oldRead reads queued (waits _ packet rfl)),
      fun stable => stable.ordinary step (fun _ impossible => by cases impossible)⟩
    · simp only [tagged', List.map_append, List.map_cons, List.map_nil, related.queueMap, after]
    · rw [queued, canonical]
      by_cases this_ : j = i
      · rw [ite_eq_left this_, ite_eq_left (congrArg _ this_), this_, List.map_append]
        rfl
      · rw [ite_eq_right this_, ite_eq_right fun e => this_ (UScalar.eq_of_val_eq e)]
    · rcases List.mem_append.mp member with old | new
      · exact (related.tagPresent entry old).1
      · obtain rfl := List.mem_singleton.mp new
        exact inside
  | _ => exact False.elim changed

#print axioms ResolutionCallRel.send

end UdpLayerTop
