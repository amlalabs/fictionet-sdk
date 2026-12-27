import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionClose
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Step.Send

/-! An accepted API send adds one ready entry for the socket chosen by the
native scan. Synchronous refusals keep the resolution ledger. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

private theorem send_fifo_length {c : Cfg} {q : Run} {history : List Up'} {i : Usize}
    {sock : Socket M P} {g}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q history i sock g) :
    sock.tx.len.val = g.length := by
  obtain ⟨_, _, _, tx⟩ := row.tx
  exact tx.view.len.trans tx.sends.length_eq

private theorem pendingAtRow_append {i j : Usize} {tagged : List (Usize × PendingSend)}
    {packet : PendingSend} :
    pendingAtRow j (tagged ++ [(i, packet)]) =
      if j = i then pendingAtRow j tagged ++ [packet] else pendingAtRow j tagged := by
  by_cases chosen : j = i
  · subst j
    simp [pendingAtRow, List.filterMap_append]
  · simp [pendingAtRow, List.filterMap_append, chosen, Ne.symm chosen]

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
    obtain ⟨i, sock, tx, inside, oldRead, reads, nextRows⟩ := changed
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
    have queued : ∀ j, pendingAtRow j tagged' =
        if j = i then pendingAtRow j tagged ++ [packet] else pendingAtRow j tagged :=
      fun _ => pendingAtRow_append
    have fifo : ∀ j new, j.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c after.udp (ups (h ++ xs)) j new ((pendingAtRow j tagged').map PendingSend.taken) := by
      intro j new within read
      have row := nextRows.1 j new within read
      rw [ups_append, queued]
      change Row _ _ c udp (ups h ++ [.answer (x, out)]) j new _
      by_cases selected : j = i
      · subst j
        simpa only [↓reduceIte, canonical, List.map_append, List.map_cons, List.map_nil, packet,
          PendingSend.taken] using row
      · have different : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
        simpa only [ite_eq_right selected, ite_eq_right different, canonical] using row
    refine ⟨after, [.ordinary (.take f request source)], tagged', result.returns,
      ⟨Rfc.Runs.snoc related.run step, extend step, sim, agrees, ?_, ?_, fifo, ?_, ?_, ?_⟩,
        fun stable => stable.ordinary step (fun _ impossible => by cases impossible)⟩
    · simp only [tagged', List.map_append, List.map_cons, List.map_nil, related.queueMap, after]
    · intro j new within read nonempty
      change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution new.wait_v6 entry.resolution
      rw [reads j] at read
      by_cases selected : j = i
      · subst j
        rw [ite_eq_left rfl] at read
        obtain rfl := (Option.some.inj (Library.ok_inj read)).symm
        rw [queued, ite_eq_left rfl]
        have length := send_fifo_length (mem := mem) (related.fifo i sock inside oldRead)
        cases previous : pendingAtRow i tagged with
        | nil =>
          rw [previous, List.map_nil] at length
          have wait := related.emptyReady i sock inside oldRead (UScalar.eq_of_val_eq length)
          refine ⟨packet, rfl, ?_⟩
          change HeadResolution sock.wait_v6 .ready
          rw [wait]
          exact HeadResolution.ready
        | cons first rest =>
          rw [previous, List.map_cons, List.length_cons] at length
          have wasBusy : sock.tx.len ≠ 0#usize := by
            intro empty
            rw [empty] at length
            simp at length
          obtain ⟨head, atHead, status⟩ := related.heads i sock inside oldRead wasBusy
          change (pendingAtRow i tagged).head? = some head at atHead
          rw [previous] at atHead
          obtain rfl := Option.some.inj atHead
          exact ⟨first, rfl, status⟩
      · rw [ite_eq_right selected] at read
        rw [queued, ite_eq_right selected]
        exact related.heads j new within read nonempty
    · intro j entry member
      rw [queued] at member
      by_cases selected : j = i
      · subst j
        rw [ite_eq_left rfl] at member
        cases previous : pendingAtRow i tagged with
        | nil => simp [previous] at member
        | cons hd tail =>
          rw [previous] at member
          change entry ∈ tail ++ [packet] at member
          rcases List.mem_append.mp member with old | added
          · apply related.tailsReady i entry
            rw [previous]
            exact old
          · have samePacket : entry = packet := List.mem_singleton.mp added
            subst entry
            rfl
      · rw [ite_eq_right selected] at member
        exact related.tailsReady j entry member
    · intro entry member
      rcases List.mem_append.mp member with old | new
      · obtain ⟨within, prev, read⟩ := related.tagPresent entry old
        refine ⟨within, ?_⟩
        rw [reads entry.1]
        by_cases selected : entry.1 = i
        · rw [ite_eq_left selected]
          exact ⟨_, rfl⟩
        · rw [ite_eq_right selected]
          exact ⟨prev, read⟩
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨inside, { sock with tx }, by rw [reads i, ite_eq_left rfl]⟩
    · intro j new within read empty
      by_cases selected : j = i
      · have length := send_fifo_length (mem := mem) (fifo j new within read)
        rw [queued, ite_eq_left selected, List.map_append, List.length_append, empty] at length
        simp at length
      · rw [reads j, ite_eq_right selected] at read
        exact related.emptyReady j new within read empty
  | _ => exact False.elim changed

#print axioms ResolutionCallRel.send

end UdpLayerTop
