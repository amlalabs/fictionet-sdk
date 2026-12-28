import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Lemmas.Sim.Lookup

/-! Record in the UDP call history that the datagram the selected socket sends
next waits for a lookup. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

theorem ResolutionCallRel.waiting {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {sock : Socket M P}
    (selected : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    {packet : PendingSend} (here : (pendingAtRow s.chosen tagged)[sock.waiting.val]? = some packet)
    (ipv6 : packet.request.destination.isV4 = false) (token : U128) :
    ∃ next after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token = ok next ∧
      ResolutionCallRel mem c facts n next (l ++ [.notice (.waiting token.val)])
        (h ++ [.waiting token.val]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, view⟩ := related.row_witness
  obtain ⟨next, run, ⟨absent, _⟩ | ⟨old, new, kept⟩⟩ := waiting_for_v6_spec mem metaLaw rows related.sim view token
  · cases Library.ok_inj (selected.symm.trans absent)
  obtain rfl := Option.some.inj (Library.ok_inj (selected.symm.trans kept.read))
  obtain ⟨earlier, later, rfl, place⟩ := pendingAtRow_split here
  let mark (packet : PendingSend) : PendingSend := { packet with resolution := .waiting token.val }
  let tagged' := earlier ++ (s.chosen, mark packet) :: later
  let after : RunWithResolution := { q with pending := tagged'.map Prod.snd }
  have step : ResolutionStep q.pending (.waiting token.val) after.pending := by
    rw [← related.queueMap]
    simpa only [after, tagged', List.map_append, List.map_cons] using
      .waiting (.wait (earlier.map Prod.snd) (later.map Prod.snd) packet ipv6)
  have committed : ResolutionEvent.step (Message := Msg) facts q (.notice (.waiting token.val)) after :=
    ⟨related.agrees, step.keeps_taken.trans related.agrees, rfl, step⟩
  have log := Rfc.Runs.snoc related.run committed
  have sameUp : ups (h ++ [.waiting token.val]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  have queues (j : Usize) := pendingAtRow_modified (i := s.chosen) (earlier := earlier) (later := later) packet mark j
  rw [place] at queues
  refine ⟨next, after, tagged', run,
    .of_sends rows log (extend_kept related.kept (xs := [.waiting token.val]) ⟨after, log⟩ rfl rfl .nil .nil)
      (by rw [sameUp]; exact kept.sim) committed.2.1 rfl (by rw [sameUp]; exact kept.sends)
      (fun j _ => (canonical j).trans ?_) (fun entry member => ?_)
      (related.waits_at kept.within kept.read kept.rows queues (kept.waits _)),
    fun stable => stable.waiting committed⟩
  · simp only [tagged', pendingAtRow_append, pendingAtRow_cons, List.map_append]
    split <;> rfl
  · rcases List.mem_append.1 member with old | new
    · exact (related.tagPresent entry (List.mem_append_left _ old)).1
    · rcases List.mem_cons.1 new with rfl | old
      · exact kept.within
      · exact (related.tagPresent entry (List.mem_append_right _ (List.mem_cons_of_mem _ old))).1

#print axioms ResolutionCallRel.waiting

end UdpLayerTop
