import UdpLayer.Top.SendAddresses
import UdpLayer.Effect.SendOf
import UdpLayer.Top.ResolutionDeferral
import UdpLayer.Top.ResolutionWaiting
import UdpLayer.Step.Prepare

/-! Sender selection and the prepared socket's resolution callback. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.prepare {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (now : U64) :
    ∃ header next, PrepareOut mem s now c q.udp (ups h) n header next ∧
      ResolutionCallRel mem c ledger n next l h q tagged := by
  obtain ⟨header, next, prepared⟩ := prepare_sim mem metaLaw payload rows related.sim now
  obtain ⟨mid, retried, is⟩ := prepared.kept
  exact ⟨header, next, prepared, related.rewaits rows (by rw [is]; exact retried.rewaits rows) prepared.sim⟩

/-- A resolved request is linked to the packet the prepared socket sends next.
In particular, a wait on an IPv6 request cannot tag an IPv4 entry. -/
theorem ResolutionCallRel.prepared_ipv6 {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged} {header : fictionet_core.layer.Header Rd}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (ready : Ready mem s n header) {address : Std.Array U8 16#usize}
    (ipv6 : header.requested.destination = .V6 address) :
    ∃ sock packet,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) ∧
      (pendingAtRow s.chosen tagged)[sock.waiting.val]? = some packet ∧
      packet.request.destination.isV4 = false := by
  obtain ⟨_, _, sock, es, met, pay, m, _, _, rfl, inside, read, view, place, _, _, asked, _⟩ := ready
  obtain ⟨_, _, _, held⟩ := (related.fifo s.chosen sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det held.view view
  obtain ⟨here, rfl⟩ := List.getElem?_eq_some_iff.1 place
  have there := held.sends.length_eq ▸ here
  have send := held.sends.get here there
  simp only [List.get_eq_getElem, List.getElem_map] at send
  refine ⟨sock, _, read, List.getElem?_eq_getElem (by simpa using there), ?_⟩
  refine (congrArg (·.isV4) send.destination).symm.trans ?_
  rw [(UdpEffect.send_of_addresses asked).2.symm, ipv6]
  rfl

theorem ResolutionCallRel.waiting_after_prepare {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {now : U64} {header : fictionet_core.layer.Header Rd}
    (related : ResolutionCallRel mem c ledger n next l h q tagged)
    {q₀ : Run} {up₀ : List Up'} (before : Sim mem c s q₀ up₀ n)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some header, next)) {address : Std.Array U8 16#usize}
    (ipv6 : header.requested.destination = .V6 address) (token : U128) :
    ∃ marked deferred after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem next token =
        ok marked ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem marked now =
        ok deferred ∧
      ResolutionCallRel mem c ledger n deferred (l ++ [.notice (.waiting token.val)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨chosen, selected, prepared⟩ := prepare_sim mem metaLaw payload rows before now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (prepared.prepare.symm.trans run))
  obtain ⟨_, _, read, here, family⟩ :=
    related.prepared_ipv6 (prepared.ready header rfl).2 ipv6
  obtain ⟨marked, after, tagged', waitRun, waiting, stable⟩ :=
    related.waiting metaLaw rows read here family token
  obtain ⟨deferred, deferRun, finished⟩ := waiting.deferred rows now
  exact ⟨marked, deferred, after, tagged', waitRun, deferRun,
    by simpa only [List.append_assoc, List.singleton_append] using finished, stable⟩

#print axioms ResolutionCallRel.prepared_ipv6
#print axioms ResolutionCallRel.prepare
#print axioms ResolutionCallRel.waiting_after_prepare

end UdpLayerTop
