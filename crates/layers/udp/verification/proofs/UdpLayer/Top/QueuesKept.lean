import LayerRfc.Restrict
import UdpLayer.Effect.Refused
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Top.NewRowsUnbound
import UdpLayer.Top.PutOffRequests

/-! # Every send queue keeps the size it was made with

`queues_within_new`: a new host's send queues have the places of the queues it was made with.
`queues_within_kept`: every call of the layer keeps that. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {n : Usize} {E : Usize → Nat} {T : Nat}

theorem queues_within_new (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {s : Udp X M P R AD}
    (new : Udp.new mem config host arenas = ok (some s)) {q : Udp.Host.Run} {ups : List Up'} (sim : Sim mem c s q ups n) :
    QueuesWithin mem (fun i => UdpLayerNoHangs.rowSize mem (UdpLayerNoHangs.places mem) n arenas.rows i.val) Usize.max s := by
  intro i sock read
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj ((rows.2.2.1 _ n i sim.count (Nat.le_of_not_lt past)).symm.trans read)
  obtain ⟨_, _, payload, tx⟩ := (sim.rows.choose_spec.1 i sock inside read).tx
  obtain ⟨old, was, metas, _⟩ := udp_new_rows_memory mem rows new read
  refine ⟨_, _, _, tx.view, le_of_eq ?_, payload.property⟩
  dsimp only
  rw [UdpLayerNoHangs.rowSize_of inside was]
  rw [Option.elim_some, UdpLayerNoHangs.places, ← metas, Udp.Host.readOr_ok _ tx.view.hmeta]

/-- One more datagram waits: the queue is the same. -/
private theorem deferred_within (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s s' : Udp X M P R AD} {now : U64}
    (within : QueuesWithin mem E T s)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s now = ok s') :
    QueuesWithin mem E T s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at run
  obtain ⟨slot, _, _, _, row, one, rfl⟩ | rfl := deferred_chosen_run mem run
  · cases one with
    | empty => exact fun i sock read => within i sock (laws.none_back _ _ _ row ▸ read)
    | @socket old new more =>
      refine within.kept fun i sock read => ?_
      rw [(laws.law.write _ _ _ _ row new).rows i] at read
      split at read
      · next here =>
        obtain rfl := Option.some.inj (Library.ok_inj read)
        obtain ⟨_, _, access⟩ := laws.law.agree s.rows s.chosen
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
        exact ⟨old, here ▸ access.row, .of_tx (by rw [more.others])⟩
      · exact ⟨sock, read, .of_tx rfl⟩
  · exact within

/-- **Every call keeps the size of the send queues.** -/
theorem queues_within_kept {Rel : Udp X M P R AD → Prop}
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (stands : ∀ {s}, Rel s → ∃ q ups, Sim mem c s q ups n) :
    Machines.Calls.Keeps
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem)
      ({ call := fun s now qy => do
           let (x, s', out') ← Udp.call mem s now qy.1 qy.2
           ok ((x, out'), s')
         admits := fun _ _ => True } :
        Machines.Calls.Api (Udp X M P R AD)
          (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
          (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
            fictionet_interface_datagrams.IcmpMessage) × Slice U8)) Rel (QueuesWithin mem E T) := by
  have sent {s s' : Udp X M P R AD} (within : QueuesWithin mem E T s) (kept : SendsKept mem s s') : QueuesWithin mem E T s' :=
    within.kept fun i new read => have ⟨old, before, room, _⟩ := kept i new read; ⟨old, before, room⟩
  exact {
    arrive := fun _ within run => sent within (arrive_kept laws run)
    refused := fun _ within run => Library.ok_inj ((refused_eq mem _ _ _).symm.trans run) ▸ within
    call := fun related within run => by
      obtain ⟨_, _, sim⟩ := stands related
      obtain ⟨⟨_, _, _⟩, call, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact sent within (call_kept metas payloads laws sim call)
    pull := fun _ within run => sent within (pull_kept metas payloads laws run)
    header := fun {_ _ request _} => nomatch request
    wrap := fun {_ _ _ request _ _} => nomatch request
    want := fun {_ _ _ request} => nomatch request
    prepare := fun _ within run => sent within (prepare_kept laws run)
    emit := fun {_ _ now _ _} _ within run => sent within (emit_kept (now := now) metas payloads laws run)
    unsent := fun {_ _ now _} _ within run => sent within (unsent_kept (now := now) metas payloads laws run)
    deferred := fun _ within run => deferred_within laws within run
    unblocked := fun _ within run => sent within (unblocked_kept laws run)
    release := fun within run => Library.ok_inj ((release_eq mem _ _ _).symm.trans run) ▸ within }

end UdpLayerTop
