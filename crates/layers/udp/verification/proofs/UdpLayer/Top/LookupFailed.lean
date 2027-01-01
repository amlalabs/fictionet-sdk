import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_failed_v6_loop
import UdpLayer.Inv.Sim.Memory
import UdpLayer.Lemmas.QueueWait
import UdpLayer.Top.EachSocket

/-! # The notice that an IPv6 lookup failed marks every datagram that waits for it -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `new` is `old`, its datagrams that waited for the lookup `token` marked. -/
structure LookupFailed (token : U128) (new old : Socket M P) : Prop where
  /-- Nothing but the send queue changes. -/
  others : new = { old with tx := new.tx }
  /-- The queue is marked. -/
  marked : Queue.fail_v6 mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst old.tx token = ok new.tx

variable {mem} in
/-- The queues have the sizes they had. -/
theorem LookupFailed.memory {token : U128} {new old : Socket M P} (failed : LookupFailed mem token new old)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) :
    SameMemory mem old new where
  rx := by rw [failed.others]; exact .refl _
  tx := fail_v6_sizes metas _ failed.marked

/-- `Layer::failed_v6` marks the datagrams of every socket that wait for the
lookup, then reports one if the report slot is free. -/
theorem failed_v6_marks
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (views : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (now : U64) (token : U128) :
    ∃ after, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token =
        Udp.queue_failed_v6 mem { s with rows := after } ∧
      EachSocket mem (LookupFailed mem token) s.rows after n := by
  obtain ⟨after, run, each⟩ := EachSocket.loop (mem := mem) (E := LookupFailed mem token) (table := s.rows)
    (Q := fun sock => ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (loop := fun table at_ =>
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop mem table token n at_) rows
    (fun table at_ stop => by
      rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop, ite_eq_right stop])
    (fun table at_ next back inside succ read => by
      rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop, ite_eq_left inside]
      simp only [read, succ, bind_ok, uncurry_apply_pair])
    (fun old ⟨_, _, _, queue⟩ => by
      obtain ⟨tx, _, run, _, _⟩ := fail_v6_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM queue token
      refine ⟨{ old with tx }, ⟨rfl, run⟩, fun table at_ next back inside succ read => ?_⟩
      rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6_loop, ite_eq_left inside]
      simp only [read, succ, run, bind_ok, uncurry_apply_pair])
    views
  refine ⟨after, ?_, each⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
  rw [count, bind_ok, run, bind_ok]

variable {mem} in
/-- The queue once the datagrams that waited for the lookup are marked. -/
theorem LookupFailed.view
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {token : U128} {new old : Socket M P} (failed : LookupFailed mem token new old) {es : List Meta} {met : Slice Meta}
    {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx es met pay) :
    ∃ met', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.tx
      (es.map (failedV6 token)) met' pay := by
  obtain ⟨_, met', run, _, queue⟩ := fail_v6_view _ _ _ _ metas view token
  obtain rfl := Library.ok_inj (run.symm.trans failed.marked)
  exact ⟨met', queue⟩

end UdpLayerSim
