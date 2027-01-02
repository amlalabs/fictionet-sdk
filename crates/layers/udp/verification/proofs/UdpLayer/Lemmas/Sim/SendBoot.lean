import UdpLayer.Lemmas.Sim.SendStep

/-! # A send under the bootstrap permission

A send from 0.0.0.0 to 255.255.255.255 whose source port's socket holds the
bootstrap permission (`acquiring_of`) goes to that socket alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop UdpQueue
open fictionet_interface_datagrams (Leading Options4)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- It is queued from 0.0.0.0 on that socket, marked `SourceCheck::Unspecified`, or refused `BufferFull` when the send
queue of that socket has no room. -/
theorem send_boot_step {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    {options : Options4} {count : Leading} {front : Slice U8} (takes : UdpEffect.SendFitsLayer req options count front)
    (fits : Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req)) {j : Usize}
    (asks : Udp.acquiring_of mem s req.source req.src_port req.destination = ok (some j))
    {a : fictionet_core.addresses.Address} {sock : Socket M P}
    (holder : AcquiringSender mem c s.rows n req.source req.src_port req.destination j a sock) :
    ∃ x s', Returns (Udp.send mem s req) (x, s') (SendStep mem facts c s q ups n g req out (some x) s') := by
  obtain ⟨unit, is⟩ := takes.unit
  have asked := bootSendOf_true holder.boot_send
  obtain rfl : a = UdpEffect.unspecified4 := by
    rcases a with u | u
    · rw [← AddressOctets.u32_to_from u, v4_zero_of asked.zero]
    · cases asked.v4
  obtain ⟨es, met, pay, was⟩ := (view.1 j sock holder.lt holder.row).tx
  obtain ⟨_, back, access⟩ := laws.law.agree s.rows j
  obtain rfl := Library.ok_inj (holder.row.symm.trans access.row)
  obtain ⟨queued, tx, push⟩ := push_tx_view _ _ _ _ metas payloads was.view UdpEffect.unspecified4
    req.destination req.dst_port (UdpEffect.sendEntry req .Unspecified count) is.whole
  have sent := (UdpEffect.send_effect mem s _ req _).2 (.bootstrap takes asks access.row_mut push.call)
  obtain ⟨counted, rows⟩ := laws.law.write s.rows j sock back access.row_mut { sock with tx }
  have counted := counted.trans sim.count
  cases queued
  · obtain ⟨rfl, -⟩ := push.full rfl
    have full := push_none is.whole is.allowed push.call
    have same_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sock)) i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i := fun i => by
      rw [rows]; split <;> simp_all [holder.row]
    exact ⟨_, _, sent, .refused rules (sim.holder_full laws view holder is full) same_ (sim.same_rows counted same_)⟩
  · obtain ⟨addrs, between⟩ := asked.same_ip
    have held : q.host.bootstrap.any (fun p => p.port == (sendOf req).srcPort) = true :=
      List.any_eq_true.mpr ⟨portOfSock sock, (sim.boot.ports _).mpr
        ⟨j, sock, ⟨holder.lt, holder.row, holder.port_eq ▸ holder.port_ne, holder.acquiring, holder.boot⟩, rfl⟩,
        by simp [portOfSock, sendOf, holder.port_eq]⟩
    have from_ : (sendOf req).source = some (toAddress UdpEffect.unspecified4) := by simp [sendOf, holder.src]
    refine ⟨_, _, sent, .taken rules metas payloads laws sim view is (from_ := j) (check := .Unspecified)
      ⟨Nat.le_refl _, holder.lt, holder.row, push.call, rows⟩ counted fits
      (by simp [Udp.Host.sendSource, from_]) between (.inr ?_) (.inr ⟨rfl, fun m here there => ?_⟩) true⟩
    · simp only [Udp.Host.InitializationSend, Bool.and_eq_true]
      exact ⟨⟨⟨held, asked.v4⟩, asked.zero⟩, asked.broadcast⟩
    · exact ⟨rfl, holder.boot, here ▸ asked.v4, here ▸ asked.zero, by rw [here, there]; exact holder.boot_send,
        by rw [here, from_]⟩

end UdpLayerSim
