import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Inv.Sim
import Udp.Facts.HostSpec

/-! # A datagram that waits to be sent has at most 40 octets of IP options -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
  {ups : List Up'} {n : Usize}

/-- **What waits in a send queue has at most 40 octets of IP options** in front, as many as an IPv4 header holds. -/
theorem options_few (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n) {i place : Usize}
    {sock : Socket M P} {m : Meta} (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock))
    (waits : Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx place = ok (some m)) :
    (UdpQueue.optionsOf m).val ≤ 40 := by
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj ((rows.past _ n i sim.count (Nat.le_of_not_lt past)).symm.trans read)
  obtain ⟨_, _, _, tx⟩ := (sim.rows.choose_spec.1 i sock inside read).tx
  have there := Library.ok_inj ((UdpQueue.at_view _ _ _ _ tx.view place).symm.trans waits)
  obtain ⟨here, rfl⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨same, each⟩ := List.forall₂_iff_get.mp tx.sends
  have send := each _ here (same ▸ here)
  rw [List.get_eq_getElem] at send
  obtain ⟨o, out⟩ := send.outbound
  have fit := send.options_fit
  have counted := out.options
  rw [Udp.Host.length_optionOctets, Udp.Host.paddedOptionLen] at counted
  rw [UdpQueue.optionsOf, out.entry]
  refine (U8.cast_Usize_val_eq _).trans_le ?_
  split at counted <;> omega

#print axioms options_few

end UdpLayerTop
