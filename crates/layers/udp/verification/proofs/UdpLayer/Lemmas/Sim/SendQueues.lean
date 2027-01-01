import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.Prepare

/-! # What `send_rfc` assumes of the send queues holds in every state of UDP's invariant -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}

theorem TxQueue.stands {c : Cfg} {tx : Queue M P} {g : List Udp.Host.Taken} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (queue : TxQueue refM refP c tx g es met pay) : txInv refM refP tx := by
  intro met' pay' metas octets
  obtain rfl := Library.ok_inj (queue.view.hmeta.symm.trans metas)
  obtain rfl := Library.ok_inj (queue.view.hpay.symm.trans octets)
  have room := queue.view.room
  refine ⟨room, fun some_ => queue.view.start (by omega), fun k below m here => ?_⟩
  rw [queue.view.len] at below
  rw [queue.view.slots k below, Option.mem_def, Option.some_inj] at here
  subst here
  have send := (List.forall₂_iff_get.mp queue.sends).2 k below (queue.sends.length_eq ▸ below)
  have ⟨_, out⟩ := send.outbound
  have whole := congrArg List.length send.data
  rw [octs_length, List.length_append, ← out.options, octetsOf, List.length_take] at whole
  exact ⟨UdpRing.layout_bounds queue.view.layout _ (List.mem_map_of_mem (List.getElem_mem below)), send.fits,
    _, _, _, _, _, _, out.entry, ((Nat.le_add_right ..).trans_eq whole.symm).trans (Nat.min_le_left ..)⟩

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem Sim.send_queues {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {i : Usize} {socket : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some socket)) :
    txInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst socket.tx := by
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj ((rows.past _ n i sim.count (Nat.le_of_not_lt past)).symm.trans read)
  obtain ⟨_, sockets, _⟩ := sim.rows
  obtain ⟨_, _, _, queue⟩ := (sockets i socket inside read).tx
  exact queue.stands

end UdpLayerSim
