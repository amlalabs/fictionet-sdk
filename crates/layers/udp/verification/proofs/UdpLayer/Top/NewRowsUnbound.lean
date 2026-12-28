import UdpLayer.Lemmas.Sim.New
import UdpLayer.Top.PutOffOnly

/-! # The rows of a new UDP layer are bound to nothing, and their send queues have the places and octets asked for -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem row_was (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ sock places, row = { UdpQueue.closed sock with
        waiting := 0#usize, tx := UdpQueue.cleared sock.tx } ∧
      UdpLayerSim.QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock cfg.entries.val cfg.payload_bytes.val (Usize.max / 2) places := by
  obtain ⟨agree, write, past, noneBack⟩ := rows
  obtain ⟨_, _, n, takes, state⟩ := UdpLayerSim.new_start mem new
  have made := state.rows ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have inside : i.val < n.val := by
    by_contra outside
    simpa using read.symm.trans (past _ n i made.count (by omega))
  obtain ⟨sock, was⟩ := takes.populated i inside
  obtain ⟨places, fits⟩ := takes.queues i sock inside was
  exact ⟨sock, places,
    by simpa only [ok.injEq, Option.some.injEq] using read.symm.trans ((made.closed i inside).2 sock was), fits⟩

/-- `Udp::new` closes every socket it is given: none has a port or an address. -/
theorem udp_new_rows_unbound (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    row.port = 0#u16 ∧ row.address = none := by
  obtain ⟨_, _, rfl, _⟩ := row_was mem rows new read
  exact ⟨rfl, rfl⟩

/-- Every send queue has the places for entries it was configured with. -/
theorem udp_new_rows_places (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ metas, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref row.tx.meta = ok metas ∧
      metas.length = cfg.entries.val := by
  obtain ⟨_, _, rfl, fits⟩ := row_was mem rows new read
  exact ⟨_, fits.tx_meta, fits.tx_entries⟩

/-- A host `Udp::new` made has put nothing off. -/
theorem udp_new_put_off_nothing (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {t : Nat}
    {Q : fictionet_core.addresses.Address → fictionet_core.addresses.Address → U8 → Prop} : PutOffOnly mem t Q udp :=
  .none_ fun read => by
    obtain ⟨_, _, rfl, _⟩ := row_was mem rows new read
    rfl

/-- Every send queue has the octets it was configured with. -/
theorem udp_new_rows_octets (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ octets, mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
      octets.length = cfg.payload_bytes.val := by
  obtain ⟨_, _, rfl, fits⟩ := row_was mem rows new read
  exact ⟨_, fits.tx_payload, fits.tx_bytes⟩

#print axioms udp_new_rows_unbound
#print axioms udp_new_put_off_nothing
#print axioms udp_new_rows_places
#print axioms udp_new_rows_octets

end UdpLayerTop
