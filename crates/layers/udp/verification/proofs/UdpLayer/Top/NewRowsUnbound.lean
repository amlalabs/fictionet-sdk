import UdpLayer.Lemmas.Sim.New
import UdpLayer.Top.PutOffOnly
import UdpLayer.Top.QueuesFit

/-! # The rows of a new UDP layer are bound to nothing, and have the queues they came with -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem row_was (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some old) ∧
      row = { UdpQueue.closed old with waiting := 0#usize, tx := UdpQueue.cleared old.tx } := by
  obtain ⟨_, _, _, takes, state⟩ := UdpLayerSim.new_start mem new
  obtain ⟨old, _, _, was, is, _⟩ := state.row_was mem takes ⟨.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩ read
  exact ⟨old, was, is⟩

/-- `Udp::new` closes every socket it is given: none has a port or an address. -/
theorem udp_new_rows_unbound (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    row.port = 0#u16 ∧ row.address = none := by
  obtain ⟨_, _, rfl⟩ := row_was mem rows new read
  exact ⟨rfl, rfl⟩

/-- A host `Udp::new` made has put nothing off. -/
theorem udp_new_put_off_nothing (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {t : Nat}
    {Q : fictionet_core.addresses.Address → fictionet_core.addresses.Address → U8 → Prop} : PutOffOnly mem t Q udp :=
  .none_ fun read => by
    obtain ⟨_, _, rfl⟩ := row_was mem rows new read
    rfl

/-- The send queue of each socket is over the memory it came with. -/
theorem udp_new_rows_memory (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some old) ∧
      row.tx.meta = old.tx.meta ∧ row.tx.payload = old.tx.payload := by
  obtain ⟨old, was, rfl⟩ := row_was mem rows new read
  exact ⟨old, was, rfl, rfl⟩

/-- `Udp::new` takes only sockets whose queues have one size, and they keep it. -/
theorem udp_new_rows_sizes (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some old) ∧
      ∀ sizes, Queue.sizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst old.rx = ok sizes →
        UdpLayerSim.HasSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          ⟨row.rx, row.tx⟩ sizes.entries.val sizes.payload_bytes.val := by
  obtain ⟨_, _, _, takes, state⟩ := UdpLayerSim.new_start mem new
  obtain ⟨old, o, _, was, rfl, reads, fit⟩ :=
    state.row_was mem takes ⟨.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩ read
  refine ⟨old, was, fun sizes is => ?_⟩
  simp only [Queue.sizes, reads.rx_meta, reads.rx_payload, Std.bind_ok, ok.injEq] at is
  subst is
  constructor <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, UdpLayerRfc.slice_len_val]
  exacts [⟨⟨_, reads.rx_meta, rfl⟩, _, reads.tx_meta, fit.entries⟩, ⟨⟨_, reads.rx_payload, rfl⟩, _, reads.tx_payload, fit.octets⟩]

#print axioms udp_new_rows_unbound
#print axioms udp_new_put_off_nothing

end UdpLayerTop
