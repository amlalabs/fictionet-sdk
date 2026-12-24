import UdpLayer.Lemmas.Sim.New

/-! # The rows of a new UDP layer are bound to nothing -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `Udp::new` closes every socket it is given: none has a port or an address. -/
theorem udp_new_rows_unbound (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) {i : Usize} {row : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row udp.rows i = ok (some row)) :
    row.port = 0#u16 ∧ row.address = none := by
  obtain ⟨agree, write, past, noneBack⟩ := rows
  obtain ⟨_, _, n, takes, state⟩ := UdpLayerSim.new_start mem new
  have made := state.rows ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  have inside : i.val < n.val := by
    by_contra outside
    simpa using read.symm.trans (past _ n i made.count (by omega))
  obtain ⟨sock, was⟩ := takes.populated i inside
  obtain rfl : row = _ := by
    simpa only [ok.injEq, Option.some.injEq] using read.symm.trans ((made.closed i inside).2 sock was)
  exact ⟨rfl, rfl⟩

#print axioms udp_new_rows_unbound

end UdpLayerTop
