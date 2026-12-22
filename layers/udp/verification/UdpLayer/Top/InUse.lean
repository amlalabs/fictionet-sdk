import UdpLayer.Effect.InUse
import UdpLayer.Step.New

/-! A new UDP layer is not in use. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_new_not_in_use (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {udp : Udp X M P R AD}
    (new : Udp.new mem cfg host arenas = ok (some udp)) : Udp.in_use mem udp = ok false := by
  obtain ⟨agree, write, past, noneBack⟩ := rows
  obtain ⟨n, _, sim, _, _⟩ := UdpLayerSim.new_sim mem ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
    cfg host arenas udp (UdpLayerSim.new_configures_bootstrap mem cfg host arenas udp new) new
  obtain ⟨sends, bound, _, all⟩ := sim.rows
  refine (UdpLayerSim.in_use_false_iff mem ⟨agree, write, past, noneBack⟩ sim.count).mpr ⟨?_, fun i sock inside read => ⟨?_, ?_⟩⟩
  · have none_ := sim.errs
    cases refused : udp.send_error with
    | none => rfl
    | some why => rw [refused] at none_; cases none_
  · by_contra port
    cases (sim.ports _).mpr ⟨i, sock, ⟨inside, read, port⟩, rfl⟩
  · obtain ⟨entries, _, _, queue⟩ := (bound i sock inside read).tx
    have sent : sends i.val = [] := List.flatMap_eq_nil_iff.mp all.eq_nil i.val (List.mem_range.mpr inside)
    have empty := queue.sends
    rw [sent] at empty
    cases empty
    exact UScalar.eq_of_val_eq queue.view.len

end UdpLayerTop
