import StackProofs.Top.Glue.SocketUdpDrains
import UdpLayer.Top.AgedCalls

/-! # The pulls of the socket layer queue nothing to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
  {u next : fictionet_layer_udp.Udp UM U P Rows Addr}

/-- A note is about the socket of its report. -/
private theorem noted_at {sizes : Usize × Usize} {up : UdpLayerSim.Ab} {note : UdpNote}
    (here : note ∈ udpReportNotes sizes [up]) : reportAt up = some note.1 := by
  simp only [udpReportNotes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at here
  split at here
  · obtain rfl := List.mem_singleton.mp here; rfl
  · obtain rfl := List.mem_singleton.mp here; rfl
  · cases here

/-- A run of pulls ages UDP, and an idle row is in no report of it. -/
theorem udpPulls_aged (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {now : U64}
    {reports : List UdpLayerSim.Ab} (pulls : UdpPulls mem now u reports next) :
    UdpAged mem u next ∧ ∀ i, UdpRowIdle mem u i → ∀ sizes, ∀ note ∈ udpReportNotes sizes reports, note.1 ≠ i := by
  induction pulls with
  | nil _ => exact ⟨.refl _, fun _ _ _ _ here => nomatch here⟩
  | @cons _ _ _ report _ pull _ ih =>
    obtain ⟨first, silent⟩ := pull_aged rows pull
    refine ⟨first.trans ih.1, fun i was sizes note here => ?_⟩
    rw [udpReportNotes_append] at here
    rcases List.mem_append.mp here with here | here
    · cases report with
      | Up up => exact fun is => silent up rfl i was (is ▸ noted_at here)
      | _ => cases here
    · exact ih.2 i (first.idle i was) sizes note here

end StackGlue.Poll
