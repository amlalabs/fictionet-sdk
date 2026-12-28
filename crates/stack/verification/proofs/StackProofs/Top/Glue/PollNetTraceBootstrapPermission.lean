import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import StackProofs.Top.Glue.PollNetTraceUdpLedger

/-! # The permission of a queued datagram from 0.0.0.0

Which row holds the permission on a port, which queued datagrams go from 0.0.0.0, and which of the
accepted datagrams may go now. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The row that holds the permission on `port`. -/
def UdpHolds {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) (port : U16)
    (i : Usize) : Prop :=
  ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) ∧ row.port = port ∧
    row.bootstrap = .Acquiring

/-- The datagram accepted as number `id` waits to go from 0.0.0.0, and may: its check is the one it was
queued with, and a row holds the permission on its port. -/
def UdpMayGo {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr)
    (accepted : List PublicUdpOrdinalEntry) (id : Nat) : Prop :=
  ∃ entry t, accepted[id]? = some entry ∧ entry.sourceEntry = some (.bootstrap t) ∧ t.check = .Unspecified ∧
    ∃ i, UdpHolds mem u t.occ.srcPort i

/-- The queued datagrams from 0.0.0.0 of a history. -/
def publicBootstraps (entries : List PublicSourceEntry) : List BootstrapUdpTracked :=
  entries.filterMap fun
    | .bootstrap t => some t
    | _ => none

theorem mem_publicBootstraps {entries : List PublicSourceEntry} {t : BootstrapUdpTracked} :
    t ∈ publicBootstraps entries ↔ .bootstrap t ∈ entries := by
  unfold publicBootstraps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, here, is_⟩
    cases e <;> cases is_
    exact here
  · exact fun here => ⟨_, here, rfl⟩

end StackGlue.Poll
