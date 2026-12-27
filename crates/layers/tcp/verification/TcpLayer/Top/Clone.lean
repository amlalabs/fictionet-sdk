module

public import CoreProofs.Lemmas.Copies
public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.Owed_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.Tcp_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.assemble_Run_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.assemble_Runs_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.conn_Conn_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.flight_Flight_Insts_CoreCloneClone_clone
import all FictionetLayerTcp.Groups.ring_Ring_Insts_CoreCloneClone_clone

public section

/-! # `clone` of the TCP layer

A clone of the TCP layer is the layer itself: every connection with its
buffers, the segments held out of order, those not acknowledged, its timers
and its congestion control; the resets owed; and the keys. `owned_copies` is
the theorem on vectors, the memory of `OwnedTcp` in
`crates/net/src/iface/owned.rs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp Machines.Storage

namespace TcpClone

theorem run_copies : Copies assemble.Run.Insts.CoreCloneClone := fun _ => rfl

theorem owed_copies : Copies Owed.Insts.CoreCloneClone := fun _ => rfl

theorem ring_copies {B : Type} {b : core.clone.Clone B} (hb : Copies b) :
    Copies (ring.Ring.Insts.CoreCloneClone b) := by
  intro x
  have hb := hb x.storage
  simp [ring.Ring.Insts.CoreCloneClone.clone, hb, lift]

theorem runs_copies {E : Type} {e : core.clone.Clone E} (he : Copies e) :
    Copies (assemble.Runs.Insts.CoreCloneClone e) := by
  intro x
  have he := he x.rows
  simp [assemble.Runs.Insts.CoreCloneClone.clone, he, lift]

theorem flight_copies {E : Type} {e : core.clone.Clone E} (he : Copies e) :
    Copies (flight.Flight.Insts.CoreCloneClone e) := by
  intro x
  change flight.Flight.Insts.CoreCloneClone.clone e x = ok x
  unfold flight.Flight.Insts.CoreCloneClone.clone
  split
  · rfl
  · next arena h =>
    have he := he arena
    simp [he, ← h]

theorem conn_copies {B E : Type} {b : core.clone.Clone B} {e : core.clone.Clone E}
    (hb : Copies b) (he : Copies e) : Copies (conn.Conn.Insts.CoreCloneClone b e) := by
  intro x
  have h1 : assemble.Runs.Insts.CoreCloneClone.clone e x.sacked = ok x.sacked :=
    runs_copies he x.sacked
  have h2 : flight.Flight.Insts.CoreCloneClone.clone e x.flight = ok x.flight :=
    flight_copies he x.flight
  have h3 : ring.Ring.Insts.CoreCloneClone.clone b x.send_buffer = ok x.send_buffer :=
    ring_copies hb x.send_buffer
  have h4 : ring.Ring.Insts.CoreCloneClone.clone b x.recv_buffer = ok x.recv_buffer :=
    ring_copies hb x.recv_buffer
  have h5 : assemble.Runs.Insts.CoreCloneClone.clone e x.early = ok x.early :=
    runs_copies he x.early
  simp [conn.Conn.Insts.CoreCloneClone.clone, h1, h2, h3, h4, h5]

variable {M Buffer RunRows Rows Owes : Type}

/-- A clone of the TCP layer is the layer, on any memory whose own `Clone`
copies. -/
theorem tcp_copies (memory : memory.Memory M Buffer RunRows Rows Owes)
    {rows : core.clone.Clone Rows} {owed : core.clone.Clone Owes}
    (hrows : Copies rows) (howed : Copies owed) :
    Copies (Tcp.Insts.CoreCloneClone memory rows owed) := by
  intro x
  have hrows := hrows x.rows
  have howed := howed x.owed
  simp [Tcp.Insts.CoreCloneClone.clone, hrows, howed]

/-- The same on vectors: a vector of connections, each with vectors for its
buffers and runs. -/
theorem owned_copies
    (memory : memory.Memory M (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
      (alloc.vec.Vec (conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)))
      (alloc.vec.Vec Owed)) :
    Copies (Tcp.Insts.CoreCloneClone memory
      (core.clone.CloneallocvecVec (conn.Conn.Insts.CoreCloneClone
        (core.clone.CloneallocvecVec core.clone.CloneU8)
        (core.clone.CloneallocvecVec assemble.Run.Insts.CoreCloneClone)))
      (core.clone.CloneallocvecVec Owed.Insts.CoreCloneClone)) :=
  tcp_copies memory
    (copies_vec (conn_copies (copies_vec fun _ => rfl) (copies_vec run_copies)))
    (copies_vec owed_copies)

end TcpClone
