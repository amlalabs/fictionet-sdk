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

A clone of the TCP layer is the layer on the clone of its rows, with the same
resets owed and the same keys. A clone of a row is the row: its buffers, the
segments held out of order, those not acknowledged, its timers and its
congestion control.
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

/-- A clone of the TCP layer is the layer on the clone of its rows. -/
theorem tcp_clone (memory : memory.Memory M Buffer RunRows Rows Owes)
    {rows : core.clone.Clone Rows} {owed : core.clone.Clone Owes}
    (howed : Copies owed) {x : Tcp M Buffer RunRows Rows Owes} {copy : Rows}
    (hrows : rows.clone x.rows = ok copy) :
    (Tcp.Insts.CoreCloneClone memory rows owed).clone x = ok { x with rows := copy } := by
  have howed := howed x.owed
  simp [Tcp.Insts.CoreCloneClone.clone, hrows, howed]

end TcpClone
