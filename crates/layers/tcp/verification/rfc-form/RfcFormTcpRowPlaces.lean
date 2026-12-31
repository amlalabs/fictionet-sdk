import FictionetLayerTcp
import RfcFormTcpCalls

/-! # The memory of a host's connections

A host is given a table of rows, and each row brings its own buffers and run tables (`Tcp::new`, `Tcp::refit`); two
rows may differ. `RowPlaces` is their size, `rowPlaces` reads it from the table, and `TcpHostConfig` says it for each
connection, by the connection's name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {M Bf Rn Rw Ow : Type}

/-- The size of one connection's memory: the octets of its receive and send buffers, the runs of out-of-order text it
can hold, and the runs of reported text (`TcpProtoSpec.HostCalls.HostSackedSkipOk`). -/
structure RowPlaces where
  receive_bytes : Usize
  send_bytes : Usize
  early_runs : Usize
  runs : Usize

/-- The connection has memory: an octet in one of its buffers, or a place for reported text. A place of the table whose
socket gave its memory back has none (`Tcp::refit`). -/
def RowPlaces.HasMemory (places : RowPlaces) : Prop :=
  places.receive_bytes > 0#usize ∨ places.send_bytes > 0#usize ∨ places.runs > 0#usize

/-- What a host is configured with: the limits it was made with, and the memory of each connection, by its name. -/
structure TcpHostConfig extends memory.Config where
  places : Nat → RowPlaces

/-- The octets of the receive buffer of the connection `nm`. -/
abbrev TcpHostConfig.receive_bytes (config : TcpHostConfig) (nm : Nat) : Usize := (config.places nm).receive_bytes

/-- The places the connection `nm` has for runs of reported text. -/
abbrev TcpHostConfig.runs (config : TcpHostConfig) (nm : Nat) : Nat := (config.places nm).runs.val

/-- The buffers `receive` and `send` and the run tables `early` and `scoreboard` have the sizes `places`. No rule reads
`early_runs` beyond this size. -/
def MemoryHas (mem : memory.Memory M Bf Rn Rw Ow) (receive send : Bf) (early scoreboard : Rn) (places : RowPlaces) :
    Prop :=
  (∃ octets, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref receive = ok octets ∧
    Slice.len octets = places.receive_bytes) ∧
  (∃ octets, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref send = ok octets ∧
    Slice.len octets = places.send_bytes) ∧
  (∃ runs, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref early = ok runs ∧ Slice.len runs = places.early_runs) ∧
  ∃ runs, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref scoreboard = ok runs ∧ Slice.len runs = places.runs

/-- The row at the place `row` of `rows` has memory of the size `places`. -/
def RowHas (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw) (row : Nat) (places : RowPlaces) : Prop :=
  ∃ (at_ : Usize) (conn : conn.Conn Bf Rn), at_.val = row ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok (some conn) ∧
    MemoryHas mem conn.recv_buffer.storage conn.send_buffer.storage conn.early.rows conn.sacked.rows places

open Classical in
/-- The size of the memory at the place `row` of `rows`; nothing where there is no such row. -/
noncomputable def rowPlaces (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw) (row : Nat) : RowPlaces :=
  if known : ∃ places, RowHas mem rows row places then Classical.choose known
  else ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

/-- What a host is made with that is given the limits `config` and the rows `rows`. -/
noncomputable def tcpHostConfig (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config) (rows : Rw) :
    TcpHostConfig :=
  { config with places := fun nm => rowPlaces mem rows (nameRow nm) }

end TcpProtoSpec.HostCalls
