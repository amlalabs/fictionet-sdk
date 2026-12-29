import FictionetLayerTcp

/-! # The places a connection has for runs of reported text

A host is given a table of rows, and each row brings its own table of runs (`Tcp::new`). `rowRuns` reads its length:
the number of runs of reported text the connection of that row can hold (`TcpProtoSpec.HostCalls.HostSackedSkipOk`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {M Bf Rn Rw Ow : Type}

/-- The run table of the row `row` of `rows` has `places` places. -/
def RowRuns (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw) (row places : Nat) : Prop :=
  ∃ (at_ : Usize) (conn : conn.Conn Bf Rn) (runs : Slice assemble.Run), at_.val = row ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok (some conn) ∧
    mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref conn.sacked.rows = ok runs ∧ runs.length = places

open Classical in
/-- The places of the run table of the row `row` of `rows`; 0 where there is no such row. -/
noncomputable def rowRuns (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw) (row : Nat) : Nat :=
  if known : ∃ places, RowRuns mem rows row places then Classical.choose known else 0

/-- What a host was made with: its configuration, and the places of each row's run table. -/
structure TcpHostConfig extends memory.Config where
  rowRuns : Nat → Nat

/-- A rule that does not ask for run tables reads the configuration alone. -/
instance : Coe TcpHostConfig memory.Config := ⟨TcpHostConfig.toConfig⟩

/-- What a host is made with that is given the configuration `config` and the rows `rows`. -/
noncomputable def tcpHostConfig (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config) (rows : Rw) :
    TcpHostConfig :=
  { config with rowRuns := rowRuns mem rows }

end TcpProtoSpec.HostCalls
