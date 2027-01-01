import TcpLayer.Top.Calls.NewCount
import TcpLayer.Top.Calls.NewHost

/-! # Each row of a new host has the memory of the row it came as -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopStart (placesOf rowPlaces_of_none rowPlaces_of_read)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

theorem new_row_places {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} (made : Tcp.new mem config arenas key = ok (some s)) (i : Usize) :
    rowPlaces mem s.rows i.val = rowPlaces mem arenas.rows i.val := by
  obtain ⟨_ | row, _, read, -⟩ := laws.rows.1 s.rows i
  · obtain ⟨n, given, counted, -⟩ := new_rows_count_kept laws.rows made
    have outside : n.val ≤ i.val := not_lt.mp fun inside =>
      have ⟨_, there⟩ := tcp_new_rows_populated laws.rows made counted i inside
      nomatch Library.ok_inj (read.symm.trans there)
    rw [rowPlaces_of_none read, rowPlaces_of_none (laws.rows.2.2.1 arenas.rows n i given outside)]
  · obtain ⟨was, given, cleared⟩ := (new_is laws.rows made).rows i row read
    rw [rowPlaces_of_read laws read, rowPlaces_of_read laws given]
    obtain ⟨_, -, receive⟩ := cleared.receive
    obtain ⟨_, -, send⟩ := cleared.send
    simp only [placesOf, receive, send, cleared.early, cleared.scoreboard]

end TcpTop
