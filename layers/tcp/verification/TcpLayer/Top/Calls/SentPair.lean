import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RecordPair

/-! # Where the segments of an active OPEN go

Every segment that TCP has on the record of an active OPEN goes from the local socket of the OPEN to its
remote one (`sent_pair`), also after TIME-WAIT was reopened. -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem sent_pair (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈
      toHostLog (project l))
    {x : Tagged Msg} (entry : .conn nm x ∈ toHostLog (project l)) {tx : Tx} {more : SendMore}
    (sent : x.ev = .entry (.sent tx more)) : x.pair = some ⟨⟨here, port⟩, remote⟩ := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, rows, -⟩ := base.witness
  exact pair_of_active reads (base.opened.first nm) (rows.rows.listen_start_clean nm (mem_names_of_conn_mem entry))
    (TcpLayerCookie.mem_subLog_of_conn_mem' opened) (TcpLayerCookie.mem_subLog_of_conn_mem' entry) sent

#print axioms sent_pair

end TcpTop
