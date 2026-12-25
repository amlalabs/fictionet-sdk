import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Top.Calls.NotRebuilt

/-! # A segment that the log of a dialled connection sent is on the record of its name

`sent_on_record`: under every reading. A log may hold a segment that is not on the record as sent only when the host made it
again from a SYN cookie (RFC 4987 3.6), and the name of an active OPEN has none (`not_rebuilt`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem sent_on_record (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Option Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive here b route))⟩ ∈
      toHostLog (project l))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} (member : c ∈ cs nm) {tx : Tx} (sent : tx ∈ txs c.proto) :
    ∃ x ∈ subLog nm (toHostLog (project l)), ∃ more, x.ev = .entry (.sent tx more) := by
  have record := reads.1 nm (mem_names_of_conn_mem opened)
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  obtain ⟨e, _, inLog, shape, read⟩ := TcpLayerTopCloseReopen.mem_proj_entries inside
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have onRecord := Uniq.events_of_tl record k c place _ inLog
  cases event <;> cases is
  cases e with
  | sent _ more =>
    cases read
    obtain ⟨x, mem, same⟩ := List.mem_map.mp (onRecord.resolve_right (by rcases shape with rfl | rfl <;> simp))
    rcases shape with rfl | rfl
    · exact ⟨x, mem, more, same⟩
    · exact (not_rebuilt rel opened (Uniq.mem_subLog mem) _ same).elim
  | user _ call => cases call <;> cases read
  | wire _ =>
    cases read
    have here : .wire (.sent tx) ∈ entries c.log := by
      rcases shape with rfl | rfl
      · exact TcpLayerTopCloseReopen.mem_entries_of_entry inLog
      · exact TcpLayerTopCloseReopen.mem_entries_of_rebuilt inLog
    exact (trace.1 _ here).elim
  | _ => cases read

#print axioms sent_on_record

end TcpTop
