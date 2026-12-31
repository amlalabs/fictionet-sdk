import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Top.Calls.NotRebuilt

/-! # What the log of a dialled connection holds is on the record of its name

`entry_on_record`: under every reading. A log may hold an entry that is not on the
record only when the host made it again from a SYN cookie (RFC 4987 3.6), and the name of an active OPEN has none
(`not_rebuilt`), or when it is the segment that opened the connection again. -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem entry_on_record (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm t : Nat}
    {pair : Option (Lookup.Pair Address)} {here : Option Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive here b route))⟩ ∈
      toHostLog (project l))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} (member : c ∈ cs nm) {e : Entry Msg} (inside : e ∈ entries c.log) (own : ∀ y m, e ≠ .received y m)
    (whole : ∀ t bytes o, e ≠ .optionReset t bytes o) : ∃ x ∈ subLog nm (toHostLog (project l)), x.ev = .entry e := by
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  have onRecord {v : Ev Msg} (there : v ∈ c.log) (is : ∀ y m, v ≠ .entry (.received y m)) :=
    List.mem_map.mp ((Uniq.events_of_tl (reads.1 nm (mem_names_of_conn_mem opened)) k c place _ there).resolve_right
      fun ⟨y, m, same⟩ => is y m same)
  rcases TcpLayerTopTimersTickReads.mem_entries inside with there | again | ⟨t, bytes, o, is⟩
  · exact onRecord there fun y m same => own y m (Ev.entry.inj same)
  · obtain ⟨x, mem, is⟩ := onRecord again fun _ _ same => by cases same
    exact (not_rebuilt rel opened (Uniq.mem_subLog mem) _ is).elim
  · exact (whole t bytes o is).elim

/-- A segment that a log sent is an entry of it. -/
theorem sent_in_log {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    {nm : Nat} (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log) {c : Inc Message}
    (member : c ∈ cs nm) {tx : Tx} (sent : tx ∈ txs c.proto) : ∃ more, .sent tx more ∈ entries c.log := by
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp inside
  cases event <;> cases is
  cases e with
  | sent _ more => cases read; exact ⟨more, inside⟩
  | user _ call => cases call <;> cases read
  | wire _ => cases read; exact (trace.1 _ inside).elim
  | _ => cases read

#print axioms entry_on_record
#print axioms sent_in_log

end TcpTop
