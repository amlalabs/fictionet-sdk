import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Cookie.Tag

/-! # No incarnation log holds a CLOSE entered as a wire event

`TcpTopRel.only_logged` (`OnlyLogged`): the native history enters every
CLOSE as the application call `Entry.user t .close`, never as the wire event
`Entry.wire (.closeRequested t)`. An entry of an incarnation's log is an event
of its record (`wire_close_origin`: a LISTEN or reopen carried prefix holds
only settings and the SYN, a resumed one comes from an earlier log of the
record), so no incarnation of any record holds the wire form either.

`TcpTopRel.no_wire_close_entries` reads that for the incarnation a slot's
`RowMatchesInc` is matched against, in one line from the relation, the
record readings and the match.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopNoWireClose

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Every connection log of a named record holds no CLOSE in the wire form. -/
theorem no_wire_close_of_hostReads {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (logged : OnlyLogged (toHostLog l)) {nm : Nat} (named : nm ∈ names (toHostLog l))
    {inc : Inc Msg} (present : inc ∈ cs nm) :
    ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log := by
  intro t wire
  obtain ⟨tag, member, shape⟩ :=
    TcpLayerTopHandshakeHostLog.wire_close_origin (reads.1 nm named) present wire
  exact logged.no_wire_close _ tag t (TcpLayerTopRecoverable.mem_subLog member) shape

variable {M Bf Rn Rw Ow : Type}

/-- The incarnation a row is matched against holds no CLOSE in the wire form. -/
theorem _root_.TcpLayerTopInv.TcpTopRel.no_wire_close_entries
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cs : Nat → List (Inc Msg)}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (present : inc ∈ cs nm) :
    ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log :=
  no_wire_close_of_hostReads reads rel.only_logged matched.in_names present

end TcpLayerTopNoWireClose
