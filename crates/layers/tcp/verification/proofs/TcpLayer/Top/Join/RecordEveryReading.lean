import TcpLayer.Lemmas.Handshake.Icmp.NoMatch

/-! # A record holds the same in every reading of the host's log -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv} {cs ds : Nat → List (Inc Msg)}

/-- `Uniq.recordAt_every_reading` for a host and its log: `cs` is the reading of the invariant, `ds` any. -/
theorem recordAt_same_reading (rel : TcpTopRel mem laws config key cookieKey deviceMtu s log h)
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs log)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) ds (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ HostForm.names (toHostLog log)) :
    recordAt ds (toHostLog log) nm = recordAt cs (toHostLog log) nm :=
  Uniq.recordAt_every_reading own reads
    (fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩)
    rel.opened.first (fun _ _ logged _ _ _ _ _ call opens => kept_activeOpen_local rel.kept logged call opens)
    (fun _ named _ last => TcpLayerTopHandshakeIcmpNoMatch.canonical_last own rows named last) named

end TcpLayerTopJoin
