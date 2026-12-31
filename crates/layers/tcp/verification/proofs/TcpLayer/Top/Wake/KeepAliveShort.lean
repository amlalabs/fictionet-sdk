import TcpLayer.Lemmas.Late.KeepAliveShort
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # A keep-alive that is on has an interval under 2^62 milliseconds

Under every reading of the log, of the connection a record has now, ended or not. A program turns it off with
no interval; the layer lowers a longer one (RFC 9293 3.8.4). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem keep_alive_interval_short (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (on : (keepAliveNow tcpEndpointConfig (entries log)).1 = true) :
    (keepAliveNow tcpEndpointConfig (entries log)).2 < 2 ^ 62 := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact keep_alive_short inv.toRel reads named member on

end TcpTop
