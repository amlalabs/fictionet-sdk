import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Quiet
import TcpLayer.Top.Calls.OpenNow

/-! # No connection stays open past its end

After a `prepare` that has no segment, at any time and under every reading of the log, no connection is in
TIME-WAIT for two MSL or more (RFC 9293 3.6.1). And at no time is one open that was not the first to close,
has the peer's FIN, and has its own FIN acknowledged (RFC 9293 3.10.7.4, LAST-ACK STATE). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle}

theorem time_wait_runs
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (waits : timeWait c.agreed (proj (entries log)) = true) :
    (tcpForm config key cookieKey deviceMtu).clock l now <
      twAnchor c.agreed (proj (entries log)) + 2 * mslMs := by
  rw [clock_of_rel rel]
  have sizes := rel.sizes_kept rel'
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  rw [sizes] at inv' reads
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact time_wait_not_over inv.toRel none_ inv'.toRel reads named member live waits

theorem last_ack_ends (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (passive : activeClose c.agreed (proj (entries log)) = false)
    (peer : (peerFinSeq c.agreed (proj (entries log))).isSome) :
    ourFinAcked c.agreed (proj (entries log)) = false := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact fin_not_acknowledged inv.toRel reads named member live passive peer

end TcpTop
