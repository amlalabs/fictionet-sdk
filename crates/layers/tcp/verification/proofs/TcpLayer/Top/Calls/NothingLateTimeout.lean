import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.UserTimeout
import TcpLayer.Top.Calls.OpenNow

/-! # No connection stays open past its user timeout

After a `prepare` that has no segment, at any time, the user timeout of no open connection has run out (RFC 9293
3.10.8), under every reading of the log in which the connection has the window scale this host took from the peer's
SYN: of an option that is there more than once the first value. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle}

theorem user_timeout_runs
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (none_ : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project (l ++ es)))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {t : Nat}
    (upTo : t ≤ (tcpForm config key cookieKey deviceMtu).clock l now) :
    userTimeoutExpiredAt c.agreed (entries log) t = false := by
  rw [clock_of_rel rel] at upTo
  have sizes := rel.sizes_kept rel'
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  rw [sizes] at inv' reads
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact unexpired_before (user_timeout_not_over inv.toRel none_ inv' reads named member live first took) upTo

end TcpTop
