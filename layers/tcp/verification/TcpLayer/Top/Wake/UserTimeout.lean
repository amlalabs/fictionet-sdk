import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.UserTimeoutWake
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Wake.ByClock

/-! # TCP's wake comes no later than a user timeout

`wake_by_user_timeout` (RFC 9293 3.10.8), of a connection that has not ended, under every reading of the log in
which the connection has the window scale this host took from the peer's SYN. A user timeout that was over before the
host's clock is due at that clock. `wake_set_by_user_timeout`: there is such a wake, whatever time the arm holds
at. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_user_timeout (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {t : Nat}
    (over : userTimeoutExpiredAt c.agreed (entries log) t = true) :
    w.val ≤ max ((tcpForm config key cookieKey deviceMtu).clock l 0#u64) t := by
  rw [Rfc.clock, show callTime 0#u64 = 0 from rfl, Nat.zero_max, latest_eq_host_clock rel]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact wake_before_user_timeout_over inv run reads named member live first took over

theorem wake_set_by_user_timeout (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (early : (tcpForm config key cookieKey deviceMtu).clock l 0#u64 < U64.max / 2)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {t : Nat}
    (over : userTimeoutExpiredAt c.agreed (entries log) t = true) : w.val ≠ U64.max := by
  rw [Rfc.clock, show callTime 0#u64 = 0 from rfl, Nat.zero_max, latest_eq_host_clock rel] at early
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact TcpLayerLetGo.wake_set_by_user_timeout inv run early reads named member live first took over

end TcpTop
