import TcpLayer.Top.Wake.RowWakes
import TcpLayer.Lemmas.Late.UserTimeoutWake
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.Probe
import TcpLayer.Top.Wake.PutOffWakes

/-! # TCP's wake comes no later than a user timeout

`wake_by_user_timeout` (RFC 9293 3.10.8), of a connection that has not ended, under every reading of the log in
which the connection has the window scale this host took from the peer's SYN. A user timeout that was over before the
host's clock is due at that clock. `wake_set_by_user_timeout`: there is such a wake, whatever time the arm holds
at. The timeout runs for a segment that was sent or put off, or for the probes of a closed window, and each has a wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_user_timeout (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log))) {t : Nat}
    (over : userTimeoutExpiredAt c.agreed (entries log) t = true) : w.val ≠ U64.max := by
  rcases waits_of_expired over with ⟨y, waits⟩ | waits
  · rw [Rfc.clock, show callTime 0#u64 = 0 from rfl, Nat.zero_max, latest_eq_host_clock rel] at early
    obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨member, rfl⟩ := open_now reads named now_
    exact wake_set_by_unacknowledged inv run early reads named member live first took waits
  have closed : WaitsClosed c.agreed (entries log) := by
    obtain ⟨member, rfl⟩ := open_now reads named now_
    exact TcpLayerLate.closed_of_windowWaits reads named member waits
  obtain ⟨k, long⟩ : ∃ k, (entries log).length = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun none_ => by
      rw [List.length_eq_zero_iff.mp none_] at closed; exact absurd closed.1.1 Bool.false_ne_true
  have stood : StoodFrom (WaitsClosed c.agreed) (entries log) (k + 1) :=
    ⟨long.ge, fun j low high => by rwa [List.take_of_length_le (by omega)]⟩
  exact (wake_set_by_probe rel (row_wakes rel run) early reads named now_ live first took stood
    (List.getElem?_eq_getElem (by omega))).elim id (wake_set_by_put_off rel run)

end TcpTop
