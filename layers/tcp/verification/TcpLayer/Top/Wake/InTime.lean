import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.KeepAlive
import TcpLayer.Lemmas.Late.Quiet
import TcpLayer.Lemmas.Late.Wake

/-! # TCP's wake comes no later than an ACK or a keep-alive is late or a connection should end

Under every reading of the log, of a connection that has not ended:

* RFC 9293 3.8.6.3 (MUST-40): an ACK owed is not 500 ms late before the wake, unless the layer below put
  the connection off at the host's time, and the log says so. What lets it go again is not TCP's to say.
* RFC 9293 3.6.1: TIME-WAIT is not over before the wake.
* RFC 9293 3.8.4: the first keep-alive of an established connection with nothing outstanding is not due
  before the wake, unless the layer below put the connection off at the host's time. `t` is no earlier
  than any segment or user call of the connection.

`last_ack_ends` says that a connection that was not the first to close, and has the peer's FIN, has none of
its own acknowledged, so it never waits to be ended. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_late_ack (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    {i : Nat} {x : Rx} {more : RecvMore} (came : (entries log)[i]? = some (.received x more))
    (owes : needsAck c.agreed (proj ((entries log).take i)) x = true)
    (none_after : ∀ j t more, i < j → (entries log)[j]? = some (.sent t more) →
      acksRx c.agreed (proj ((entries log).take i)) x t = false) :
    w.val ≤ x.t + ackDelayMs ∨
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l 0#u64) nm ∈ project l := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact wake_before_late_ack inv.toRel run reads named member live
    (unacked_of_entries ((reads.1 nm named).2.2.2.2.2.2.2.2 c member) came owes none_after)

theorem wake_by_time_wait (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (waits : timeWait c.agreed (proj (entries log)) = true) :
    w.val ≤ twAnchor c.agreed (proj (entries log)) + 2 * mslMs := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact wake_before_time_wait_over inv.toRel run reads named member live waits

theorem wake_by_keep_alive (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (on : (keepAliveNow tcpEndpointConfig (entries log)).1 = true)
    (up : established c.agreed (proj (entries log)) = true)
    (idle : (sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt)
    (open_ : (entries log).any Entry.closeCall = false)
    (first : keepAlivesUnanswered c.agreed (proj (entries log)) = 0) {t : Nat}
    (sent : ∀ x more, .sent x more ∈ entries log → x.t ≤ t)
    (received : ∀ x more, .received x more ∈ entries log → x.t ≤ t)
    (called : ∀ at_ call, .user at_ call ∈ entries log → at_ ≤ t) :
    w.val ≤ t + (keepAliveNow tcpEndpointConfig (entries log)).2 ∨
      CallsEv.deferred ((tcpForm config key cookieKey deviceMtu).clock l 0#u64) nm ∈ project l := by
  rw [clock_of_rel rel, show callTime 0#u64 = 0 from rfl, Nat.max_zero]
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  refine wake_before_keep_alive inv.toRel run reads named member live on up idle open_ first
    fun e there moves => ?_
  cases e with
  | sent x more => exact sent x more there
  | received x more => exact received x more there
  | user at_ call => exact called at_ call there
  | _ => exact moves.elim

end TcpTop
