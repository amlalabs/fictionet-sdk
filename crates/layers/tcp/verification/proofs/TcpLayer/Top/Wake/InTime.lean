import TcpLayer.Lemmas.Late.Expired
import TcpLayer.Lemmas.Late.KeepAlive
import TcpLayer.Lemmas.Late.Quiet
import TcpLayer.Lemmas.Late.Resend
import TcpLayer.Lemmas.Late.Wake
import TcpLayer.Top.Calls.OpenNow

/-! # TCP's wake comes no later than an ACK, a resend or a keep-alive is late or a connection should end

Under every reading of the log, of a connection that has not ended:

* RFC 9293 3.8.6.3 (MUST-40): an ACK owed is not 500 ms late before the wake, unless the layer below put
  the connection off at the host's time and nothing let it go since (`PutOff`).
* RFC 6298 section 5: some entry of the log started the retransmission timer of the segment that waits for it,
  and the timeout after that entry is not over before the wake, with the same exception. The reading takes the
  host's value of a Window Scale option the peer's SYN has twice (`option`, the first).
* RFC 9293 3.10.8: after an expiry of that timer which no segment answered the wake is at once, with the same
  exception, unless R2 stopped the segment that waits (`StoppedByR2`).
* RFC 9293 3.6.1: TIME-WAIT is not over before the wake.
* RFC 9293 3.8.4: the first keep-alive of an established connection with nothing outstanding or queued is due
  at most a millisecond before the wake, with the same exception. `t` is no earlier than any segment or user call of
  the connection. The reading takes the host's value of a repeated Window Scale option here, too, for the windows
  tell a keep-alive from a window probe.

`last_ack_ends` says that a connection that was not the first to close, and has the peer's FIN, has none of
its own acknowledged, so it never waits to be ended. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64}

theorem wake_by_late_ack (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    {i : Nat} {x : Rx} {more : RecvMore} (came : (entries log)[i]? = some (.received x more))
    (owes : needsAck c.agreed (proj ((entries log).take i)) x = true)
    (none_after : ∀ j t more, i < j → (entries log)[j]? = some (.sent t more) →
      acksRx c.agreed (proj ((entries log).take i)) x t = false) :
    w.val ≤ x.t + ackDelayMs ∨
      PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact wake_before_late_ack inv.toRel run reads named member live
    (unacked_of_entries ((reads.1 nm named).2.2.2.2.2.2.2.2 c member) came owes none_after)

theorem wake_by_resend (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {y : UInt32}
    (waits : earliestRtoPosition c.agreed (entries log) = some y)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true)) :
    (∃ k e, (entries log)[k]? = some e ∧
      TcpLayerTimerStart.startsTimer c.agreed ((entries log).take k) y e ∧
      TcpLayerTimerStart.StillRuns c.agreed (entries log) k e ∧
      (w.val : Rat) ≤ e.time + TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto c.agreed
        ((entries log).take (reactionEnd (entries log) k))) ∨
      PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact TcpLayerLate.wake_before_resend inv run reads named member live waits first took

theorem wake_by_expired (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false) (late : ¬ RetransmittedOnExpiry c.agreed (entries log)) {y : UInt32}
    (waits : earliestRtoPosition c.agreed (entries log) = some y)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true))
    {t : Nat} (later : s.clock.val ≤ t) :
    w.val = 0 ∨ PutOff mem s nm ∨ StoppedByR2 c.agreed (entries log) y t := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact TcpLayerLate.wake_at_expiry inv run reads named member live late waits first took later

theorem wake_by_time_wait (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log))
    (live : ended (proj (entries log)) = false)
    (on : (keepAliveNow tcpEndpointConfig (entries log)).1 = true)
    (up : established c.agreed (proj (entries log)) = true)
    (idle : (sndState c.agreed (proj (entries log))).una = (sndState c.agreed (proj (entries log))).nxt)
    (noText : queued c.agreed (entries log) = 0) (open_ : (entries log).any Entry.closeCall = false)
    (unanswered : keepAlivesUnanswered c.agreed (entries log) = 0)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest → syn.wsValues ≠ [] →
      c.agreed.sndShift = effectiveShift (option syn.wsValues) ∨
        (c.agreed.sndShift = 0 ∧ (ourSyns (proj (entries log))).any (·.wsValues.isEmpty) = true))
    {t : Nat}
    (sent : ∀ x more, .sent x more ∈ entries log → x.t ≤ t)
    (received : ∀ x more, .received x more ∈ entries log → x.t ≤ t)
    (called : ∀ at_ call, .user at_ call ∈ entries log → at_ ≤ t) :
    w.val ≤ t + (keepAliveNow tcpEndpointConfig (entries log)).2 + 1 ∨
      PutOff mem s nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  refine wake_before_keep_alive inv.toRel run reads named member live on up idle noText open_ unanswered first took
    fun e there moves => ?_
  cases e with
  | sent x more => exact sent x more there
  | received x more => exact received x more there
  | user at_ call => exact called at_ call there
  | _ => exact moves.elim

end TcpTop
