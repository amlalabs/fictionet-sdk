import StackProofs.Acceptance.Program
import StackProofs.Effect.Facade.Clock
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpRulesOfCode

/-! # What the lemmas on a connection that is late read of a stack at rest

`reads_at_model`: a reading of the text's record of TCP is one of the model's record, in the words TCP's Top
asks it in. `AtRest.tcp_wake`: TCP's own wake is never or past the time the stack rests at (`AtRest.tcp_wake_past`: past
a time of the interface).
`Stood.tcp_clock_early`: TCP's clock is 2^62 ms and more before never, so a deadline a bounded wait after it
is a time.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin TcpLayerTopJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {r : Records}

/-- A reading of the record the text has is a reading of the model's record. -/
theorem reads_at_model (holds : HoldsSettings s m) (records : RecordsOf n m r) {nm : Nat}
    {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)}
    {c : Inc fictionet_interface_datagrams.IcmpMessage}
    {log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)}
    (named : nm ∈ names (toHostLog (project r.tcpLog)))
    (reads : HostReads (tcpHost codeOffsets s) s.tcpKey 0 tcpEndpointConfig (toHostLog (project r.tcpLog)) cs
      (s.cookieKey.map codeOffsets.cookie))
    (now_ : current (cs nm) (subLog nm (toHostLog (project r.tcpLog))).length = some (c, log)) :
    nm ∈ names (toHostLog (project m.tcpLog)) ∧
      HostReads (tcpLocalConfigOf m.base.tcpCfg.receive_bytes m.base.mtu) m.base.tcpKey 0 tcpEndpointConfig
        (toHostLog (project m.tcpLog)) cs (tcpCookieTags m.base.cookieKey) ∧
      current (cs nm) (subLog nm (toHostLog (project m.tcpLog))).length = some (c, log) := by
  rw [tcpHost_code, codeOffsets_cookie, holds.tcp, holds.mtu, holds.tcpKey, holds.cookieKey, records.tcpLog] at reads
  rw [records.tcpLog] at named now_
  exact ⟨named, reads, now_⟩

/-- At rest at `t`, TCP's wake is never or past `t`. -/
theorem AtRest.tcp_wake {t : Nat} (rest : AtRest state t) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) :
    ∃ w, (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.wake
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) = ok w ∧ (w.val = U64.max ∨ t < w.val) := by
  obtain ⟨_, selected, -, -⟩ := reached.wake_in_time table
  obtain ⟨_, w, _, -, -, run, past, -⟩ := rest.layers selected
  exact ⟨w, (TcpLayerTop.wake_mtu _ m.base.mtu).trans run, past⟩

/-- At rest at a time of the interface, TCP's wake is past it: never is past every such time. -/
theorem AtRest.tcp_wake_past {clock : Int} (rest : AtRest state (msOf clock)) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) :
    ∃ w, (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.wake
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) = ok w ∧ msOf clock < w.val := by
  obtain ⟨w, run, past⟩ := rest.tcp_wake reached table
  have some_ : 0 < U64.max := by scalar_tac
  exact ⟨w, run, past.elim (fun never => by unfold msOf; omega) id⟩

/-- TCP's clock is 2^62 milliseconds and more before never. -/
theorem Stood.tcp_clock_early {g : Program} (stood : Stood codeOffsets s n state m g r) :
    state.sockets.tcp.host.clock.val + 4611686018427387904 < U64.max := by
  have clock := stood.tcp.inTime.host_clock stood.with_.program stood.with_.reached stood.with_.holds
    stood.with_.records
  have most : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := stood.with_.reached.lower.maxTime
  rw [max_instant_ms_val] at most
  have top : (9223372036854775 : Nat) + 4611686018427387904 < U64.max := by scalar_tac
  omega

end StackAccept
