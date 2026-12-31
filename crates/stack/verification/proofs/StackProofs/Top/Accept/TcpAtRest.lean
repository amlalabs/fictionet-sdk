import StackProofs.Acceptance.Program
import StackProofs.Effect.Facade.Clock
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpRulesOfCode
import TcpLayer.Top.Wake.ByClock

/-! # What the lemmas on a connection that is late read of a stack at rest

`reads_at_model`: a reading of the text's record of TCP is one of the model's record, in the words TCP's Top
asks it in. `AtRest.tcp_wake`: TCP's own wake is never or past the time the stack rests at (`AtRest.tcp_wake_past`: past
a time of the interface). `not_due_at_rest` joins the two: what TCP would have to wake for by then is not so.
`Stood.tcp_clock`, `Stood.clock_early`: TCP's clock is not past the stack's, which is 2^63 ms and more before never. So a
deadline a bounded wait after it is a time.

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
    (reads : HostReads (tcpHost codeOffsets (s.after r.tcpLog)) s.tcpKey 0 tcpEndpointConfig (toHostLog (project r.tcpLog)) cs
      (s.cookieKey.map codeOffsets.cookie))
    (now_ : current (cs nm) (subLog nm (toHostLog (project r.tcpLog))).length = some (c, log)) :
    nm ∈ names (toHostLog (project m.tcpLog)) ∧
      HostReads (tcpNamedConfigOf (m.base.tcpCfg.after m.tcpLog).receive_bytes m.base.mtu) m.base.tcpKey 0 tcpEndpointConfig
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

/-- What a connection is that would have TCP wake by `t`, but for `X`, is so in a stack at rest at `t` only if `X`. -/
theorem not_due_at_rest {g : Program} {t : Nat} {nm : fictionet_interface_streams.tcp.TcpName}
    {P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop} {X : Prop}
    (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) (late : ConnectionNow codeOffsets s r nm P)
    (due : ∀ {w : U64} {cs : Nat → List (Inc fictionet_interface_datagrams.IcmpMessage)}
      {c : Inc fictionet_interface_datagrams.IcmpMessage}
      {log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)},
      (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.wake
        (tcpAtMtu state.sockets.tcp.host m.base.mtu) = ok w →
      tcpNameId nm ∈ names (toHostLog (project m.tcpLog)) →
      HostReads (tcpNamedConfigOf (m.base.tcpCfg.after m.tcpLog).receive_bytes m.base.mtu) m.base.tcpKey 0 tcpEndpointConfig
        (toHostLog (project m.tcpLog)) cs (tcpCookieTags m.base.cookieKey) →
      current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project m.tcpLog))).length = some (c, log) →
      Took codeOffsets c.agreed (proj (entries log)) → P c log → (w.val ≤ t ∧ w.val ≠ U64.max) ∨ X) : X := by
  obtain ⟨cs, c, log, named, reads, now_, took, is_⟩ := late
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  exact (due run named reads now_ took is_).resolve_left (by omega)

/-- TCP's clock is not past the stack's. -/
theorem Stood.tcp_clock {g : Program} (stood : Stood codeOffsets s n state m g r) :
    state.sockets.tcp.host.clock.val ≤ state.ifaceState.stack.last_now.val :=
  stood.tcp.inTime.host_clock stood.with_.program stood.with_.reached stood.with_.holds stood.with_.records

/-- The stack's clock is 2^63 milliseconds and more before never. -/
theorem Stood.clock_early {g : Program} (stood : Stood codeOffsets s n state m g r) :
    state.ifaceState.stack.last_now.val + 9223372036854775808 < U64.max := by
  have most : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := stood.with_.reached.lower.maxTime
  rw [max_instant_ms_val] at most
  have top : (9223372036854775 : Nat) + 9223372036854775808 < U64.max := by scalar_tac
  omega

/-- The clock of TCP's record is not past a time of rest, and before the middle of its range. -/
theorem Stood.tcp_form_clock {g : Program} {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) :
    (TcpTop.tcpForm m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu).clock m.tcpLog 0#u64 ≤ t ∧
      (TcpTop.tcpForm m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu).clock m.tcpLog 0#u64 < U64.max / 2 := by
  rw [Machines.Rfc.clock, show Machines.callTime 0#u64 = 0 from rfl, Nat.zero_max,
    TcpTop.latest_eq_host_clock stood.with_.reached.tcp.1]
  have clock := stood.tcp_clock
  have early := stood.clock_early
  have := U64.max_eq
  exact ⟨clock.trans rest.clock, show state.sockets.tcp.host.clock.val < _ by omega⟩

end StackAccept
