import IpLayer.Top.Rfc.IpRelClose
import StackProofs.Acceptance.NotAlone
import StackProofs.Effect.Iface.ImplNow
import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.TcpRulesOfCode
import TcpLayer.Lemmas.Late.Clock

/-! # TCP's clock is not past the clock of the interface

`TcpInTime` says it of the text: no event of TCP's record is later than the time TCP has, and that is not later
than the interface's clock. It holds at the start (`TcpInTime.start`), and one call keeps it (`TcpInTime.step`).

`TcpInTime.host_clock` reads it off the native host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- TCP's record ends no later than the time TCP has, which is not past the clock. -/
structure TcpInTime (o : Offsets) (s : Settings) (g : Program) (r : Records) : Prop where
  record : (tcpRules o s).latest r.tcpLog ≤ g.tcpNow
  clock : g.tcpNow ≤ msOf g.now

/-- TCP is in time before the first call. -/
theorem TcpInTime.start : TcpInTime o s { limit := s.receiveLimit, now := s.started } {} :=
  ⟨Nat.le_refl _, Nat.zero_le _⟩

/-- A call keeps TCP in time. -/
theorem TcpInTime.step (inTime : TcpInTime o s g r) {told : Program} {more : Records} {step : Step} {tcpNow : Nat}
    (shown : CallShows o s g r more step tcpNow) :
    TcpInTime o s (told.after o s step (r.and more) more tcpNow) (r.and more) := by
  have now : tcpNow = if polls step.call then msOf step.now else g.tcpNow := shown.tcpClock
  have added := IpLayerTop.latest_le_of_at _ _ _ shown.tcp.«at»
  rw [← now] at added
  have grown : g.tcpNow ≤ tcpNow ∧ tcpNow ≤ msOf step.now := by
    have := msOf_mono shown.clock.after
    have := inTime.clock
    rw [now]
    split <;> omega
  refine ⟨?_, grown.2⟩
  show (tcpRules o s).latest (r.tcpLog ++ more.tcpLog) ≤ tcpNow
  have := inTime.record
  rw [IpLayerTop.latest_append]
  omega

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- The clock of the native host is not past the stack's. -/
theorem TcpInTime.host_clock (inTime : TcpInTime codeOffsets s g r) (program : ProgramOf codeOffsets s state g r)
    (reached : PublicReached p state m) (holds : StackAcceptJoin.HoldsSettings s m) {n : Nat}
    (records : RecordsOf n m r) :
    state.sockets.tcp.host.clock.val ≤ state.ifaceState.stack.last_now.val := by
  have record := inTime.record
  rw [tcpRules_code, holds.tcp, holds.mtu, holds.tcpKey, holds.cookieKey, records.tcpLog] at record
  have clock := TcpTop.clock_of_rel reached.tcp 0#u64
  have zero : Machines.callTime 0#u64 = 0 := rfl
  unfold Machines.Rfc.clock at clock
  rw [zero, Nat.zero_max, Nat.max_zero] at clock
  obtain ⟨now, read, knew⟩ := program.now
  obtain rfl := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans read)
  have ms := StackAcceptJoin.last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  rw [ms, ← knew]
  exact (clock ▸ record).trans inTime.clock

#print axioms TcpInTime.start
#print axioms TcpInTime.step
#print axioms TcpInTime.host_clock

end StackAccept
