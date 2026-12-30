import StackProofs.Top.Accept.DialsPolled
import StackProofs.Top.Accept.TcpNamesKept
import StackProofs.Top.Accept.TcpAlongTurns
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollTcpHostRanDial

/-! # When a public call gives a dial its number

A dial has no number until the first poll, and that poll gives it the clock's at its time. The number stays then
(`PublicReached.dial_clock`). An address or a neighbor that the program tells the stack chooses no number. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpTop (DialClock DialTo)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {nm : TcpName}
  {pair : Lookup.Pair AddressesRoutes.Address} {seen : List (PublicObservation p)}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The clock of the numbers reads the time of the call in microseconds, and zero before the time zero. -/
private theorem isnTime_now {state : p.State} (reached : PublicReached p state m) :
    (TcpEffect.isnTime state.ifaceState.stack.last_now state.ifaceState.clockMicros).val =
      state.ifaceState.now.micros.val.toNat := by
  have most : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := reached.lower.maxTime
  rw [max_instant_ms_val] at most
  have ms := last_now_eq_msOf reached.lower.maxTime reached.lower.timeRead
  have part : (⟨state.ifaceState.clockMicros.bv % 1000#64⟩ : U64).val = state.ifaceState.clockMicros.val % 1000 := rfl
  have top : U64.max = 18446744073709551615 := U64.max_eq
  have size : UScalar.size .U64 = 18446744073709551616 := by scalar_tac
  have cast : state.ifaceState.clockMicros.val = state.ifaceState.now.micros.val.toNat := by
    unfold iface.InterfaceOf.clockMicros
    split <;> scalar_tac
  unfold msOf at ms
  simp only [TcpEffect.isnTime, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, part, cast, size]
  rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)]
  scalar_tac

/-- A number chosen in a call from the time of the call on, and not after it, is the clock's at that time. -/
theorem isnTime_in_call {state : p.State} (reached : PublicReached p state m) {now : U64}
    (from_ : callTime state.ifaceState.stack.last_now ≤ now.val) (upTo : now.val ≤ state.ifaceState.stack.last_now.val) :
    (TcpEffect.isnTime now state.ifaceState.clockMicros).val = state.ifaceState.now.micros.val.toNat := by
  have most : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := reached.lower.maxTime
  rw [max_instant_ms_val] at most
  have top := U64.max_eq
  unfold callTime at from_
  obtain rfl : now = state.ifaceState.stack.last_now := UScalar.eq_of_val_eq (by omega)
  exact isnTime_now reached

/-- From its clock step on a poll moves the TCP table at its own time. -/
theorem _root_.StackGlue.Poll.PublicReached.polled_at (reached : PublicReached p before m) (call : PublicCall p before after)
    (polling : call.isPoll = true) :
    TcpTablePolled p.tcp p.udp after.ifaceState.stack.last_now (clockedSockets before.sockets
      after.ifaceState.stack.last_now after.ifaceState.clockMicros).tcp after.sockets := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, advance, moved⟩ := public_poll_tcp_table_polled p.storage.tcpLayer.rows p.storage.tcpEntries
      reached.lower.maxTime reached.lower.timeRead ran
    obtain ⟨input, _, _, _, entered, _⟩ := (public_poll_run_iff p.driver p.tcp p.udp _ _ _ _).mp ran
    obtain ⟨_, _, _, _, _, _, advance', _, _, receive, _⟩ := poll_before_egress_steps entered
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance'.symm.trans advance)
    have now := (poll_clock reached.lower.ready ran entered).trans
      ((show input.now = _ by cases receive <;> rfl).trans (advance_time_gives_now advance).symm)
    rwa [iface.InterfaceOf.clockMicros, ← now] at moved
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, advance, moved⟩ := reached.poll_egress_polled ran
    rwa [iface.InterfaceOf.clockMicros, advance_time_gives_now advance,
      ← poll_egress_clock reached.lower.ready ran advance] at moved
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, _, advance, moved⟩ := reached.poll_ingress_single_polled ran
    rwa [iface.InterfaceOf.clockMicros, advance_time_gives_now advance,
      ← poll_one_clock reached.lower.ready ran advance] at moved
  | _ => cases polling

/-- The way of the TCP table in a call that moves it as a poll does. -/
private theorem dial_moved {reads now micros : U64} (reached : PublicReached p before m)
    (there : PublicReached p after next) (follows : m.Follows seen next) (on : DialTo m.tcpLog nm pair)
    (clock : DialClock Mem before.sockets.tcp.host nm none)
    (moved : TcpTablePolled p.tcp p.udp reads (clockedSockets before.sockets now micros).tcp after.sockets)
    {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (slot : TcpLayerTopInv.SlotSome Mem after.sockets.tcp.host nm.row row) (same : row.generation = nm.generation)
    (open_ : row.incarnation.state ≠ .Closed) :
    row.incarnation.opened = .Active ∧ (row.incarnation.isn = .Due ∨ row.incarnation.isn = .Seated ∧
      ∃ now, callTime reads ≤ now.val ∧ now.val ≤ after.sockets.tcp.host.clock.val ∧
        row.incarnation.isn_chosen_at = TcpEffect.isnTime now micros) := by
  obtain ⟨rel, -, -, dials⟩ := reached.tcp
  obtain ⟨numbered, _, counted⟩ := TcpTop.named_number rel (mem_names_of_conn_mem on.2.choose_spec.1)
  have numbers := moved.chosen p.storage.tcpLayer p.storage.tcpEntries counted
  exact DialClock.step (s := (clockedSockets before.sockets now micros).tcp.host)
    (s' := tcpAtMtu after.sockets.tcp.host next.base.mtu) clock dials.marked (moved.name_kept numbered counted)
    (fun _ _ => numbers.new_number) there.tcp.1 (follows.tcpLog ▸ on.append) slot same open_

/-- **When a dial has its number.** One that had none has the clock's of this call, if the call is a poll. -/
theorem _root_.StackGlue.Poll.PublicReached.dial_clock (reached : PublicReached p before m) (due : TcpDueKept before)
    (call : PublicCall p before after) (there : PublicReached p after next)
    (follows : m.Follows seen next)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) (on : DialTo m.tcpLog nm pair)
    {chosen : Option Nat} (clock : DialClock Mem before.sockets.tcp.host nm chosen) :
    DialClock Mem after.sockets.tcp.host nm (chosen.or
      (if call.isPoll then some after.ifaceState.now.micros.val.toNat else none)) := by
  obtain ⟨rel, -, -, dials⟩ := reached.tcp
  cases chosen with
  | some time =>
    exact clock.stays dials.marked (reached.name_kept call (mem_names_of_conn_mem on.2.choose_spec.1))
  | none =>
  have most : after.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := there.lower.maxTime
  rw [max_instant_ms_val] at most
  have top := U64.max_eq
  cases polling : call.isPoll with
  | true =>
    intro row slot same open_
    obtain ⟨active, none_ | ⟨seated, now, from_, upTo, chosen⟩⟩ :=
      dial_moved reached there follows on clock (reached.polled_at call polling) slot same open_
    · exact absurd ⟨none_, active⟩ (due.dials_polled reached there call ((polls_shownBy call).trans polling) slot open_)
    · exact ⟨active, seated, (congrArg (·.val) chosen).trans (isnTime_in_call there from_ (upTo.trans early))⟩
  | false =>
    rcases reached.tcp_moved call polling with moved | ⟨_, ran⟩
    · -- No time is after the last one.
      obtain ⟨_, _, moved⟩ := moved 18446744073709551615#u64
      intro row slot same open_
      obtain ⟨active, none_ | ⟨_, now, from_, upTo, _⟩⟩ := dial_moved reached there follows on clock moved slot same open_
      · exact ⟨active, none_⟩
      · unfold callTime at from_
        rw [show (18446744073709551615#u64).val = 18446744073709551615 from rfl] at from_
        omega
    · exact ran.unnumbered rel dials.marked on clock

#print axioms PublicReached.dial_clock

end StackAccept
