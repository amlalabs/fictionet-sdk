import StackProofs.Top.Accept.DialClockCalls
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.SynInTurn
import TcpLayer.Top.Calls.DialNumber

/-! # The number in the SYNs of a dial

`CallRan.dial_number`: a SYN that a call puts on the record of a dial has the number that the clock gave the dial, in this
call or before it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv (SlotSome)
open TcpTop (DialClock DialTo SynOn clockNumber synOn_append)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {device : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {s : Settings} {n : Nat} {items : List UdpItem} {g : Program} {r : Records} {step : Step} {flow : Flow} {nm : TcpName}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem polls_of_turn {steps : List (IpStepMade p.ip p.TransportTurn)} (listed : call.IpSteps steps)
    {made : IpStepMade p.ip p.TransportTurn} (inside : made ∈ steps) {turn : p.TransportTurn}
    (kind : made.kind.turn = some turn) : call.isPoll = true := by
  have quiet := listed.no_turns
  cases call <;> first
    | rfl
    | exact nomatch (quiet _ inside).symm.trans (IpStepKind.states_of_turn kind)

/-- Only a poll puts a SYN on record. -/
theorem CallRan.polls_of_syn (c : CallRan codeOffsets s n call m next seen device calls items g r step) {tx : Tx}
    (syn : SynOn (PublicObservation.tcpSteps seen) nm tx) : polls step.call = true := by
  obtain ⟨_, listed, steps⟩ := c.ordered.valid.ipSteps
  obtain ⟨row, inside, ⟨turn, kind⟩, -⟩ :=
    syn_in_turn steps.models c.stood.with_.reached (.refl m) (.same rfl) c.there syn
  rw [c.ran.shown.said, polls_shownBy]
  exact polls_of_turn listed (List.mem_map_of_mem inside) kind

/-- **The number in a SYN of a dial**: the one that the clock gave the dial, in this call or before it. -/
theorem CallRan.dial_number (c : CallRan codeOffsets s n call m next seen device calls items g r step)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) (dialled : DialTo m.tcpLog nm flow.pair)
    {chosen : Option Nat} (clock : DialClock Mem before.sockets.tcp.host nm chosen) {tx : Tx}
    (syn : SynOn (PublicObservation.tcpSteps seen) nm tx) :
    clockNumber s.tcpKey flow.pair (chosen.getD step.now.toNat) = some tx.seg.header.seq := by
  have ⟨reached, there, ordered, ran, holds⟩ := (⟨c.stood.with_.reached, c.there, c.ordered, c.ran, c.stood.with_.holds⟩ :
    PublicReached p before m ∧ PublicReached p after next ∧ call.Ordered m next seen device calls ∧ RunStepOf call step ∧
      HoldsSettings s m)
  obtain ⟨rel, -, -, dials⟩ := reached.tcp
  obtain ⟨_, x, opened, active⟩ := dialled
  have named := mem_names_of_conn_mem opened
  obtain ⟨_, listed, steps⟩ := ordered.valid.ipSteps
  obtain ⟨made, inside, ⟨turn, kind⟩, part, during, ⟨rest, all⟩, first, follows, new⟩ :=
    syn_in_turn steps.models reached (.refl m) (.same rfl) there syn
  obtain ⟨-, -, -, _, here⟩ := (rows_stand steps.models made inside).1.transport turn kind
  rw [List.nil_append] at all
  generalize made.after = mid at follows here
  have follows := first.trans follows
  have syn : SynOn (PublicObservation.tcpSteps (part ++ during)) nm tx := by
    rw [PublicObservation.tcpSteps_append]; exact synOn_append.mpr (.inr new)
  obtain ⟨old, prior, was, open_⟩ := TcpTop.held_of_new_syn rel (rel_follows here follows) opened active syn
  obtain ⟨runs, numbers⟩ := reached.tcp_along_turns listed (List.mem_map_of_mem inside) kind
  obtain ⟨row, slot, front⟩ := runs.forth nm.row old prior
  have onward := TcpTop.Onward.of_held front.toHeldAs
  have passive := (dials.marked nm.row old prior).1
  have had := clock old prior was open_
  obtain ⟨rel', -, -, dials'⟩ := here.tcp
  have went : next.tcpLog = mid.tcpLog ++ PublicObservation.tcpSteps rest := by
    rw [ordered.valid.follows.tcpLog, follows.tcpLog, ← all, PublicObservation.tcpSteps_append,
      List.append_assoc]
  have number := dials'.numbered.now rel' nm row flow.pair x tx slot (front.generation.trans was)
    (onward.dial.opened.trans had.1) (by
      rw [follows.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append]
      exact List.mem_append_left _ opened) active (follows.tcpLog ▸ synOn_append.mpr (.inr syn))
  have clocked (port : row.incarnation.ends.remote_port ≠ 0#u16) :
      row.incarnation.isn_chosen_at.val = chosen.getD step.now.toNat := by
    cases chosen with
    | some time => exact (had.stays onward passive).2.2
    | none =>
      obtain ⟨_, prior', new⟩ := (numbers (TcpTop.named_number rel named).2.2).new_number slot
      obtain rfl := TcpLayerTopJoin.SlotSome.unique prior prior'
      obtain ⟨-, due | ⟨-, now, from_, upTo, chosen⟩⟩ := had.step onward passive new port
      · exact nomatch due.symm.trans number.seated
      have here_ : mid.tcpRules.latest mid.tcpLog = turn.nextSockets.tcp.host.clock.val :=
        (TcpTop.latest_eq_host_clock rel' :)
      have last : next.tcpRules.latest next.tcpLog = after.sockets.tcp.host.clock.val :=
        (TcpTop.latest_eq_host_clock there.tcp.1 :)
      have same : next.tcpRules = mid.tcpRules := by
        rw [PublicModel.tcpRules, PublicModel.tcpRules, ordered.valid.follows.base, follows.base]
      rw [same, went, IpLayerTop.latest_append, here_] at last
      rw [Option.getD_none, ran.shown.clock_after, chosen]
      exact isnTime_in_call there from_ (upTo.trans ((le_max_left ..).trans last.le |>.trans early))
  have is := number.clockNumber
  rwa [follows.base, ← holds.tcpKey, clocked fun none_ => ‹flow.pair.remoteSocket.port ≠ 0› ?_] at is
  rw [← number.ends, TcpLayerTopInv.endsToPair, none_]; rfl

#print axioms CallRan.dial_number

end StackAccept
