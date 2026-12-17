import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLayerFrame
import StackProofs.Top.Glue.PollUdpConfiguredEgress

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem UdpAddLayerFrame.next_row {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {i : Usize} {old : Socket U P}
    (read : (udpRowsOf udp).row before.rows i = ok (some old)) :
    ∃ bit, (udpRowsOf udp).row after.rows i = ok (some { old with deferred := bit }) := by
  rcases frame.row_read read with unchanged | ⟨_, cleared⟩
  · exact ⟨old.deferred, unchanged⟩
  · exact ⟨false, cleared⟩

private theorem UdpAddLayerFrame.prev_row {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {i : Usize} {next : Socket U P}
    (read : (udpRowsOf udp).row after.rows i = ok (some next)) :
    ∃ old bit, (udpRowsOf udp).row before.rows i = ok (some old) ∧ next = { old with deferred := bit } := by
  rcases frame.row i with unchanged | ⟨old, original, _, cleared⟩
  · exact ⟨next, next.deferred, unchanged.symm.trans read, rfl⟩
  · exact ⟨old, false, original, Option.some.inj (Library.ok_inj (read.symm.trans cleared))⟩

private theorem UdpAddLayerFrame.prev_none {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {i : Usize}
    (read : (udpRowsOf udp).row after.rows i = ok none) :
    (udpRowsOf udp).row before.rows i = ok none := by
  rcases frame.row i with unchanged | ⟨old, _, _, cleared⟩
  · exact unchanged.symm.trans read
  · cases Library.ok_inj (read.symm.trans cleared)

/-- Changing only empty-row deferrals during actual allocation leaves the
unchanged RFC UDP simulation, row domains, ports, queues and bootstrap mode. -/
theorem UdpAddLayerFrame.sim {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {c : Cfg} {model : Udp.Host.Run} {seen : List Up'} {n : Usize}
    (sim : Sim (udpMemOf udp) c before model seen n) :
    Sim (udpMemOf udp) c after model seen n := by
  obtain ⟨g, getQueue, emptyQueue, allQueues⟩ := sim.rows
  refine sim_frame sim [.rows] [] (by sim_same <;> rw [frame.fields]) (by sim_kept) ?_
  sim_rest
  case count => exact frame.count.trans sim.count
  case slots =>
    rw [← sim.slots]
    refine udpSlotCount_replace (udpRowsOf udp) sim.count (frame.count.trans sim.count) fun i _ => ?_
    constructor
    · rintro ⟨next, read⟩
      obtain ⟨old, _, found, _⟩ := frame.prev_row read
      exact ⟨old, found⟩
    · rintro ⟨old, read⟩
      obtain ⟨bit, found⟩ := frame.next_row read
      exact ⟨{ old with deferred := bit }, found⟩
  case ports =>
    intro p
    rw [sim.ports p]
    constructor
    · rintro ⟨i, old, bound, port⟩
      obtain ⟨bit, read⟩ := frame.next_row bound.row
      exact ⟨i, { old with deferred := bit }, ⟨bound.lt, read, bound.bound⟩, port⟩
    · rintro ⟨i, next, bound, port⟩
      obtain ⟨old, _, read, rfl⟩ := frame.prev_row bound.row
      exact ⟨i, old, ⟨bound.lt, read, bound.bound⟩, port⟩
  case apart =>
    intro i j a b iBound jBound readA readB portA portB distinct
    obtain ⟨a₀, _, priorA, rfl⟩ := frame.prev_row readA
    obtain ⟨b₀, _, priorB, rfl⟩ := frame.prev_row readB
    exact sim.apart i j a₀ b₀ iBound jBound priorA priorB portA portB distinct
  case rows =>
    refine ⟨g, ?_, fun i inside read => emptyQueue i inside (frame.prev_none read), allQueues⟩
    intro i next inside read
    obtain ⟨before, bit, old, rfl⟩ := frame.prev_row read
    exact row_deferred_congr (getQueue i before inside old) bit
  case boot =>
    exact boot_congr sim.boot rfl
      (fun _ _ _ read => by
        obtain ⟨bit, found⟩ := frame.next_row read
        exact ⟨_, found, ⟨rfl, rfl, rfl, rfl⟩⟩)
      (fun _ _ _ read => by
        obtain ⟨old, _, found, rfl⟩ := frame.prev_row read
        exact ⟨old, found, ⟨rfl, rfl, rfl, rfl⟩⟩)

/-- An actual public add is silent in the existing configured UDP RFC history,
even when it physically clears one or more empty Leaving-row deferrals. -/
theorem UdpAddLayerFrame.configured_udp {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {events : List UdpConfiguredEvent} {history : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable (udpMemOf udp) c₀ facts₀ n before events history q tagged) :
    UdpConfiguredStable (udpMemOf udp) c₀ facts₀ n after events history q tagged := by
  refine ⟨st.run, st.kept, by rw [frame.fields]; exact st.notUnfit,
    ⟨frame.sim st.body.sim, st.body.agrees, st.body.queueMap, ?_, ?_,
      st.body.tailsReady, ?_, ?_⟩, st.slotSound⟩
  · intro i next inside read waiting
    obtain ⟨old, _, found, rfl⟩ := frame.prev_row read
    exact st.body.heads i old inside found waiting
  · intro i next inside read
    obtain ⟨old, bit, found, rfl⟩ := frame.prev_row read
    exact row_deferred_congr (st.body.fifo i old inside found) bit
  · intro entry member
    obtain ⟨inside, old, read⟩ := st.body.tagPresent entry member
    obtain ⟨bit, found⟩ := frame.next_row read
    exact ⟨inside, { old with deferred := bit }, found⟩
  · intro i next inside read empty
    obtain ⟨old, _, found, rfl⟩ := frame.prev_row read
    exact st.body.emptyReady i old inside found empty

theorem UdpAddLayerFrame.configured_udp_rel
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {events : List UdpConfiguredEvent} {history : List UdpPullHistoryItem}
    (st : UdpConfiguredStableRel (udpMemOf udp) c₀ facts₀ n before events history) :
    UdpConfiguredStableRel (udpMemOf udp) c₀ facts₀ n after events history := by
  obtain ⟨q, tagged, state⟩ := st
  exact ⟨q, tagged, frame.configured_udp state⟩

#print axioms UdpAddLayerFrame.sim
#print axioms UdpAddLayerFrame.configured_udp
#print axioms UdpAddLayerFrame.configured_udp_rel

end StackGlue.Poll
