import NetProofs.Lemmas.Calls.Live
import StackProofs.Top.Accept.TcpFreeBare
import StackProofs.Top.Accept.TcpRowsFilled

/-! # What stands between the calls on the sockets of a listener

`listen` is a run of calls on one socket and of writes of which socket comes next. What the stack proves of a state between
two calls of a program stands after each of these steps too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls
open TcpLayerTopInv (SlotSome)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {before : p.State} {m : PublicModel p} {ss : p.Sockets}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

structure Between (state : p.State) (m : PublicModel p) : Prop where
  reached : PublicReached p state m
  table : PublicTcpTableKept p state.sockets.tcp
  filled : TcpRowsFilled p state.sockets.tcp
  bare : TcpFreeBare state m

theorem Reached.between (reached : Reached n) : ∃ dev m, Between (stateOf n dev) m := by
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨_, initial, first⟩ := public_net_constructed_reached start
  have kept := start.tcpTableKept first
  obtain ⟨m, there, bare⟩ := calls.tcpFreeBare first kept (start.tcpFreeBare initial)
  exact ⟨dev, m, there, calls.tcpTableKept first kept, public_net_tcp_rows_filled start calls, bare⟩

/-- Where the memory is there from the start, each row of `one` is one of `two`, with the memory it had. -/
def MemoryStays (one two : p.TcpTable) : Prop :=
  p.tcp.AT_OPEN = ok false → ∀ (i : Usize) row, SlotSome Mem one.host i row →
    (∃ row, SlotSome Mem two.host i row) ∧ rowPlaces Mem two.host.rows i.val = rowPlaces Mem one.host.rows i.val

theorem Between.step (stands : Between before m) (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) before.sockets ss) :
    (∃ next, Between (before.withSockets ss) next) ∧ MemoryStays before.sockets.tcp ss.tcp := by
  have table := stands.reached.tcpTableKept_listener stands.table (.single step)
  obtain ⟨call, one⟩ | ⟨_, _, _, ran, rfl⟩ := step.call
  · obtain ⟨_, _, _, _, saw, ordered, there⟩ := public_call_saw stands.reached call one
    have follows := ordered.valid.follows
    refine ⟨⟨_, there, table, stands.filled.step saw stands.reached follows there stands.table table.seated,
      stands.bare.step saw stands.reached follows there stands.table⟩, fun keeps i row slot => ⟨?_, ?_⟩⟩
    · obtain ⟨_, was, counted, read, length, -⟩ := stands.table.seated.sized
      obtain ⟨_, now, _, readNow, -⟩ := table.seated.sized
      obtain ⟨_, again, inside, -⟩ := slot
      cases Library.ok_inj (counted.symm.trans again)
      exact table.seated.row now readNow i _ ((slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem
        ((inside.trans_eq length.symm).trans_le (call.tcp_entries_from stands.table read readNow).1)))
    · exact saw.tcp_memory_kept stands.reached follows there stands.table slot fun gives =>
        nomatch Library.ok_inj (keeps.symm.trans gives)
  · have host := congrArg (·.host) (set_next_only ran)
    refine ⟨⟨m, stands.reached.tcpFacade host, table, ?_, stands.bare.set_next ran⟩, ?_⟩
    · unfold TcpRowsFilled
      rw [show ({ before.sockets with tcp := _ } : p.Sockets).tcp.host = _ from host]
      exact stands.filled
    · unfold MemoryStays
      rw [show ({ before.sockets with tcp := _ } : p.Sockets).tcp.host = _ from host]
      exact fun _ _ row slot => ⟨⟨row, slot⟩, rfl⟩

theorem MemoryStays.trans {one two three : p.TcpTable} (first : MemoryStays one two) (second : MemoryStays two three) :
    MemoryStays one three := fun keeps i row slot =>
  have ⟨⟨_, there⟩, same⟩ := first keeps i row slot
  have ⟨last, again⟩ := second keeps i _ there
  ⟨last, again.trans same⟩

end NetAccept
