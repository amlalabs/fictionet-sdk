import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.Sample
import UdpLayer.Top.NewWas

/-! # A builder that spends of the heap for later does not meet the statement of a new network

`asksLater` is `native`, with a request to the heap that the tables grow from before it. It is refused with the
premise that `native` meets the statement: on the heap `counted` one network would be made on two states of that
heap, and the network holds the state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-- An octet is asked of the heap for later, and forgotten. -/
def asksLater : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, g) ← later.room (T := U8) g 1#usize
      native.build driver heap later b h g device now }

/-- The state of the heap that the rows grow from is in the network. -/
private theorem heap_shown {A G D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {state : (heapOf acquire R MB driver grows).State} (start : PublicNetStart (heapOf acquire R MB driver grows) state) :
    state.sockets.udp.udp.rows.heap = start.udpArenas.rows.heap := by
  rw [(host_shown start).2]
  exact UdpLayerTop.udp_new_keeps (·.heap) (NetCalls.owned_udp_lawful acquire later).rows
    (fun _ _ _ _ row' => NetCalls.on_heap_write_heap row') start.udpNew

theorem asksLater_refuted (right : NewNetworkMeets native.{1}) : ¬ NewNetworkMeets asksLater := by
  intro meets
  obtain ⟨_, _, _, run, logged, told, starts⟩ := meets.build R0 M0 (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (plain false) nothing (1, 0) false _ rfl ⟨0#i64⟩
  obtain ⟨net, rfl⟩ := nothing_wrong told serves_bare few_good (none_refused logged)
  obtain ⟨_, _, -, one, -, a, asked⟩ := starts net rfl
  -- It is a run of `native` on a heap that has nothing left.
  obtain ⟨⟨_, _⟩, spent, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj spent
  obtain ⟨_, _, _, ran, -, -, starts'⟩ := right.build R0 M0 (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (plain false) nothing (0, 0) false _ rfl ⟨0#i64⟩
  obtain ⟨_, _, -, none_, -, b, asked'⟩ := starts' net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  have alike := (heap_shown a).symm.trans (heap_shown b)
  rw [asked.udpRows, asked'.udpRows] at alike
  exact absurd (one.later.symm.trans (alike.trans none_.later)) (by decide)

#print axioms asksLater_refuted

end NetAccept
