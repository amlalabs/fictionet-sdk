import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.RowsRead
import NetProofs.Acceptance.Sample
import UdpLayer.Top.NewWas

/-! # Builders that use the heap for later wrongly do not meet the statement of a new network

`asksLater` is `native`, with a request to the heap that the tables grow from before it. It is refused with the
premise that `native` meets the statement: on the heap `counted` one network would be made on two states of that
heap, and the network holds the state.

`fitsAtStart` gives each connection its memory at the start, though the heap has memory to give when a socket opens. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

/-- An octet is asked of the heap for later, and forgotten. -/
def asksLater : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (_, spent) ← later.room (T := U8) g.2.2 1#usize
      native.build driver heap later b h (g.1, g.2.1, spent) device now }

/-- The state of the heap that the rows grow from is in the network. -/
private theorem heap_shown {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {state : (heapOf acquire driver grows).State} (start : PublicNetStart (heapOf acquire driver grows) state) :
    state.sockets.udp.udp.rows.heap = start.udpArenas.rows.heap := by
  rw [(host_shown start).2]
  exact UdpLayerTop.udp_new_keeps (·.heap) (NetCalls.owned_udp_lawful acquire later).rows
    (fun _ _ _ _ row' => NetCalls.on_heap_write_heap (some row')) start.udpNew

theorem asksLater_refuted (right : NewNetworkMeets native.{1}) : ¬ NewNetworkMeets asksLater := by
  intro meets
  obtain ⟨_, _, _, run, logged, told, starts⟩ := meets.build (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (plain false) nothing ((0, 0), (0, 0), (1, 0)) false _ rfl ⟨0#u64⟩
  obtain ⟨net, rfl⟩ := nothing_wrong told serves_bare few_good (none_refused logged)
  obtain ⟨_, _, _, -, -, one, -, a, asked⟩ := starts net rfl
  -- It is a run of `native` on a heap that has nothing left.
  obtain ⟨⟨_, _⟩, spent, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj spent
  obtain ⟨_, _, _, ran, -, -, starts'⟩ := right.build (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (plain false) nothing ((0, 0), (0, 0), (0, 0)) false _ rfl ⟨0#u64⟩
  obtain ⟨_, _, _, -, -, none_, -, b, asked'⟩ := starts' net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  have alike := (heap_shown a).symm.trans (heap_shown b)
  rw [asked.udpRows, asked'.udpRows] at alike
  exact absurd ((congrArg Prod.snd one.later).symm.trans (alike.trans (congrArg Prod.snd none_.later))) (by decide)

/-- `native`, which takes the heap for one that has nothing to give later. -/
def fitsAtStart : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => native.build driver heap (shut later) b h g device now }

theorem fitsAtStart_refuted (right : NewNetworkMeets native.{1}) : ¬ NewNetworkMeets fitsAtStart := by
  intro meets
  obtain ⟨_, _, _, run, logged, told, starts⟩ := meets.build (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (plain false) nothing ((0, 0), (0, 0), (0, 0)) false _ rfl ⟨0#u64⟩
  obtain ⟨net, rfl⟩ := nothing_wrong told serves_bare few_good (none_refused logged)
  obtain ⟨_, _, _, -, -, new, -, a, asked⟩ := starts net rfl
  obtain ⟨_, _, _, ran, -, -, starts'⟩ := right.build (quiet (bareCaps 1500#usize)) generous _
    generous_keeps (shut counted) (shut_grows counted_grows) (plain false) nothing ((0, 0), (0, 0), (0, 0)) false _ rfl ⟨0#u64⟩
  obtain ⟨_, _, _, -, -, new', -, b, asked'⟩ := starts' net (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  obtain ⟨count, rows⟩ := rows_shown a new (congrArg (·.rows) asked.tcpRows) (by rw [asked.cookieKey]; rfl)
  obtain ⟨-, rows'⟩ := rows_shown b new' (congrArg (·.rows) asked'.tcpRows) (by rw [asked'.cookieKey]; rfl)
  obtain ⟨row, present⟩ : ∃ row, net.sockets.tcp.host.rows.table.written.slice.val[0]? = some row :=
    ⟨_, List.getElem?_eq_getElem (count.symm ▸ (by decide : 0 < 1))⟩
  obtain ⟨_, _, places, sizes, long, -⟩ := rows 0#usize row present
  obtain ⟨_, is, places', sizes', long', -⟩ := rows' 0#usize row present
  have same : places.receive.val = places'.receive.val := long.symm.trans long'
  cases Option.some.inj (is : some defaultTcp = some _)
  rcases sizes with ⟨-, rfl⟩ | ⟨shut_, -⟩
  · rcases sizes' with ⟨open_, -⟩ | ⟨-, fits⟩
    · cases Library.ok_inj open_
    · rw [fits.receive] at same
      exact absurd same (by decide)
  · cases Library.ok_inj shut_

#print axioms asksLater_refuted

end NetAccept
