import IpLayer.Top.Clone
import NetProofs.Lemmas.Calls.GrowMessages
import NetProofs.Lemmas.Calls.HeapCalls
import NetProofs.Lemmas.Calls.Layout
import StackProofs.Lemmas.ArenaData

/-! # `ip_memory`: the memory of a new network's IP on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept
open SameVec (same same_len same_val thenOk)
open _root_.Link.Calls (placesOf)
open fictionet_net.iface.heap (Heap)
open fictionet_net.iface.heap.OnHeapU8AH.Insts (Fictionet_layer_ipMemoryMessageOctets)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : Heap H A} {log : H → List Event} {limits : NetLimits}

/-- The octets of IP's blocks. -/
noncomputable def ipCost (A : Type) (reassembly messages messageBytes : Usize) : ℕ∞ :=
  costOf U8 A reassembly + costOf fictionet_layer_ip.icmp.Message A messages + costOf U8 A messageBytes +
    costOf (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.routes.Route4 8#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.routes.Route6 8#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.PathMtu4 61#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.Pmtu6 61#usize) A 1#usize

/-- `Arenas::on` puts the blocks in arenas, and changes none. -/
private theorem on_blocks (later : Heap G A) (reassembly messages bytes slots routes4 routes6 path4 path6) : ∃ arenas : HeapIp A G,
    fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A.on
      (A := A) (Fictionet_layer_ipMemoryMessageOctets later) reassembly messages bytes slots routes4 routes6 path4 path6 =
        ok arenas ∧
      arenas.reassembly = reassembly ∧ arenas.messages = messages ∧ arenas.message_bytes = bytes ∧ arenas.slots = slots ∧
      arenas.routes4 = routes4 ∧ arenas.routes6 = routes6 ∧ arenas.path_mtu4 = path4 ∧ arenas.path_mtu6 = path6 := by
  unfold fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A.on
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- So many octets hold the datagrams `NewIpMemory` says. -/
private theorem holds_data {octets : Usize} (long : octets.val = reassemblyFor limits) :
    ∃ data, fictionet_layer_ip.memory.data_in octets fictionet_layer_ip.reasm.SLOTS = ok data ∧
      data.val = min (dataFor limits) 65536 := by
  obtain ⟨data, run, value⟩ := IpEffect.data_in_val octets
  rw [long, reassembly_for_eq, IpLayerTop.dataIn_slotsBytes (data := dataFor limits) (Nat.mul_mod_left _ _)] at value
  exact ⟨data, run, value⟩

/-- **`ip_memory`**: new arenas for IP, which own every block granted; or none, when one was refused and the others went
back. The heap `later`, from which the octets of the messages grow, is asked nothing. -/
theorem ip_memory_gives (keeps : Keeps heap log) {later : Heap G A} (grows : Grows later) (g : G)
    {need : fictionet_net.net.limits.Layout} (reassembly : need.reassembly.val = reassemblyFor limits)
    (messages : need.messages.val = messagesFor limits) (all : need.message_bytes.val = messageBytesFor limits)
    (first : need.first_message_bytes.val = endBytesFor limits + 4 * 576) :
    ∃ octets : Usize, startBytesFor later limits octets.val ∧ ∀ start : H,
      Gives heap log start (ipCost A need.reassembly need.messages octets)
        (fictionet_net.iface.owned.ip_memory heap later start g need) (NewIpMemory later limits g) := by
  obtain ⟨whether, is⟩ := grows.later
  let octets := if whether then need.first_message_bytes else need.message_bytes
  have starts : startBytesFor later limits octets.val := by
    cases whether
    exacts [.inr ⟨is, all⟩, .inl ⟨is, first⟩]
  refine ⟨octets, starts, fun start => ?_⟩
  unfold fictionet_net.iface.owned.ip_memory
  refine (places_gives keeps .octet (fun _ => rfl) start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .message (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .after is (.after (y := octets) (by cases whether <;> rfl)
    (.join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_))
  rintro _ h rfl held
  refine .boxed .slots keeps held three_blocks (fun _ => rfl) fun held three => ?_
  refine .boxed .routes4 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .routes6 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .pathMtu4 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .pathMtu6 keeps held three (fun _ => rfl) fun held _ => ?_
  obtain ⟨arenas, on, datagrams, owed, bytes, slots, routes4, routes6, path4, path6⟩ := on_blocks later
    (same 0#u8 need.reassembly) (same fictionet_layer_ip.icmp.NO_MESSAGE need.messages)
    ⟨⟨same 0#u8 octets, (same 0#u8 octets).len⟩, g⟩ _ _ _ _ _
  refine .done (thenOk (table_of_block _) (thenOk on rfl))
    ⟨?_, holds_data (datagrams ▸ (congrArg UScalar.val (same_len 0#u8 _)).trans reassembly), ?_, ⟨octets, starts, ?_⟩,
      by rw [bytes], slots, routes4, routes6, path4, path6, ?_⟩ (held.as ?_)
  · rw [datagrams, same_val, reassembly]
  · rw [owed, same_val, messages]
  · rw [bytes]; exact ⟨same_val _ _, same_len _ _⟩
  · rwa [datagrams, owed, bytes, slots, routes4, routes6, path4, path6]
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, ⟨_, _, a, b, rfl⟩, c, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact .ip (datagrams ▸ a) (owed ▸ b) (bytes ▸ c) (bytes ▸ rfl)

variable {later : Heap G A} {g : G} {arenas : HeapIp A G}

/-- Such memory has the places for messages asked for, and those for Time Exceeded. -/
theorem _root_.NetAccept.NewIpMemory.waiting (new : NewIpMemory later limits g arenas) (grows : Grows later) :
    (placesOf (messagesOn grows).owned.messagesRef arenas.messages).length = messagesFor limits :=
  (congrArg List.length new.messages).trans List.length_replicate

/-- It is enough for IP on a link of packets no longer than those asked for, when a place for a message is asked for. -/
theorem _root_.NetAccept.NewIpMemory.suits (new : NewIpMemory later limits g arenas) (grows : Grows later)
    (some_ : 1 ≤ limits.icmp_messages.val) (fits : messageBytesFor limits < Usize.max) {mtu : Nat}
    (short : mtu ≤ limits.packet_bytes.val) (longest : mtu ≤ 65535) :
    StackDifftest.ArenasSuit (im := (messagesOn grows).owned) arenas mtu := by
  have octets : (placesOf (messagesOn grows).owned.reassemblyRef arenas.reassembly).length = reassemblyFor limits :=
    (congrArg List.length new.reassembly).trans List.length_replicate
  have data : StackDifftest.arenaData (im := (messagesOn grows).owned) arenas = min (dataFor limits) 65536 := by
    rw [StackDifftest.arenaData, octets, reassembly_for_eq, IpLayerTop.dataIn_slotsBytes (data := dataFor limits) (Nat.mul_mod_left _ _)]
  have count : StackDifftest.arenaMessages (im := (messagesOn grows).owned) arenas = messagesFor limits := new.waiting grows
  obtain ⟨start, starts, full, -⟩ := new.messageBytes
  have places : (placesOf (messagesOn grows).owned.messageBytesRef arenas.message_bytes).length = start.val := by
    have read : (messagesOn grows).owned.messageBytesRef.as_ref arenas.message_bytes = ok _ := on_heap_as_ref _
    rw [placesOf, read]
    exact (congrArg List.length full).trans List.length_replicate
  have most : min (min (dataFor limits) 65536 + 40) 1280 = min (dataFor limits + 40) 1280 := by omega
  have ring : StackDifftest.ringOctets (im := (messagesOn grows).owned) arenas ≤ messageBytesFor limits := by
    rw [StackDifftest.ringOctets, data, count]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ most.le)
  refine ⟨⟨longest, ?_, fun six => ?_⟩, count ▸ (show 4 < limits.icmp_messages.val + 4 by omega), ?_, ?_, ring.trans_lt fits⟩
  · rw [data]; unfold dataFor; omega
  · rw [data]; unfold dataFor; split <;> omega
  · have : messagesFor limits * 2 ≤ messageBytesFor limits := by
      have := Nat.mul_le_mul_left limits.icmp_messages.val (show 2 ≤ dataFor limits + 40 by omega)
      unfold messagesFor messageBytesFor endBytesFor; omega
    omega
  · rw [places]
    rcases starts with ⟨more, is⟩ | ⟨never, is⟩
    · rw [ite_eq_left (Library.ok_inj (grows.later.choose_spec.symm.trans more)), is, StackDifftest.firstOctets, data]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ most.le) _
    · have shut : (messagesOn grows).owned.grows = false := Library.ok_inj (grows.later.choose_spec.symm.trans never)
      rw [ite_eq_right (shut ▸ Bool.false_ne_true), is]
      exact ring

end NetCalls
