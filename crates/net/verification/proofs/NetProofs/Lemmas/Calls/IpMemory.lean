import IpLayer.Top.Clone
import NetProofs.Lemmas.Calls.HeapCalls
import NetProofs.Lemmas.Calls.Layout
import StackProofs.Lemmas.ArenaData

/-! # `ip_memory`: the memory of a new network's IP on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept
open SameVec (same same_len same_val thenOk)
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event} {limits : NetLimits}

/-- The octets of IP's blocks. -/
noncomputable def ipCost (A : Type) (reassembly messages messageBytes : Usize) : ℕ∞ :=
  costOf U8 A reassembly + costOf fictionet_layer_ip.icmp.Message A messages + costOf U8 A messageBytes +
    costOf (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.routes.Route4 8#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.routes.Route6 8#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.PathMtu4 61#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_ip.Pmtu6 61#usize) A 1#usize

/-- `Arenas::on` puts the blocks in arenas, and changes none. -/
private theorem on_blocks (reassembly messages bytes slots routes4 routes6 path4 path6) : ∃ arenas : HeapIp,
    fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABlockU8ABoxedArrayPathMtu461ABoxedArrayPmtu661A.on
      (A := A) reassembly messages bytes slots routes4 routes6 path4 path6 = ok arenas ∧
      arenas.reassembly = reassembly ∧ arenas.messages = messages ∧ arenas.message_bytes = bytes ∧ arenas.slots = slots ∧
      arenas.routes4 = routes4 ∧ arenas.routes6 = routes6 ∧ arenas.path_mtu4 = path4 ∧ arenas.path_mtu6 = path6 := by
  unfold fictionet_layer_ip.memory.ArenasOwnedIpArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABlockU8ABoxedArrayPathMtu461ABoxedArrayPmtu661A.on
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- So many octets hold the datagrams `NewIpMemory` says. -/
private theorem holds_data {octets : Usize} (long : octets.val = reassemblyFor limits) :
    ∃ data, fictionet_layer_ip.memory.data_in octets fictionet_layer_ip.reasm.SLOTS = ok data ∧
      data.val = min (dataFor limits) 65536 := by
  obtain ⟨data, run, value⟩ := IpEffect.data_in_val octets
  rw [long, reassembly_for_eq, IpLayerTop.dataIn_slotsBytes (data := dataFor limits) (Nat.mul_mod_left _ _)] at value
  exact ⟨data, run, value⟩

/-- **`ip_memory`**: new arenas for IP, which own every block granted; or none, when one was refused and the others went
back. -/
theorem ip_memory_gives (keeps : Keeps heap log) {need : fictionet_net.net.limits.Layout}
    (reassembly : need.reassembly.val = reassemblyFor limits) (messages : need.messages.val = messagesFor limits)
    (messageBytes : need.message_bytes.val = messageBytesFor limits) (start : H) :
    Gives heap log start (ipCost A need.reassembly need.messages need.message_bytes)
      (fictionet_net.iface.owned.ip_memory heap start need) (NewIpMemory limits) := by
  unfold fictionet_net.iface.owned.ip_memory
  refine (places_gives keeps .octet (fun _ => rfl) start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .message (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .octet (fun _ => rfl) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .boxed .slots keeps held three_blocks (fun _ => rfl) fun held three => ?_
  refine .boxed .routes4 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .routes6 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .pathMtu4 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .pathMtu6 keeps held three (fun _ => rfl) fun held _ => ?_
  obtain ⟨arenas, on, datagrams, owed, octets, slots, routes4, routes6, path4, path6⟩ := on_blocks (A := A)
    (same 0#u8 need.reassembly) (same fictionet_layer_ip.icmp.NO_MESSAGE need.messages) (same 0#u8 need.message_bytes)
    _ _ _ _ _
  refine .done (thenOk on rfl) ⟨?_, holds_data (datagrams ▸ (congrArg UScalar.val (same_len 0#u8 _)).trans reassembly),
    ?_, ?_, slots, routes4, routes6, path4, path6, ?_⟩ (held.as ?_)
  · rw [datagrams, same_val, reassembly]
  · rw [owed, same_val, messages]
  · rw [octets, same_val, messageBytes]
  · rwa [datagrams, owed, octets, slots, routes4, routes6, path4, path6]
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, ⟨_, _, a, b, rfl⟩, c, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact .ip (datagrams ▸ a) (owed ▸ b) (octets ▸ c)

/-- Such memory has the places for messages asked for, and those for Time Exceeded. -/
theorem _root_.NetAccept.NewIpMemory.waiting {arenas : HeapIp} (new : NewIpMemory limits arenas) :
    (placesOf IpMemory.owned.messagesRef arenas.messages).length = messagesFor limits :=
  (congrArg List.length new.messages).trans List.length_replicate

/-- It is enough for IP on a link of packets no longer than those asked for, when a place for a message is asked for. -/
theorem _root_.NetAccept.NewIpMemory.suits {arenas : HeapIp} (new : NewIpMemory limits arenas) (some_ : 1 ≤ limits.icmp_messages.val)
    (fits : messageBytesFor limits ≤ Usize.max) {mtu : Nat} (short : mtu ≤ limits.packet_bytes.val) (longest : mtu ≤ 65535) :
    StackDifftest.ArenasSuit arenas mtu := by
  have octets : (placesOf IpMemory.owned.reassemblyRef arenas.reassembly).length = reassemblyFor limits :=
    (congrArg List.length new.reassembly).trans List.length_replicate
  have places : (placesOf IpMemory.owned.messageBytesRef arenas.message_bytes).length = messageBytesFor limits :=
    (congrArg List.length new.messageBytes).trans List.length_replicate
  have data : StackDifftest.arenaData arenas = min (dataFor limits) 65536 := by
    rw [StackDifftest.arenaData, octets, reassembly_for_eq, IpLayerTop.dataIn_slotsBytes (data := dataFor limits) (Nat.mul_mod_left _ _)]
  have least : 556 ≤ dataFor limits := by unfold dataFor; omega
  have count : StackDifftest.arenaMessages arenas = messagesFor limits := new.waiting
  refine ⟨⟨longest, ?_, fun six => ?_⟩, count ▸ (show 4 < limits.icmp_messages.val + 4 by omega), ?_, ?_⟩
  · rw [data]; unfold dataFor; omega
  · rw [data]; unfold dataFor; split <;> omega
  · have : messagesFor limits * 2 ≤ messageBytesFor limits := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [data, count, places]
    exact Nat.mul_le_mul_left _ (by omega)

end NetCalls
