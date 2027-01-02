import LayerLinkAcceptance.Sample
import StackProofs.Effect.Stack.LinkLayer
import StackProofs.Lemmas.ArenaData

/-! # Sample memory for a stack: enough for its link, and for its IP at an MTU of 1500 -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)

set_option autoImplicit false

namespace StackEffect

theorem sampleOwned_room : LinkRoom LinkLayerAcceptance.ownedArenas :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Memory filled with `n` of a thing has `n` places. -/
theorem filled {T : Type} (n : Nat) (x : T) (fits : (List.replicate n x).length ≤ Usize.max) :
    (placesOf (alloc.vec.Vec.Insts.CoreConvertAsRefSlice T) ⟨Slice.from (List.replicate n x) fits⟩).length = n := by
  change (Slice.from (List.replicate n x) fits).val.length = n
  rw [Slice.from_val, List.length_replicate]

/-- Memory of `memory::OwnedIp` for packets of 1500 octets, with places for 16 ICMP messages, four of them for Time Exceeded messages. -/
def sampleIp : IpMemory.owned.Arenas where
  addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
  addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
  routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
  routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
  slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
  reassembly := ⟨Slice.from (List.replicate 8965 0#u8) (by rw [List.length_replicate]; scalar_tac)⟩
  messages := ⟨Slice.from (List.replicate 16 fictionet_layer_ip.icmp.NO_MESSAGE) (by rw [List.length_replicate]; scalar_tac)⟩
  message_bytes := ⟨Slice.from (List.replicate 24320 0#u8) (by rw [List.length_replicate]; scalar_tac)⟩
  path_mtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
  path_mtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6

private theorem sampleIp_messages : (placesOf IpMemory.owned.messagesRef sampleIp.messages).length = 16 :=
  filled ..

theorem sampleIp_waiting : 8 ≤ (placesOf IpMemory.owned.messagesRef sampleIp.messages).length := by
  rw [sampleIp_messages]; decide

/-- It puts datagrams of 1,480 octets of data back together. -/
theorem sampleIp_data : StackDifftest.arenaData sampleIp = 1480 := by
  rw [StackDifftest.arenaData, show (placesOf IpMemory.owned.reassemblyRef sampleIp.reassembly).length = 8965 from filled ..]
  decide

theorem sampleIp_room : StackDifftest.ArenasSuit sampleIp 1500 := by
  have replies : (placesOf IpMemory.owned.messageBytesRef sampleIp.message_bytes).length = 24320 := filled ..
  have messages : StackDifftest.arenaMessages sampleIp = 16 := sampleIp_messages
  have ring : StackDifftest.ringOctets sampleIp = 23360 := by rw [StackDifftest.ringOctets, sampleIp_data, messages]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sampleIp_data]; constructor <;> decide
  · rw [messages]; decide
  · rw [messages]; scalar_tac
  · rw [ite_eq_right Bool.false_ne_true, ring, replies]; decide
  · rw [ring]; scalar_tac

end StackEffect
