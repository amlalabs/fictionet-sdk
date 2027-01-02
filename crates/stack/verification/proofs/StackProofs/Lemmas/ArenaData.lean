import FictionetStack.Groups.ip_limits
import IpLayer.Inv.Packed
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.ArenaParts
import IpLayer.Top.DataIn
import IpLayer.Top.LimitsSuit
import RfcFormIpCalls.Memory
import RfcFormLinkReading

/-! # What the memory a program gives to IP takes

`arenaData arenas`: the data octets of a datagram that one of four slots of the reassembly octets holds.
`arenaMessages arenas`: the places for ICMP messages. `ip_limits` asks IP for both. `ArenasSuit`: the memory is enough
on a link of an MTU. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

/-- The data octets of a datagram that a reassembly slot of this memory holds. -/
def arenaData (arenas : im.Arenas) : Nat := IpEffect.dataIn (placesOf im.reassemblyRef arenas.reassembly).length

/-- How many ICMP messages this memory has places for. -/
def arenaMessages (arenas : im.Arenas) : Nat := (placesOf im.messagesRef arenas.messages).length

/-- The octets of a full ring: the longest reply in every place but four, and there a Time Exceeded of each slot. -/
def ringOctets (arenas : im.Arenas) : Nat :=
  (arenaMessages arenas - 4) * (arenaData arenas + 40) + 4 * IpLayerQueue.errorLong (arenaData arenas + 40)

/-- The octets that a ring which grows starts with: a Time Exceeded of each slot, and four IPv4 errors. -/
def firstOctets (arenas : im.Arenas) : Nat := 4 * IpLayerQueue.errorLong (arenaData arenas + 40) + 4 * 576

/-- The memory puts back together the datagrams of a link of `mtu`, and has places for more messages than the four that wait
for room (a Time Exceeded of each slot), with the octets that they need from the start. A `usize` counts the octets of all. -/
structure ArenasSuit (arenas : im.Arenas) (mtu : Nat) : Prop where
  room : IpLayerLimitsValid.RoomSuits (arenaData arenas) mtu
  more : 4 < arenaMessages arenas
  few : arenaMessages arenas ≤ Usize.max / 2
  octets : (if im.grows then firstOctets arenas else ringOctets arenas) ≤ (placesOf im.messageBytesRef arenas.message_bytes).length
  counted : ringOctets arenas < Usize.max

/-- It suits a link of shorter packets too. -/
theorem ArenasSuit.shorter {arenas : im.Arenas} {longer mtu : Nat} (suits : ArenasSuit arenas longer) (less : mtu ≤ longer) :
    ArenasSuit arenas mtu :=
  { suits with
    room := ⟨less.trans suits.room.longest, by have := suits.room.reassembled; omega,
      fun six => suits.room.reassembled6 (six.trans less)⟩ }

/-- What the stack asks IP for on `arenas`. -/
structure ArenaLimits (arenas : im.Arenas) (limits : fictionet_layer_ip.memory.Limits) : Prop where
  data : limits.data_max.val = arenaData arenas
  messages : limits.messages.val = arenaMessages arenas
  slots : limits.slots = 4#usize
  addresses4 : limits.addresses4 = 4#usize
  addresses6 : limits.addresses6 = 4#usize
  routes4 : limits.routes4 = 8#usize
  routes6 : limits.routes6 = 8#usize
  paths : limits.path_mtu_entries = (61#usize, 61#usize)

/-- `ip_limits` always answers, and asks for `ArenaLimits`. -/
theorem ip_limits_val (arenas : im.Arenas) {octets : Slice U8} {places : Slice fictionet_layer_ip.icmp.Message}
    (reassembly : im.reassemblyRef.as_ref arenas.reassembly = ok octets)
    (messages : im.messagesRef.as_ref arenas.messages = ok places) :
    ∃ limits, ip_limits (Slice.len octets) (Slice.len places) = ok limits ∧ ArenaLimits arenas limits := by
  obtain ⟨data, dataRun, dataVal⟩ := IpEffect.data_in_val (Slice.len octets)
  unfold ip_limits
  rw [dataRun, Std.bind_ok, IpLayerTop.limits_new, Std.bind_ok]
  exact ⟨_, rfl, ⟨by simpa [arenaData, placesOf, reassembly] using dataVal, by simp [arenaMessages, placesOf, messages],
    rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end StackDifftest
