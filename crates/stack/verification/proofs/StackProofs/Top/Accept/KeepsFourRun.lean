import StackProofs.Top.Accept.KeepsFourWrong
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollBareIpLoopbackDevice
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns

/-! # A network with the twenty places of `keepsFour_refuted`

Its program asked for sixteen ICMP messages, so IP has twenty places. Nothing happened yet, so IP owes none of them.
A record in which four messages are owed is not shown here: that is the case the theorem is about. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (placesOf)
open IpLayerTop StackGlue.Poll StackGlue.Poll.TcpLoopback

set_option autoImplicit false

namespace StackAccept

/-- The sample memory, with places for twenty messages. -/
private def twenty : IpMemory.owned.Arenas :=
  { StackEffect.sampleIp with
    messages := ⟨Slice.from (List.replicate 20 fictionet_layer_ip.icmp.NO_MESSAGE) (by rw [List.length_replicate]; scalar_tac)⟩
    message_bytes := ⟨Slice.from (List.replicate 30400 0#u8) (by rw [List.length_replicate]; scalar_tac)⟩ }

private theorem twenty_messages : (placesOf IpMemory.owned.messagesRef twenty.messages).length = 20 :=
  StackEffect.filled ..

private theorem twenty_room : StackDifftest.ArenasSuit twenty 1500 := by
  have messages : StackDifftest.arenaMessages twenty = 20 := twenty_messages
  have data : StackDifftest.arenaData twenty = 1480 := StackEffect.sampleIp_data
  have octets : (placesOf IpMemory.owned.messageBytesRef twenty.message_bytes).length = 30400 := StackEffect.filled ..
  refine ⟨StackEffect.sampleIp_room.room, ?_, ?_, ?_⟩ <;> rw [messages]
  · decide
  · scalar_tac
  · rw [data, octets]

/-- **The premises of `keepsFour_refuted` hold together**: the network is made, and its record is empty. -/
theorem keepsFour_met (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ∃ (state : Net.State) (start : PublicNetStart Net state) (s : Settings), MadeAsAsked codeOffsets start s ∧
      (placesOf Net.ip.messagesRef start.ipArenas.messages).length = 20 ∧
      ∀ st, ControlRun s.ip (ipStart s) [] st → st.q.messages ≤ 4 := by
  obtain ⟨_, ss, old, -⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32 (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16
    (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨fresh, made, -⟩ := bare_ip_loopback_interface StackEffect.sampleOwned_room twenty_room old.linkSources old.ports
    old.ipv4Ids old.now
  let start : PublicNetStart Net ⟨withReceiveLimit fresh 1514#usize, ⟨[], none⟩, ss⟩ :=
    { old with
      address := none, linkArenas := LinkLayerAcceptance.ownedArenas, ipArenas := twenty, packetBytes := 1500#usize
      device := ⟨[], none⟩, fresh, receiveLimit := 1514#usize, ifaceNew := made
      waiting := (show 8 ≤ 20 by decide).trans_eq twenty_messages.symm
      limited := interface_set_receive_limit _ _ }
  obtain ⟨s, asked⟩ := made_as_asked start
  refine ⟨_, start, s, asked, twenty_messages, fun st run => ?_⟩
  generalize is : [] = log at run
  cases run with
  | nil made =>
    obtain ⟨-, -, -, -, -, -, ⟨-, owed, -⟩, -⟩ := made
    simp [FictionetSpec.Ip.Host.Whole.State.messages, owed]
  | next => simp at is

end StackAccept
