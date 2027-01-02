import StackProofs.Acceptance.WrongPeer
import StackProofs.Top.Accept.FourOwed
import StackProofs.Top.Accept.KeepsFourWrong
import StackProofs.Top.Accept.MadeAsAsked

/-! # A network with the twenty places of `keepsFour_refuted`

It is on a bare IP link, not a loopback. Its program asked for sixteen ICMP messages, so IP has twenty places. The program gives
it an address, and a neighbour sends four Echo Requests before anything leaves. Then IP owes four messages, and never more: the
case the theorem is about. The record is written by hand from the rules. It is no run of the code. -/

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
  have ring : StackDifftest.ringOctets twenty = 29440 := by rw [StackDifftest.ringOctets, data, messages]; decide
  refine ⟨StackEffect.sampleIp_room.room, ?_, ?_, ?_, ?_⟩
  · rw [messages]; decide
  · rw [messages]; scalar_tac
  · rw [ite_eq_right Bool.false_ne_true, ring, octets]; decide
  · rw [ring]; scalar_tac

/-- **The premises of `keepsFour_refuted` hold together**: the network is made, and its record can be one in which four messages
are owed. -/
theorem keepsFour_met (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) :
    ∃ (state : (PeerNet bareIp fun _ => []).State) (start : PublicNetStart _ state) (s : Settings) (log : List IpNativeRoutedEv),
      MadeAsAsked codeOffsets start s ∧ (placesOf IpMemory.owned.messagesRef start.ipArenas.messages).length = 20 ∧
      (∃ st, ControlRun s.ip (ipStart s) log st ∧ st.q.messages = 4) ∧
      ∀ st, ControlRun s.ip (ipStart s) log st → st.q.messages ≤ 4 := by
  let key : entropy.Ipv4IdKey := ⟨Std.Array.repeat 32#usize 0#u8⟩
  obtain ⟨_, ss, old, -⟩ := tcp_loopback_rearmed_runs sources ports key 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  obtain ⟨fresh, made, -⟩ := standard_bare_ip_interface_constructor StackEffect.sampleOwned_room twenty_room
    (peer bareIp fun _ => []) ⟨[], false, none⟩ false old.linkSources old.ports key old.now rfl
  let start : PublicNetStart (PeerNet bareIp fun _ => []) (atNet (withReceiveLimit fresh 1514#usize) ⟨[], false, none⟩ ss) :=
    { old with
      address := none, linkArenas := LinkLayerAcceptance.ownedArenas, ipArenas := twenty, packetBytes := 1500#usize
      ipv4Ids := key
      device := ⟨[], false, none⟩, fresh, receiveLimit := 1514#usize, ifaceNew := made
      waiting := (show 8 ≤ 20 by decide).trans_eq twenty_messages.symm
      limited := interface_set_receive_limit _ _ }
  obtain ⟨s, asked⟩ := made_as_asked start
  have messages : s.messages = 16 := by have := twenty_messages.symm.trans asked.messages; omega
  have ip : s.ip = Echo4.built := by
    obtain ⟨_, caps, medium, mtu, is⟩ := asked.device
    cases Library.ok_inj caps
    have mtu : s.ip.mtu = 1500#usize := UScalar.eq_of_val_eq (by rw [asked.ipMtu, mtu, medium]; rfl)
    rw [is, asked.expiry, mtu, Echo4.built, initStackIpConfig, IpEffect.PATH_MTU_EXPIRY_MS_eq]
  obtain ⟨out, run⟩ := FourOwed.asked_run ip messages
  exact ⟨_, start, s, _, asked, twenty_messages, ⟨_, run 4, by decide +kernel⟩, fun _ => FourOwed.asked_owes⟩

/-- So the theorem refuses something: this network owes four messages, and may leave no packet alone. -/
theorem keepsFour_refuses (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) :
    ∃ (state : (PeerNet bareIp fun _ => []).State) (_ : PublicNetStart _ state) (s : Settings) (log : List IpNativeRoutedEv),
      (∃ st, ControlRun s.ip (ipStart s) log st ∧ st.q.messages = 4) ∧ ∀ packet, ¬ IpBusy s.ip (ipStart s) log packet :=
  let ⟨_, start, s, log, made, given, owed, most⟩ := keepsFour_met sources ports
  ⟨_, start, s, log, owed, keepsFour_refuted made given most⟩

end StackAccept
