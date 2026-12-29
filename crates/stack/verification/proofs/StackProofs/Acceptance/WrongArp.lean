import StackProofs.Acceptance.WrongRuns
import StackProofs.Lemmas.SampleRoom

/-! # A stack that answers ARP for every address

`answersForAll` is the stack that runs, and it also answers each ARP request that a poll reads, for
whatever address is asked. On an Ethernet with the one address 192.0.2.1 somebody asks who has
192.0.2.9. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def stationOctets : List U8 := [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]
abbrev station : Std.Array U8 6#usize := Std.Array.make 6#usize stationOctets (by decide)

/-- The reply to an ARP request: the address asked for is said to be ours. -/
def arpReply (frame : List U8) : Option (List U8) :=
  if word frame 12 = 0x0806 ∧ word frame 20 = 1 then
    some ((frame.drop 6).take 6 ++ stationOctets ++ (frame.drop 12).take 8 ++ [0#u8, 2#u8] ++ stationOctets ++
      (frame.drop 38).take 4 ++ (frame.drop 22).take 10)
  else none

def answersForAll (step : Step) : Step :=
  { step with call := obliging step.call, wrote := step.wrote ++ step.read.filterMap arpReply }

/-- 192.0.2.7 asks who has 192.0.2.9. -/
def whoHas : List U8 :=
  [255#u8, 255#u8, 255#u8, 255#u8, 255#u8, 255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 8#u8, 6#u8,
    0#u8, 1#u8, 8#u8, 0#u8, 6#u8, 4#u8, 0#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 192#u8, 0#u8, 2#u8, 7#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 192#u8, 0#u8, 2#u8, 9#u8]

theorem whoHas_reply : ∃ reply, arpReply whoHas = some reply ∧ saysOurs reply = some 3221225993 := by
  refine ⟨_, ite_eq_left (by decide), ?_⟩
  decide

theorem answersForAll_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed answersForAll) := by
  intro meets
  obtain ⟨i, ss, old, _, _, _, _, _, began, _⟩ := tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32
    (Std.Array.repeat 32#usize 0#u8) 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello (by decide) (by decide)
  let dev : PeerState := ⟨[Slice.from whoHas (by simp [whoHas]; scalar_tac)], false, none⟩
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room (peer ethernet silent) dev false station old.linkSources
    old.ports old.ipv4Ids old.now rfl (by decide)
  let start := onNet old dev (some station) made
  obtain ⟨taken, set, told, ranSet⟩ := public_net_calls_return start (.nil _) (.setIpAddrs hereCidrs) (addressesSet_owned _ _ _)
  obtain ⟨said, next, ran⟩ := peer_poll_returns start (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.nil _)) ⟨0#i64⟩
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, asked, all, _, _, replay⟩ := meets _ start
    (.cons (.setIpAddrs hereCidrs taken set told ranSet) (.cons (.poll ⟨0#i64⟩ said next ran) (.nil _)))
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  have ethernet_ : s.medium = .Ethernet := by
    obtain ⟨caps, run, medium, _⟩ := asked.device
    obtain rfl := Result.ok_injective (show ok ethernet = ok caps from run)
    exact medium
  obtain ⟨called, read, _, _⟩ := peer_poll isB
  obtain ⟨_, _, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last (steps := [answersForAll a]) replay
  obtain ⟨g₀, r₀, _, _, _, _, _, rfl, _, shownA, _, _⟩ := Replay.last (steps := []) before
  have callA : (answersForAll a).call = .addresses hereCidrs.val true := by
    simp only [answersForAll]; rw [isA.said]; rfl
  have callB : (answersForAll b).call = .poll ⟨0#i64⟩ said := by simp only [answersForAll]; rw [called]; rfl
  have heldA := shownA.settings.addresses false
  rw [callA] at heldA
  have held := shown.settings.addresses false
  rw [callB] at held
  have held : heldBy (answersForAll b).addressing false = [(3221225985, 24)] := held.trans (heldA.trans asked_here)
  obtain ⟨reply, is, says_⟩ := whoHas_reply
  have mem : reply ∈ (answersForAll b).wrote := by
    show reply ∈ b.wrote ++ b.read.filterMap arpReply
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨whoHas, ?_, is⟩)
    rw [read]
    exact List.mem_singleton.mpr rfl
  have ours := shown.arp ethernet_ reply mem _ says_
  rw [held] at ours
  revert ours; decide

end

end StackAccept

#print axioms StackAccept.answersForAll_refuted
