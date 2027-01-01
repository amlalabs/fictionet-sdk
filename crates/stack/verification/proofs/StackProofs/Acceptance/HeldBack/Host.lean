import IpLayer.Top.Runs.FinishWitness
import StackProofs.Acceptance.HeldBack.Chosen
import StackProofs.Acceptance.WrongKept

/-! # A host on bare IP, from which another host can be reached

The host has the address 10.0.0.1/24, and its link has no addresses of its own. So a packet for another host on that network has a
way at any time, and waits for nothing below the transports (`free`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop UdpLayerSim FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept.HeldBack

/-- UDP starts with no address, and with the key of the host. -/
def udpStart : UdpLayerSim.Cfg := ⟨0#u32, 0#u128, key, ⟨Slice.new _, Slice.new _, false⟩, .Off⟩

/-- What the network was made with: a device for packets of 1500 octets, and for each TCP connection a receive buffer of
65,535 octets. -/
noncomputable def settings : Settings where
  mtu := 1500#u32
  medium := .Ip
  link := linkSettings .Ip (Std.Array.repeat 6#usize 0#u8) 1500 30000 4
  neighbours := 8
  neighbours6 := 8
  linkAnswers := 8
  ip := FinishWitness.settings
  messages := 4
  tcp := { connections := 4#usize, resets := 4#usize, places := fun _ => ⟨65535#usize, 65535#usize, 4#usize, 4#usize⟩ }
  tcpAtOpen := false
  tcpPlaces := 4
  tcpKey := key
  cookieKey := none
  udp := ⟨4#usize⟩
  udpPlaces := 4
  udpAtOpen := false
  udpQueues _ := ⟨8#usize, 2048#usize⟩
  udpStart := udpStart
  udpFacts := {
    sockets := [], settings := {}, maxSendOptions := Udp.Host.udpMaxOptions
    hostAddresses := hostAddressesOf udpStart, sendFacts := sendFactsOf udpStart, host := hostViewOf udpStart
    ephemeral := { range := Udp.Ephemeral.Range.whole, algorithm := .simple }, ephemeralDraw := fun _ _ _ => {} }
  receiveLimit := 1500#usize
  started := 0

/-- The host is given its address. -/
def address : IpCommit where
  gateway4 := 0#u32
  gateway6 := 0#u128
  addrs4 := [⟨0x0A000001#u32, 24#u8⟩]
  addrs6 := { held := [], configured := [] }
  routes4 := []
  routes6 := []
  six := ⟨[], [], none, none⟩
  room := 4
  learned := none
  router4 := 0#u32
  now := 0#u64
  stored := 0#u64

def ipLog : List IpNativeRoutedEv := [.evolved (.commit address)]

variable {r : Records} {now : Nat}

/-- Before it has the address. -/
def bare : IpEvolvedState := { FinishWitness.start with addrs4 := [], q := { FinishWitness.start.q with ring := 4 } }

theorem bare_starts : ipStart settings bare := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩

theorem host_runs (is : r.ipLog = ipLog) : ∃ st, ControlRun settings.ip (ipStart settings) r.ipLog st := by
  rw [is]
  refine ⟨_, .next (log := []) (.nil bare_starts) ⟨⟨?_, rfl⟩, rfl, trivial⟩ trivial (fun no => absurd rfl no) trivial⟩
  exact ⟨rfl, rfl, fun _ => rfl, rfl, nofun, rfl, rfl, rfl, nofun, nofun⟩

theorem one_address (is : r.ipLog = ipLog) {st : IpEvolvedState} (run : ControlRun settings.ip (ipStart settings) r.ipLog st) :
    OneAddress st := by
  rw [is] at run
  generalize whole : ipLog = l at run
  cases run with
  | nil => cases whole
  | next _ step =>
    obtain ⟨-, same⟩ := List.append_inj' (s₁ := []) whole rfl
    cases same
    obtain ⟨⟨-, rfl⟩, -⟩ := step
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The way from this host, 10.0.0.1, to another, 10.0.0.2. -/
theorem near {c : fictionet_layer_ip.Config} {st : IpEvolvedState} (one : OneAddress st) :
    direct (st.hostConfig c) false [10, 0, 0, 1] [10, 0, 0, 2] = true := by
  simp only [direct, direct4, connected4, sameNet4, broadcastTo4, IpEvolvedState.hostConfig, IpEvolvedState.hosts,
    hostsOfConfig, Whole.Hosts.now, RfcFormIpReading.ipHostAt, one.addrs, List.map, List.any]
  rfl

/-- A packet to 10.0.0.2 leaves the host. -/
theorem leaves (is : r.ipLog = ipLog) : ¬ StaysHere settings r now [10, 0, 0, 2] := by
  rintro ⟨st, run, keeps⟩
  exact (one_address is run).away run rfl (by decide) keeps

/-- Nobody is asked for on bare IP, and nobody was. -/
theorem waits_for_none (bare : r.linkLog = []) {hop : List UInt8} :
    ¬ (LinkWaits settings r hop ∨ NoRequestYet settings r now hop) := by
  have first {P : LinkHost → Prop} (is : LinkNow settings r P) : P (LinkHost.first settings.link) := by
    obtain ⟨q, run, holds⟩ := is
    generalize is : r.linkLog = log at run
    cases run with
    | nil same => exact same ▸ holds
    | snoc => simp [bare] at is
  rintro (is | ⟨-, is⟩ | ⟨no, -⟩)
  · rcases first is with no | ⟨_, _, -, no, -⟩ <;> cases no
  · obtain ⟨-, no | no⟩ := first is
    · cases no
    · exact absurd no (show ¬ 8 ≤ 0 by decide)
  · cases no

/-- **Nothing below the transports holds a packet back** that goes from 10.0.0.1 to 10.0.0.2. -/
theorem free (is : r.ipLog = ipLog) (bare : r.linkLog = []) {tos : Nat} :
    ¬ Held settings r False now ⟨false, [10, 0, 0, 1], [10, 0, 0, 2], tos⟩ := by
  rintro (⟨st, run, no⟩ | ⟨-, no⟩ | ⟨_, -, waits⟩ | no)
  · have own : (st.hostConfig settings.ip).local4 [10, 0, 0, 1] = true := by
      refine List.any_eq_true.mpr ⟨(0x0A000001#u32, 24#u8), ?_, by decide +kernel⟩
      exact List.mem_map.mpr ⟨_, (one_address is run).addrs ▸ List.mem_singleton_self _, rfl⟩
    exact Bool.false_ne_true (no.symm.trans own)
  · obtain ⟨st, run⟩ := host_runs is
    exact no ⟨_, st, run, fun keeps => leaves is ⟨st, run, keeps⟩, .onLink (near (one_address is run))⟩
  · exact waits_for_none bare waits
  · exact no

end StackAccept.HeldBack
