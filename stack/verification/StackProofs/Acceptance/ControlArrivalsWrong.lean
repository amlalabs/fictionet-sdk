import StackProofs.Acceptance.ControlOwed
import StackAcceptance.IpPackets6

/-! # Hosts with five IP bugs are refused

No run of `ControlRun` has the step of a host that

* gives up a live reassembly for a new datagram (`given_up_refuted`);
* drops a packet with an AH or ESP header in silence, whole or malformed (`ipsec_dropped_refuted`);
* hands up a packet to an interface-local group from another node (`interface_local_refuted`), or one with too much padding (`padded_refuted`);
* leaves an Echo Request to a group unanswered with no reason (`group_echo_refuted`).

`ah_packet`, `ah_malformed`, `local_packet`, `padded_packet` and `echo_packet` are packets these speak of. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerAcceptance.Runs StackAcceptance.IpRuns
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {c₀ : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
  {e : IpNativeRoutedEv}

/-- The last event of a run is one the text allows, at the state before it. -/
theorem last_arrived (run : ControlRun c₀ start (log ++ [e]) st) : ∃ before, ControlRun c₀ start log before ∧ Arrived c₀ before e := by
  generalize is : log ++ [e] = whole at run
  cases run with
  | nil => exact absurd is (by simp)
  | next run _ _ _ arrived =>
    obtain ⟨rfl, h⟩ := List.append_inj' is rfl
    cases h
    exact ⟨_, run, arrived⟩

theorem given_up_refuted {ev : Whole.Ev} (known : wholeEvent e = some ev)
    (gives : (∃ now p link old, ev = .evictReasm4 now p link old) ∨ ∃ now p group at_ field old, ev = .evictReasm6 now p group at_ field old) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨_, _, arrived⟩ := last_arrived run
  rcases gives with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp only [Arrived, known] at arrived

/-- The host in force at `e` walks a packet's headers as every host of the stack does. -/
theorem walks (st : IpEvolvedState) (e : IpNativeRoutedEv) : Walks (hostConfigTaking (st.hostConfig c₀) (takenIn e)) :=
  hostConfig_walks c₀ st _

/-- The packet has no reason to be dropped whatever it is, but for an IPsec header that is malformed. -/
structure Sound6 (p : List UInt8) : Prop where
  long : 40 ≤ p.length ∧ v6Version p = 6 ∧ 40 + v6PacketPayloadLength p ≤ p.length
  soft : (ipv6Walk (protocolConfig6 bare) p).soft = []
  early : v6EarlyHbhError (protocolConfig6 bare) p = none
  padded : overPadded bare p (p.length + 1) (byteAt p 6) 40 true = false
  size : limit6 p < 2 ^ 32
  source : multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false
  destination : interfaceLocal6 (destination6 p) = false ∧ loopback6 (destination6 p) = false ∧ scopeZero6 (destination6 p) = false

/-- A packet to the host whose headers end at an AH or ESP header is not dropped in silence. -/
theorem ipsec_dropped_refuted {p : List UInt8} {group : Bool} {protocol position : Nat} (known : wholeEvent e = some (.recv6 p group .none))
    (sound : Sound6 p) (ipsec : walked bare p = .upper protocol position)
    (here : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ToHost (hostConfigTaking (st.hostConfig c₀) (takenIn e)) p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, arrived⟩ := last_arrived run
  have same := walks (c₀ := c₀) before e
  simp only [Arrived, known] at arrived
  rcases arrived with (h | h | (h | h) | h | h | h) | ⟨_, _, h, _⟩
  · obtain ⟨a, b, c⟩ := sound.long
    rcases h with h | ⟨_, _, h⟩ <;> omega
  · exact h.2 sound.long.2.1
  · exact h ⟨sound.destination.2.1, here before ran, sound.source.1, sound.source.2, sound.destination.2.2,
    fun local_ => by rw [sound.destination.1] at local_; cases local_⟩
  · rw [sound.destination.1] at h; cases h.2
  · unfold OverPadded6 at h; rw [same.overPadded, sound.padded] at h; cases h
  · rw [same.walked, ipsec] at h; cases h
  · exact absurd h (Nat.not_le.mpr sound.size)
  · rw [same.walked, ipsec] at h; cases h

/-- A packet with a reason to be dropped is not handed up. -/
theorem dropped_not_told {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d)))
    (drop : ∀ st : IpEvolvedState, ControlRun c₀ start log st →
      Dropped6 (hostConfigTaking (st.hostConfig c₀) (takenIn e)) st.q.loopback p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, arrived⟩ := last_arrived run
  simp only [Arrived, known, Told6] at arrived
  exact arrived (drop before ran)

theorem interface_local_refuted {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d))) (local_ : interfaceLocal6 (destination6 p) = true)
    (wire : ∀ st, ControlRun c₀ start log st → st.q.loopback = false) : ¬ ControlRun c₀ start (log ++ [e]) st :=
  dropped_not_told known fun st ran => .inr (.inr (.inl (.inr ⟨wire st ran, local_⟩)))

theorem padded_refuted {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d))) (padded : OverPadded6 bare p) :
    ¬ ControlRun c₀ start (log ++ [e]) st :=
  dropped_not_told known fun st _ => .inr (.inr (.inr (.inl (by
    unfold OverPadded6 at padded ⊢; rw [(walks st e).overPadded]; exact padded))))

/-- An Echo Request, to a group or not, is answered when the host has no reason not to. -/
theorem group_echo_refuted {now : Nat} {p : List UInt8} {group : Bool} {out : Host.Upward} {act : Icmp6Action}
    (known : wholeEvent e = some (.icmp6 now p group out act []))
    (asks : ∀ st : IpEvolvedState, ControlRun c₀ start log st →
      let cfg := hostConfigTaking (st.hostConfig c₀) (takenIn e)
      EchoRequest6 cfg p ∧ ¬ EchoDrop6 cfg st.q (Answerable6 st cfg p) (longest6 st cfg p) p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, arrived⟩ := last_arrived run
  simp only [Arrived, known, Told6] at arrived
  obtain ⟨echo, may⟩ := asks before ran
  exact may ((arrived.2 echo).mp trivial)

/-! ## The packets -/

/-- The octets of `fe80::2`. -/
private def far : List UInt8 := [0xfe, 0x80] ++ List.replicate 13 0 ++ [2]
private def packet (next : UInt8) (source destination body : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat body.length, next, 64] ++ source ++ destination ++ body
private def udp : List UInt8 := [0x30, 0x39, 0x27, 0x0f, 0, 8, 0, 0]

/-- An Authentication Header of 24 octets, and UDP. -/
private def ah : List UInt8 := packet 51 far allNodes ([17, 4, 0, 0, 0, 0, 1, 0] ++ List.replicate 16 0 ++ udp)
/-- One that says 704 octets where 24 are left. -/
private def ahLong : List UInt8 := packet 51 far allNodes ([0, 174, 0, 0, 0x2b, 0x0c, 0x78, 0x53] ++ List.replicate 16 0)
private def nodeLocal : List UInt8 := packet 17 far ([0xff, 1] ++ List.replicate 13 0 ++ [1]) udp
/-- A Hop-by-Hop header with one PadN of ten octets. -/
private def padded : List UInt8 := packet 0 far allNodes ([17, 1, 1, 8] ++ List.replicate 8 0 ++ [1, 2, 0, 0] ++ udp)
private def echo : List UInt8 := packet 58 far allNodes [128, 0, 130, 52, 0, 1, 0, 1]

theorem ah_packet : Sound6 ah ∧ walked bare ah = .upper 51 40 := by
  refine ⟨?_, by decide +kernel⟩
  constructor <;> decide +kernel
theorem ah_malformed : Sound6 ahLong ∧ walked bare ahLong = .upper 51 40 := by
  refine ⟨?_, by decide +kernel⟩
  constructor <;> decide +kernel
theorem local_packet : interfaceLocal6 (destination6 nodeLocal) = true := by decide +kernel
theorem padded_packet : OverPadded6 bare padded := by unfold OverPadded6; decide +kernel
/-- Every host of the stack reads it as an Echo Request. -/
theorem echo_packet (st : IpEvolvedState) (e : IpNativeRoutedEv) :
    EchoRequest6 (hostConfigTaking (st.hostConfig c₀) (takenIn e)) echo := by
  refine ⟨40, ?_, by unfold WellFormed6; decide +kernel, ?_, 0, 1, 1, [], by decide +kernel⟩
  · rw [(walks st e).walked]; decide +kernel
  · intro error; cases error <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;> decide +kernel

end StackAccept
