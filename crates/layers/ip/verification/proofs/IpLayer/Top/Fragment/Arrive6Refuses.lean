import IpLayer.Top.Fragment.Steps6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Runs.TakenStep

/-! # Wrong answers that `Fragment6` refuses

A host that loses a fragment it has a place for, and one that loses a packet put together from fragments because
that packet is a fragment itself, take no step that `ReasonedStep` allows. A fragment is never handed up. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {c₀ : Config} {st st' : IpEvolvedState} {now : U64}
  {address : TakenAddress} {router : Option U128} {p : List UInt8} {group : Bool} {k : Key}

/-- A fragment that no reason of `Arrive6` drops is not lost without a word (`recv6 .none`), on a link of 1280 octets
or more. A smaller link may drop one that is too long for its slot. -/
theorem lost_fragment_refused
    (large : ∀ read, 1280 ≤ (hostConfigTaking (st.hostConfig c₀) read).mtu6)
    (wanted : ∀ read, ¬ Silent6 (hostConfigTaking (st.hostConfig c₀) read) st.q p) :
    ¬ ReasonedStep c₀ st (routedEv (.recv6 p group .none) now address router) st' := by
  rintro ⟨_, reason, _⟩
  unfold Reasoned6 at reason
  rw [routedEv_reads] at reason
  simp only [routedEv_seen] at reason
  rcases reason with silent | small
  · exact wanted _ silent
  · exact absurd small.1 (Nat.not_lt.mpr (large _))

/-- A packet put together, a fragment itself for one, that no reason of `Arrive6` drops is not lost. -/
theorem lost_made_fragment_refused
    (large : ∀ read, 1280 ≤ (hostConfigTaking (st.hostConfig c₀) read).mtu6)
    (wanted : ∀ read, ¬ Silent6 (hostConfigTaking (st.hostConfig c₀) read) (released st.q k) p) :
    ¬ ReasonedStep c₀ st (routedEv (.completeReasm6 k p group .none) now address router) st' := by
  rintro ⟨_, reason, _⟩
  unfold Reasoned6 at reason
  rw [routedEv_reads] at reason
  simp only [routedEv_seen] at reason
  rcases reason with silent | small
  · exact wanted _ silent
  · exact absurd small.1 (Nat.not_lt.mpr (large _))

/-- The arrival of a fragment answers `Done` or `Held`: it hands nothing up and refuses nothing. -/
theorem Fragment6.answers {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Hosted}
    {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {es : List IpNativeRoutedEv}
    {i : Ids4} (post : Fragment6 mem c₀ h now p group st i a s' es st') : a = .Done ∨ a = .Held := by
  cases post with
  | dropped => exact .inl rfl
  | kept _ _ _ rest =>
    obtain ⟨_, _, _, _, _, _, _, last⟩ := rest
    rcases last with ⟨done, _⟩ | ⟨done, _⟩ | ⟨held, _⟩
    · exact .inl done
    · exact .inl done
    · exact .inr held

/-- What IP holds for a transport is a packet the rules put together, not another one. -/
theorem other_packet_held_refused {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    (held : (ipCompletionNativeLayer mem).held s = ok (some (.Upward (.Transport protocol d))))
    (other : ∀ k, st.q.held = some k → ¬ Completed6 st.q k (wire d.packet.val) (IpLayerV4.castOf d.link != .unicast)) :
    ¬ Holds6 mem c₀ h now address s st := by
  rintro ⟨k, full, group, ev, above, up, free, heldK, completed, _, _, _, _, _, gives, _, transport, _⟩
  obtain ⟨rfl, rfl⟩ := transport protocol d (Option.some.inj (Library.ok_inj (gives.symm.trans held)))
  exact other k heldK completed

end IpLayerTop
