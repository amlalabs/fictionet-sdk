import LinkLayer.Effect.Advance
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Medium

/-! # What Link does not take, it leaves alone

Link reads ARP packets and Neighbor Discovery messages itself and answers `Done`. A frame it answers otherwise
moves its clock and nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s s' : Link M A N O N6 R6 D6 Ow OU}
  {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}

/-- An IPv6 packet that Link hands on is no Neighbor Discovery message, and changes nothing. -/
private theorem discovery_passes {now : U64} {source : Std.Array U8 6#usize} {packet : Slice U8}
    (ran : discovery.Link.discovery mem s now source packet = ok (false, s')) : s' = s := by
  unfold discovery.Link.discovery at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases (Library.ok_pair_inj ran).1
  · obtain ⟨envelope, -, ran⟩ := Library.bind_ok_inv ran
    cases envelope with
    | none => exact (Library.ok_pair_inj ran).2.symm
    | some _ =>
      exfalso
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · exact nomatch (Library.ok_pair_inj ran).1
      · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨message, -, ran⟩ := Library.bind_ok_inv ran
        cases message with
        | none => exact nomatch (Library.ok_pair_inj ran).1
        | some read =>
          obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
          cases is : read.header <;> rw [is] at ran
          all_goals
            obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
            exact nomatch (Library.ok_pair_inj ran).1

private theorem client_passes {source : Std.Array U8 6#usize} {kind : U16}
    {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    (ran : Link.client mem s source kind cast data = ok (answer, s')) (more : answer ≠ .Done) : s' = s := by
  unfold Link.client at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact absurd (Library.ok_pair_inj ran).1.symm more
  · obtain ⟨input, -, ran⟩ := Library.bind_ok_inv ran
    cases input with
    | none =>
      dsimp only at ran
      split at ran
      · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        exact absurd (Library.ok_pair_inj ran).1.symm more
      · exact absurd (Library.ok_pair_inj ran).1.symm more
    | some _ =>
      dsimp only at ran
      split at ran
      · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · exact absurd (Library.ok_pair_inj ran).1.symm more
        · obtain ⟨⟨read, _⟩, message, ran⟩ := Library.bind_ok_inv ran
          cases read with
          | true => exact absurd (Library.ok_pair_inj ran).1.symm more
          | false => exact (Library.ok_pair_inj ran).2.symm.trans (discovery_passes message)
      · exact (Library.ok_pair_inj ran).2.symm

private theorem advanced {now clock : U64} (time : fictionet_core.layer.call_time now = ok clock) (med : s.medium = .Ethernet)
    (adv : Link.advance mem { s with medium := .Ethernet } clock = ok s') : Link.advance mem s now = ok s' := by
  obtain rfl := Library.ok_inj ((Machines.call_time_eq now).symm.trans time)
  rwa [medium_same med, advance_eq, advancedLink_callNow, ← advance_eq mem] at adv

/-- A frame that Link does not answer `Done` leaves Link as it was, or moves its clock to `now`. -/
theorem arrive_passes {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)}
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below = ok (answer, s')) (more : answer ≠ .Done) :
    s' = s ∨ Link.advance mem s now = ok s' := by
  cases (arrive_effect mem s now below _).mp ran with
  | overLimitIp | overLimitEth => exact absurd rfl more
  | ip _ med => exact .inl (medium_same med)
  | fast4 time med adv => exact .inr (advanced time med adv)
  | short time med adv _ _ _ run =>
    rcases arrive_short_client_or_drop run with dropped | ⟨_, _, _, _, client⟩
    · exact absurd (Prod.mk.inj dropped).1 more
    · exact .inr (client_passes client more ▸ advanced time med adv)
  | eth time med adv _ taken =>
    cases taken with
    | decodeErr | tagged | otherUnicast | llc => exact absurd rfl more
    | client _ _ _ _ _ _ _ client => exact .inr (client_passes client more ▸ advanced time med adv)

end LinkEffect
