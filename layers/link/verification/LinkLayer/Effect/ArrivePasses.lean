import LinkLayer.Effect.Arrive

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
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · exact nomatch (Library.ok_pair_inj ran).1
      · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨message, -, ran⟩ := Library.bind_ok_inv ran
        cases message with
        | none => exact nomatch (Library.ok_pair_inj ran).1
        | some read =>
          obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
          cases is : read.header <;> rw [is] at ran
          case RouterSolicitation => exact nomatch (Library.ok_pair_inj ran).1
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

/-- A frame that Link does not answer `Done` leaves Link as it was, or moves its clock. -/
theorem arrive_passes {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)}
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem s now below = ok (answer, s')) (more : answer ≠ .Done) :
    s' = s ∨ ∃ clock, Link.advance mem s clock = ok s' := by
  have same {m : Medium} (is : s.medium = m) : { s with medium := m } = s := by rw [← is]
  cases (arrive_effect mem s now below _).mp ran with
  | overLimitIp | overLimitEth => exact absurd rfl more
  | ip _ med => exact .inl (same med)
  | fast4 _ med adv => exact .inr ⟨_, by rwa [same med] at adv⟩
  | short _ med adv _ _ _ run =>
    rw [same med] at adv
    rcases arrive_short_client_or_drop run with dropped | ⟨_, _, _, _, client⟩
    · exact absurd (Prod.mk.inj dropped).1 more
    · exact .inr ⟨_, by rwa [client_passes client more]⟩
  | eth _ med adv _ taken =>
    rw [same med] at adv
    cases taken with
    | decodeErr | tagged | otherUnicast | llc => exact absurd rfl more
    | client _ _ _ _ _ _ _ client => exact .inr ⟨_, by rwa [client_passes client more]⟩

end LinkEffect
