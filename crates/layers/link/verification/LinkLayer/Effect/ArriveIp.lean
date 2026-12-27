import FictionetLayerLink.Groups.arrive_ip
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.StationSend

/-! # What a frame on bare IP becomes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- What `arrive_ip` answers: unicast IPv4 when the first nibble is 4, unicast IPv6 when the first
nibble is 6 and IPv6 is enabled, and `Done` otherwise. -/
theorem arrive_ip_answer (octets : Slice U8) (ipv6_disabled : Bool) :
    arrive_ip octets ipv6_disabled =
      ok (match octets.val.head? with
        | some first =>
          if first.val / 16 = 4 then .Up (.Packet (.Ipv4 octets .Unicast))
          else if first.val / 16 = 6 ∧ ipv6_disabled = false then .Up (.Packet (.Ipv6 octets false))
          else .Done
        | none => .Done) := by
  unfold arrive_ip
  cases eq : octets.val with
  | nil =>
    have empty : core.slice.Slice.is_empty octets = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, eq]
    rw [empty, Std.bind_ok]; rfl
  | cons head rest =>
    have some_ : core.slice.Slice.is_empty octets = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, eq]
    have read : Slice.index_usize octets 0#usize = ok head := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, eq]
    obtain ⟨v, shifted, value⟩ :=
      LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := head) (y := 4#i32) (by decide) (by decide))
    have nibble : v.val = head.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using value.1
    rw [some_, Std.bind_ok, ite_eq_right (by decide), read, Std.bind_ok, shifted, Std.bind_ok]
    dsimp only [List.head?_cons]
    split
    · have four : head.val / 16 = 4 := by rw [← nibble]; rfl
      simp only [four, ↓reduceIte]
      show Std.bind (input_of IPV4 .Unicast octets) _ = _
      simp [input_of]
    · have six : head.val / 16 = 6 := by rw [← nibble]; rfl
      have ne4 : ¬ head.val / 16 = 4 := by omega
      rw [ite_eq_right ne4]
      simp only [six, true_and]
      cases ipv6_disabled
      · simp only [Bool.false_eq_true, ↓reduceIte]
        show Std.bind (input_of IPV6 .Unicast octets) _ = _
        simp [input_of, show IPV6 ≠ IPV4 by rw [ipv6_eq, ipv4_eq]; decide]
      · simp only [Bool.true_eq_false, ↓reduceIte]
    · rename_i ne4 ne6
      have not4 : head.val / 16 ≠ 4 := fun h => ne4 (UScalar.eq_of_val_eq (by rw [nibble, h]; rfl))
      have not6 : head.val / 16 ≠ 6 := fun h => ne6 (UScalar.eq_of_val_eq (by rw [nibble, h]; rfl))
      simp only [not4, not6, false_and, ↓reduceIte]

/-- Octets whose first four bits are 4 go up as an IPv4 packet, whole. -/
theorem arrive_ip_four {octets : Slice U8} (four : ∃ first ∈ octets.val.head?, first.val / 16 = 4)
    (ipv6_disabled : Bool) :
    arrive_ip octets ipv6_disabled = ok (.Up (.Packet (.Ipv4 octets .Unicast))) := by
  obtain ⟨first, member, nibble⟩ := four
  cases eq : octets.val with
  | nil => simp [eq] at member
  | cons head rest =>
    obtain rfl : head = first := by simpa [eq] using member
    have some_ : core.slice.Slice.is_empty octets = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, eq]
    have read : Slice.index_usize octets 0#usize = ok head := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, eq]
    obtain ⟨v, shifted, value⟩ :=
      LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := head) (y := 4#i32) (by decide) (by decide))
    have is : v = 4#u8 := UScalar.eq_of_val_eq (by
      have : v.val = head.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using value.1
      rw [this, nibble]; rfl)
    subst is
    unfold arrive_ip
    rw [some_, Std.bind_ok, ite_eq_right (by decide), read, Std.bind_ok, shifted, Std.bind_ok]
    show Std.bind (input_of IPV4 .Unicast octets) _ = _
    simp [input_of]

/-- What goes up from a frame on bare IP is the whole frame, as an IPv4 or an IPv6 packet. -/
theorem arrive_ip_up {octets : Slice U8} {ipv6_disabled : Bool} {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (ran : arrive_ip octets ipv6_disabled = ok (.Up packet)) :
    (∃ cast, packet = .Packet (.Ipv4 octets cast)) ∨ ∃ group, packet = .Packet (.Ipv6 octets group) := by
  unfold arrive_ip at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · simp only [input_of, ↓reduceIte, Std.bind_ok] at ran
    cases Library.ok_inj ran; exact .inl ⟨_, rfl⟩
  · split at ran
    · cases Library.ok_inj ran
    · simp only [input_of, show IPV6 ≠ IPV4 by rw [ipv6_eq, ipv4_eq]; decide, ↓reduceIte, Std.bind_ok] at ran
      cases Library.ok_inj ran; exact .inr ⟨_, rfl⟩
  · cases Library.ok_inj ran

/-- The same of `Link::arrive`. -/
theorem arrive_bare_up {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {link after : Link M A N O N6 R6 D6 Ow OU} (bare : link.medium = .Ip) {now : U64} {octets : Slice U8}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem link now { bytes := octets } = ok (.Up packet, after)) :
    (∃ cast, packet = .Packet (.Ipv4 octets cast)) ∨ ∃ group, packet = .Packet (.Ipv6 octets group) := by
  generalize same : (fictionet_core.layer.Arrival.Up packet, after) = out at ran
  cases (arrive_effect mem link now { bytes := octets } out).mp ran with
  | overLimitIp => cases same
  | ip _ _ _ read => cases same; exact arrive_ip_up read
  | overLimitEth _ medium | fast4 _ medium | short _ medium | eth _ medium => rw [bare] at medium; cases medium

/-- A frame on bare IP leaves the link as it was. -/
theorem arrive_bare_link {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {link after : Link M A N O N6 R6 D6 Ow OU} (bare : link.medium = .Ip) {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)} {answer}
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem link now below = ok (answer, after)) : after = link := by
  cases (arrive_effect mem link now below _).mp ran with
  | overLimitIp | ip => rw [← bare]
  | overLimitEth _ medium | fast4 _ medium | short _ medium | eth _ medium => rw [bare] at medium; cases medium

end LinkEffect
