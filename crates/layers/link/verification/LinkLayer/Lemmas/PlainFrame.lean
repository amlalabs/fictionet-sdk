import Link.Facts.WireFormat
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Progress.Related
import RfcFormLinkCalls

/-! # The frames of the link's log are plain

The rules let a host take an ARP or an IPv4 packet from an RFC 1042 frame too (RFC 1122 section 2.3.3), or leave it.
The link leaves it: in its log each ARP packet taken and each IPv4 packet handed up has a frame with a type field. The
rules let a Neighbor Solicitation have extension headers and room for security; the link writes none. -/

open Aeneas Aeneas.Std Result
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- The frame of an ARP packet the event takes has the type field 0806, that of an IPv4 packet it hands up 0800. A
Neighbor Solicitation it sends for an address other than an own one has the IPv6 header alone before its message. -/
def PlainFrame : _root_.Link.Calls.Ev → Prop
  | .station (.arp _ f _ _ _) => ∃ data, f.payload = .typed _root_.Link.Eth.etherTypeArp data
  | .station (.ip _ f (some (.ipv4 data _))) => f.payload = .typed _root_.Link.Eth.etherTypeIPv4 data
  | .ns _ _ _ _ ip _ _ _ => ip.extensionHeaders = [] ∧ ip.securityOverhead = 0
  | _ => True

/-- What a call took from below holds the frames that came in the call and no other. -/
theorem frame_of_tookBelow {raw : _root_.Link.Bytes} : ∀ {done xs : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)},
    _root_.Link.Calls.Below.frame raw ∈ Machines.Calls.tookBelow linkReading done xs →
      ∃ b, .below b ∈ xs ∧ raw = b.bytes.val.map _root_.Link.ofWire
  | _, [], took => by simp [Machines.Calls.tookBelow] at took
  | _, e :: _, took => by
    rcases List.mem_append.mp took with first | rest
    · cases e with
      | below b => cases b; exact ⟨_, List.mem_cons_self, by simpa [linkReading] using first⟩
      | unsent _ | deferred _ | failed _ | waiting _ => simp [linkReading] at first
      | _ => exact absurd first List.not_mem_nil
    · obtain ⟨b, came, same⟩ := frame_of_tookBelow rest
      exact ⟨b, List.mem_cons_of_mem _ came, same⟩

/-- A frame that a call hands down is one that crossed in the call. -/
theorem frame_of_downs {w : _root_.Link.Bytes} {out : List _root_.Link.Calls.Down} : ∀ {xs : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)},
    List.Forall₂ linkReading.down (Machines.Calls.downs xs) out → .frame w ∈ out →
      ∃ asked wire, .down (.unit asked wire) ∈ xs := by
  intro xs read there
  obtain ⟨item, crossed, is⟩ := LinkLayerProgress.forall₂_mem_right read there
  obtain ⟨e, inside, down⟩ := List.mem_filterMap.mp crossed
  cases e <;> cases item <;> simp_all [Machines.Calls.Ev.asDown, linkReading]
  exact ⟨_, _, inside⟩

/-- No frame crosses between the link and the device. -/
def NoFrame (xs : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  (∀ frame, .below frame ∉ xs) ∧ ∀ asked wire, .down (.unit asked wire) ∉ xs

/-- Of an event without a frame there is nothing to show. -/
theorem plainFrame_of_no_frame {c : _root_.Link.Calls.Config} {e : _root_.Link.Calls.Ev}
    (came : ∀ raw, .frame raw ∉ (_root_.Link.Calls.rfc c).below e)
    (went : ∀ raw, .frame raw ∉ (_root_.Link.Calls.rfc c).down e) : PlainFrame e := by
  unfold PlainFrame
  split
  · exact absurd (List.mem_cons_self ..) (came _)
  · exact absurd (List.mem_cons_self ..) (came _)
  · exact absurd (List.mem_cons_self ..) (went _)
  · trivial

theorem plainFrame_of_silent {c : _root_.Link.Calls.Config} {e : _root_.Link.Calls.Ev}
    (below : (_root_.Link.Calls.rfc c).below e = []) (down : (_root_.Link.Calls.rfc c).down e = []) : PlainFrame e :=
  plainFrame_of_no_frame (fun _ => by rw [below]; exact List.not_mem_nil) (fun _ => by rw [down]; exact List.not_mem_nil)

/-- Of a call in which no frame crossed there is nothing to show. -/
theorem plainFrame_of_crossed {c : _root_.Link.Calls.Config} {es : List _root_.Link.Calls.Ev}
    {done xs : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (took : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading done xs)
    (gave : List.Forall₂ linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down))
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e) : ∀ e ∈ es, PlainFrame e :=
  plain.elim (fun none_ _ there => plainFrame_of_no_frame
    (fun _ inside =>
      have ⟨b, came, _⟩ := frame_of_tookBelow (took ▸ List.mem_flatMap_of_mem there inside)
      none_.1 b came)
    (fun _ inside =>
      have ⟨asked, wire, went⟩ := frame_of_downs gave (List.mem_flatMap_of_mem there inside)
      none_.2 asked wire went)) id

/-- An IPv4 packet handed up from a frame with a type field came under 0800. -/
private theorem handsUp_ipv4 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame} {kind : Nat}
    {data d : _root_.Link.Bytes} {cast : StackBoundary.LinkCast} (typed : f.payload = .typed kind data)
    (up : _root_.Link.Eth.HandsUp r f (some (.ipv4 d cast))) : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 d := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient at up
  simp only [typed] at up ⊢
  grind

/-- When the one frame that came has a type field, it is that of what the call takes. -/
theorem plainFrame_of_frame {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame} {kind : Nat}
    {data : _root_.Link.Bytes} (receives : _root_.Link.Eth.Receives b (.ok f)) (typed : f.payload = .typed kind data)
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (took : ∀ x ∈ es.flatMap (_root_.Link.Calls.rfc c).below, x = .frame b)
    (silent : es.flatMap (_root_.Link.Calls.rfc c).down = []) : ∀ e ∈ es, PlainFrame e := by
  induction runs with
  | nil _ => exact fun _ none_ => absurd none_ List.not_mem_nil
  | snoc _ step ih =>
    rw [List.flatMap_append] at took silent
    obtain ⟨silent, down⟩ := List.append_eq_nil_iff.mp silent
    intro e there
    rcases List.mem_append.mp there with before | last
    · exact ih (fun x inside => took x (List.mem_append_left _ inside)) silent e before
    · cases List.mem_singleton.mp last
      unfold PlainFrame
      split
      · cases took _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)))
        obtain ⟨_, _, ⟨same, _, _, packet, _⟩, _⟩ := step
        cases same.ok_unique receives
        simp only [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, typed] at packet
        split at packet
        · split at packet
          · rename_i arp; exact ⟨data, by rw [typed, arp]⟩
          · cases packet
        · cases packet
      · cases took _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)))
        obtain ⟨_, _, ⟨same, _, up, _⟩, _⟩ := step
        cases same.ok_unique receives
        exact handsUp_ipv4 typed up
      · cases down
      · trivial

end LinkLayerArp
