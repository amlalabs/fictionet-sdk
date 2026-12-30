import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Reroute
import IpLayer.Top.DatagramOf

/-! # The rest of a datagram stands behind it among the messages owed

A later fragment stands first among the frames owed, or behind a fragment of its own datagram (`Owes.followed`). -/

open Aeneas.Std fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerQueue

/-- Whole frames may stand behind any owed. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.SameWay.append_whole {fs added : List StackBoundary.Frame} (way : SameWay fs)
    (whole : ∀ f ∈ added, laterFragment f = false) : SameWay (fs ++ added) := by
  refine List.isChain_append.mpr ⟨way, List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun _ g _ _ is later => ?_,
    fun _ _ g next later => ?_⟩
  · simp [whole g (by simp [is])] at later
  · simp [whole g (List.mem_of_mem_head? next)] at later

/-- `g` is of the datagram of `f`, and goes the same way. -/
structure Follows (f g : StackBoundary.Frame) : Prop where
  datagram : datagramOf g = datagramOf f
  path : frameKey g = frameKey f
  hop : g.nextHop = f.nextHop

namespace OwedMessage

variable {m : OwedMessage}

/-- What the next fragment says of its path is what the message says. -/
theorem Fragmented.fragment_key (cut : m.Fragmented) : frameKey m.fragment = frameKey m.toFrame := by
  have waiting := cut.waiting
  rcases cut.datagram with ⟨four, formed, -, -⟩ | ⟨six, version, traffic⟩
  · have most := cut.most4 four
    simp only [header, four, ↓reduceIte] at waiting
    have octets : m.fragment.bytes = fragment4 m.bytes m.gone (min m.left m.piece) := by simp [fragment, four]
    have inside : 20 + m.gone + min m.left m.piece ≤ m.bytes.length := by simp only [left, header, four, ↓reduceIte]; omega
    have fields := fragment4_fields m.bytes m.gone (min m.left m.piece) (by omega)
    have wide := fragment4_length inside
    rw [← octets] at fields wide
    rw [frameKey4 (by rw [fields.first]), frameKey4 (f := m.toFrame) formed.2.1, IpLayerReroute.key4_eq (by omega),
      IpLayerReroute.key4_eq formed.1, fields.source, fields.destination, fields.tos]
  · simp only [header, six, Nat.reduceEqDiff, ↓reduceIte] at waiting
    have octets : m.fragment.bytes = fragment6 m.bytes m.identification m.gone (min m.left m.piece) := by simp [fragment, six]
    have fields := fragment6_fields m.bytes m.identification m.gone (min m.left m.piece)
    rw [← octets] at fields
    rw [frameKey6 fields.long fields.version, frameKey6 (f := m.toFrame) (by omega) version, Whole.key6, Whole.key6, fields.traffic,
      IpLayerV6.trafficClass6_of_v6TrafficClass_zero _ traffic, IpLayerV6.source6_eq _ fields.long,
      IpLayerV6.destination6_eq _ fields.long, IpLayerV6.source6_eq _ (by omega), IpLayerV6.destination6_eq _ (by omega),
      fields.source, fields.destination]

/-- Each frame is on the path of its message. -/
theorem Sound.frame_key (sound : m.Sound) : ∀ f ∈ m.frames, frameKey f = frameKey m.toFrame :=
  frames_same (fun _ cut => cut.fragment_key) sound

/-- What the messages that have not begun to leave say of their destination, the frames behind the rest of a begun one say. -/
theorem fresh_frames {held : List OwedMessage} (sound : ∀ o ∈ held, o.Sound) (begun : ∀ o ∈ held.tail, o.gone = 0)
    {P : List UInt8 → Prop}
    (fresh : ∀ o ∈ held, o.gone = 0 → P (frameKey o.toFrame).destination) :
    ∀ g ∈ (held.flatMap frames).dropWhile laterFragment, P (frameKey g).destination := by
  intro g member
  rw [(later_frames sound).2] at member
  obtain ⟨o, inside, frame⟩ := List.mem_flatMap.mp member
  have there := (List.dropWhile_sublist _).subset inside
  rw [(sound o there).frame_key g frame]
  exact fresh o there (behind_begun begun o inside)

/-- Every fragment of a message names one datagram. -/
private theorem Fragmented.fragment_datagram (cut : m.Fragmented) : datagramOf m.fragment =
    if m.nextHop.length = 4 then Host.key4 m.bytes else .v6 (natBytes 16 (v6Src m.bytes)) (natBytes 16 (v6Dst m.bytes))
        m.identification := by
  have waiting := cut.waiting
  have numbered := cut.numbered
  unfold datagramOf
  rcases cut.datagram with ⟨four, formed, -, -⟩ | ⟨six, -⟩
  · have most := cut.most4 four
    simp only [header, four, ↓reduceIte] at waiting
    have octets : m.fragment.bytes = fragment4 m.bytes m.gone (min m.left m.piece) := by simp [fragment, four]
    have inside : 20 + m.gone + min m.left m.piece ≤ m.bytes.length := by simp only [left, header, four, ↓reduceIte]; omega
    have fields := fragment4_fields m.bytes m.gone (min m.left m.piece) (by omega)
    have place := fragment4_place m.bytes (length := min m.left m.piece) (show m.gone < 65536 by omega)
    have wide := fragment4_length inside
    rw [← octets] at fields place wide
    have source : source4 m.fragment.bytes = source4 m.bytes := by
      rw [source4, source4, IpLayerOwedSource.slice_eq m.fragment.bytes 12 4 (by omega),
        IpLayerOwedSource.slice_eq m.bytes 12 4 (by have := formed.1; omega)]
      exact congrArg (natBytes 4) fields.source
    have destination : destination4 m.fragment.bytes = destination4 m.bytes := by
      rw [destination4, destination4, IpLayerOwedSource.slice_eq m.fragment.bytes 16 4 (by omega),
        IpLayerOwedSource.slice_eq m.bytes 16 4 (by have := formed.1; omega)]
      exact congrArg (natBytes 4) fields.destination
    rw [frameKey4 (show byteAt m.fragment.bytes 0 / 16 = 4 by rw [fields.first]), ite_eq_left four]
    simp only [Whole.key4, Host.key4, Bool.false_eq_true, ↓reduceIte, source, destination, fields.protocol, place.identification]
  · have octets : m.fragment.bytes = fragment6 m.bytes m.identification m.gone (min m.left m.piece) := by simp [fragment, six]
    have fields := fragment6_fields m.bytes m.identification m.gone (min m.left m.piece)
    have number : fragId (fragment6 m.bytes m.identification m.gone (min m.left m.piece)) 40 = m.identification := by
      simp [fragId, fragment6, be32, beNat, byteAt, natBytes, List.range_succ]
      omega
    have source := fragment6_source m.bytes m.identification m.gone (min m.left m.piece)
    have destination := fragment6_destination m.bytes m.identification m.gone (min m.left m.piece)
    rw [← octets] at fields number source destination
    simp [frameKey6 fields.long fields.version, Whole.key6, Host.key6, six, number, source, destination]

private theorem Fragmented.followed {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) : m.frames.IsChain Follows := by
  rw [frames_fragmented some_]
  split
  · exact List.isChain_singleton _
  · rename_i more
    have rest := cut.rest more
    refine List.isChain_cons.mpr ⟨fun g next => ?_, rest.followed some_⟩
    obtain rfl : m.rest.fragment = g := by
      simpa [frames_fragmented (show m.rest.piece ≠ 0 from some_)] using next
    exact ⟨rest.fragment_datagram.trans cut.fragment_datagram.symm, rest.fragment_key.trans cut.fragment_key.symm, rfl⟩
termination_by m.left
decreasing_by rw [rest_left]; omega

private theorem followed : ∀ {held : List OwedMessage}, (∀ m ∈ held, m.Sound) → (∀ m ∈ held.tail, m.gone = 0) →
    (held.flatMap frames).IsChain fun f g => laterFragment g = true → Follows f g
  | [], _, _ => List.isChain_nil
  | m :: held, sound, begun => by
    refine List.isChain_append.mpr ⟨?_, followed (fun n there => sound n (by simp [there])) fun n there =>
        begun n (List.mem_of_mem_tail there),
      fun _ _ g next later => ?_⟩
    · have way := (sound m (by simp)).way
      split at way
      · exact frames_whole ‹_› ▸ List.isChain_singleton _
      · exact (way.followed ‹_›).imp fun _ _ follows _ => follows
    · cases held with
      | nil => simp at next
      | cons n held =>
        obtain rfl : n.first = g := by simpa [frames_cons] using next
        simp [(sound n (by simp)).first_later, begun n (by simp)] at later

end OwedMessage

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs : List StackBoundary.Frame}

/-- A later fragment that does not stand first among the frames owed stands behind a fragment of its own datagram. -/
theorem Owes.followed (owes : Owes mem q fs) : fs.IsChain fun f g => laterFragment g = true → Follows f g := by
  obtain ⟨held, holds, rfl⟩ := owes
  exact OwedMessage.followed holds.sound holds.begun

end IpLayerQueue
