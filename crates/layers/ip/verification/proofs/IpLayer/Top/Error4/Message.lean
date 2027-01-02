import IpLayer.Inv.IpInv
import IpLayer.Lemmas.Queue.Fragmentation4
import IpLayer.Lemmas.SpecFields.Meaning4
import IpLayer.Top.Error4.Key
import IpLayer.Top.HostReading

/-! # The frames of an ICMPv4 message

`Written4` says what octets this host writes for one. The message may go whole or in fragments (`Written4.sound`). Each
frame goes the way of the message and fits its path (`Written4.part`), the frames carry the datagram as the rules ask
(`Written4.carries`), and the first alone counts as the datagram whose Identification was drawn (`Written4.drawn`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole FictionetSpec.Ip.Witness
open IpLayerHost IpLayerQueue IpLayerWire
open IpLayerQueue.OwedMessage hiding datagram4

set_option autoImplicit false

namespace IpLayerTop

variable {d : Ipv4Datagram} {m : OwedMessage}

/-- A message longer than its header may wait in the queue, to go whole or in pieces of whole blocks of eight octets. -/
theorem Written4.sound (message : Written4 d m.bytes) (four : m.nextHop.length = 4) (start : m.gone = 0)
    (eight : m.piece % 8 = 0) (shorter : 20 + m.piece < m.bytes.length) (large : m.piece ≠ 0 → 48 ≤ m.piece)
    (numbered : m.identification < 2 ^ 32) (service : m.tos = 0) (own : HostMessage m.bytes) : m.Sound := by
  have encoded := message.encodes.fields
  obtain ⟨_, _, ordered, _, _, _, _, same⟩ := meaning_parts encoded.meaning
  have last : v4MF m.bytes = false := by have := message.whole.2; rwa [same] at this
  obtain ⟨long, version, ihl, _, sum⟩ := valid_trusted encoded.valid
  refine ⟨?_, service, own⟩
  split
  · simp [endsMessage, message.first, last, start]
  · have most : m.bytes.length ≤ 65535 := by
      have := beNat_lt m.bytes 2 2
      rw [encoded.length_eq]
      exact Nat.le_of_lt_succ this
    exact {
      piece8 := eight
      small := by omega
      gone8 := by rw [start]
      waiting := by simp only [header, four, start, ↓reduceIte]; omega
      two := by simpa only [header, four, ↓reduceIte] using shorter
      large := fun _ => large ‹_›
      undelivered := fun six => absurd (four.symm.trans six) (by decide)
      numbered
      most := by rwa [OwedMessage.longest, ite_eq_left four]
      datagram := .inl ⟨four, ⟨long, version, ihl, ordered, encoded.length_eq.ge, sum⟩, clean4_of_first message.first,
        by unfold v4HeaderLen v4Ihl; rw [message.first]⟩ }

/-- A host reads a datagram without options as its sender wrote it. -/
theorem read_received {b : List UInt8} (encodes : Ipv4Encodes d b) (first : byteAt b 0 = 69) :
    ipv4Meaning b false true = some d :=
  (IpLayerV4.ipv4Meaning_sending_eq_recv_no_opts b (by unfold v4HeaderLen v4Ihl; omega)).symm.trans encodes.fields.meaning

/-- A frame of a message on the way `key` to the next hop `hop`, over a path that carries `most` octets after the header. -/
structure Part4 (key : PathKey) (hop : List UInt8) (most : Nat) (f : StackBoundary.Frame) : Prop where
  next_hop : f.nextHop = hop
  tos : f.tos = 0
  first : byteAt f.bytes 0 = 69
  length : f.bytes.length ≤ 20 + most
  more : v4MF f.bytes = true → 48 ≤ (payload4 f.bytes).length
  goes : Whole.key4 f.bytes = key
  read : ∃ e, ipv4Meaning f.bytes false true = some e

theorem Part4.header {key : PathKey} {hop : List UInt8} {most : Nat} {f : StackBoundary.Frame} (part : Part4 key hop most f) :
    IpLayerSend.OwedHeader f.bytes :=
  ⟨fun _ _ => ⟨part.first, part.more⟩, fun six => by have := part.first; omega⟩

/-- The fragments of a message that does not go whole. -/
private theorem fragmented (sound : m.Sound) (some_ : m.piece ≠ 0) :
    m.Fragmented ∧ 0 < count m.left m.piece ∧
      m.frames = (List.range (count m.left m.piece)).map fun i => (m.later i).fragment := by
  replace sound := sound.way
  rw [ite_eq_right some_] at sound
  have waiting := sound.waiting
  have more : m.left ≠ 0 := by unfold OwedMessage.left; omega
  exact ⟨sound, (lt_count some_).mpr (by omega), frames_range m some_ more⟩

/-- Every frame of the message goes its way and fits its path. -/
theorem Written4.part (message : Written4 d m.bytes) (sound : m.Sound) (four : m.nextHop.length = 4)
    (start : m.gone = 0) (service : m.tos = 0) {most : Nat} (fits : m.piece = 0 → m.bytes.length ≤ 20 + most)
    (small : m.piece ≤ most) (blocks : m.piece ≠ 0 → 48 ≤ m.piece) : ∀ f ∈ m.frames,
      Part4 (key4Datagram d) m.nextHop most f := by
  have service' : m.tos = d.header.tos.toNat := by rw [service, message.tos]; rfl
  intro f there
  by_cases whole : m.piece = 0
  · obtain rfl : f = m.toFrame := by simpa [frames_whole whole] using there
    have last := message.whole.2
    rw [(meaning4_reads message.encodes.fields.meaning).2.2.2.1] at last
    exact ⟨rfl, service, message.first, fits whole, fun more => absurd (last.symm.trans more) nofun,
      key4_of_carries4 ⟨message.encodes, service'⟩, _, read_received message.encodes message.first⟩
  · obtain ⟨cut, _, frames⟩ := fragmented sound whole
    rw [frames, List.mem_map] at there
    obtain ⟨i, before, rfl⟩ := there
    have before := List.mem_range.mp before
    have encodes := cut.read whole start four message.encodes message.first message.df before
    have octets := later_octets start four i
    have first : byteAt (m.later i).fragment.bytes 0 = 69 := by rw [octets]; exact (fragment4_octets ..).1
    have inside := (lt_count whole).mp before
    have left : m.left = m.bytes.length - 20 := by simp [OwedMessage.left, header, four, start]
    refine ⟨rfl, rfl, first, ?_, fun more => ?_, (key4_of_carries4 ⟨encodes, by
      show 0 = d.header.tos.toNat
      rw [message.tos]; rfl⟩).trans rfl, _, read_received encodes first⟩
    · rw [octets, fragment4_length (by omega)]
      omega
    · obtain ⟨-, -, -, mf, -, data⟩ := meaning4_reads encodes.fields.meaning
      have := blocks whole
      rw [← mf] at more
      rw [← data]
      simp only [OwedMessage.datagram4, decide_eq_true_eq] at more ⊢
      simp only [slice, List.length_take, List.length_drop]
      omega

/-- The frames carry the datagram within the `limit` of its path. It leaves in fragments only when it is longer. -/
theorem Written4.carries (message : Written4 d m.bytes) (sound : m.Sound) (four : m.nextHop.length = 4)
    (start : m.gone = 0) (service : m.tos = 0) {limit : Nat} (least : 68 ≤ limit)
    (fits : m.piece = 0 → m.bytes.length ≤ limit) (small : 20 + m.piece ≤ limit)
    (long : m.piece ≠ 0 → limit < m.bytes.length) : Carries4Reply limit d m.frames := by
  by_cases whole : m.piece = 0
  · exact .inl ⟨_, frames_whole whole, ⟨message.encodes, by rw [service, message.tos]; rfl⟩, fits whole⟩
  · exact (fragmented sound whole).1.carries4 whole start four message.encodes message.first message.df message.whole
      message.tos least small (long whole)

/-- What the record of draws counts a frame without options as. -/
private theorem owed_read {f : StackBoundary.Frame} (encodes : Ipv4Encodes d f.bytes) (first : byteAt f.bytes 0 = 69) :
    owedDatagram4 ipChoices f = if d.header.fragmentOffset.toNat = 0 then some d else none := by
  have meaning : ipv4Meaning f.bytes false ipChoices.timestampOption = some d := read_received encodes first
  unfold owedDatagram4
  rw [ite_eq_right (by simp [first]), meaning]

/-- The first frame of the message counts as a datagram with the Identification of `d`, and no other counts. -/
theorem Written4.drawn (message : Written4 d m.bytes) (sound : m.Sound) (four : m.nextHop.length = 4)
    (start : m.gone = 0) : ∃ f more e, m.frames = f :: more ∧ owedDatagram4 ipChoices f = some e ∧ ¬ Ipv4Atomic e ∧
      e.header.identification = d.header.identification ∧ Ipv4IdKey e = Ipv4IdKey d ∧
      ∀ g ∈ more, owedDatagram4 ipChoices g = none := by
  have divisible : d.header.df ≠ true := by simp [message.df]
  by_cases whole : m.piece = 0
  · exact ⟨_, _, d, frames_whole whole, by rw [owed_read message.encodes message.first, ite_eq_left message.whole.1],
      fun atomic => divisible atomic.1, rfl, rfl, by simp⟩
  · obtain ⟨cut, some_, frames⟩ := fragmented sound whole
    have read {i : Nat} (before : i < count m.left m.piece) :=
      owed_read (cut.read whole start four message.encodes message.first message.df before)
        (by rw [later_octets start four]; exact (fragment4_octets ..).1)
    obtain ⟨k, all⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'
    rw [all, List.range_succ_eq_map, List.map_cons, List.map_map] at frames
    refine ⟨_, _, _, frames, (read some_).trans (ite_eq_left (by simp [OwedMessage.datagram4])),
      fun atomic => divisible atomic.1, rfl, rfl, fun g there => ?_⟩
    obtain ⟨i, before, rfl⟩ := List.mem_map.mp there
    have before : i + 1 < count m.left m.piece := by have := List.mem_range.mp before; omega
    have inside := (lt_count whole).mp before
    have most := cut.most4 four
    have eight := cut.piece8
    have least : m.piece ≤ (i + 1) * m.piece := Nat.le_mul_of_pos_left _ i.succ_pos
    have left : m.left ≤ m.bytes.length := by unfold OwedMessage.left; omega
    refine (read before).trans (ite_eq_right ?_)
    show (BitVec.ofNat 13 ((i + 1) * m.piece / 8)).toNat ≠ 0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end IpLayerTop
