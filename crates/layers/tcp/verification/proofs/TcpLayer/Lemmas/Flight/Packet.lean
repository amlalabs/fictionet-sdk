import TcpLayer.Lemmas.Flight.Cut
import TcpLayer.Lemmas.Flight.Record

/-! # The packets of the table and their send times

A group `[start, end)` of the table holds packets of `packet_len` octets each,
one after the other from `start` (`PacketOf`). `HasPacket` says that the table
holds the packet `[first, last)` with the send time `sentAt`. After an ACK, a
resend or a record, every packet with a send time is an old one, or the packet
just recorded. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- `[first, last)` is one packet of the group `g`. -/
structure PacketOf (g : flight.PacketRun) (first last : Nat) : Prop where
  low : g.start.val ≤ first
  high : last ≤ g.end.val
  size : last = first + g.packet_len.val
  aligned : g.packet_len.val ∣ first - g.start.val

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {before after : flight.Flight E}

/-- The table holds the packet `[first, last)`, sent at `sentAt`. -/
def HasPacket (lw : PoolProofs.Lawful eR eM) (table : flight.Flight E) (sentAt : U64)
    (first last : Nat) : Prop :=
  sentAt ≠ flight.RESENT ∧ ∃ g ∈ flightGroups lw table, g.sent_at = sentAt ∧ PacketOf g first last

/-- A packet lies in one stored group. -/
theorem HasPacket.inside {sentAt : U64} {first last : Nat} (packet : HasPacket lw before sentAt first last) :
    ∃ i, i < before.len.val ∧ (flightGroupAt lw before i).1 ≤ first ∧
      last ≤ (flightGroupAt lw before i).2.1 := by
  obtain ⟨_, g, held, _, at_⟩ := packet
  obtain ⟨i, present, rfl⟩ := mem_flightGroups.mp held
  exact ⟨i, present, at_.low, at_.high⟩

/-- A packet of a well-formed table holds text past the SYN and below SND.MAX. -/
theorem HasPacket.bounds {iss una maxBound textBound : Nat}
    (wf : FlightWf lw before iss una maxBound textBound)
    {sentAt : U64} {first last : Nat} (packet : HasPacket lw before sentAt first last) :
    iss < first ∧ first < last ∧ last ≤ maxBound ∧ last ≤ first + 1073741826 := by
  obtain ⟨_, g, held, _, low, high, size, _⟩ := packet
  obtain ⟨⟨positive, short, _, _, inMax, _⟩, past⟩ := wf.each held
  dsimp only at positive short inMax
  omega

/-- A table whose groups are all old ones has only old packets. -/
theorem HasPacket.of_groups
    (groups : ∀ i, i < after.len.val → ∃ k, k < before.len.val ∧
      flightRunAt lw after i = flightRunAt lw before k)
    {sentAt : U64} {first last : Nat} (packet : HasPacket lw after sentAt first last) :
    HasPacket lw before sentAt first last := by
  obtain ⟨known, g, held, time, at_⟩ := packet
  obtain ⟨i, present, rfl⟩ := mem_flightGroups.mp held
  obtain ⟨k, old, same⟩ := groups i present
  exact ⟨known, _, mem_flightGroups.mpr ⟨k, old, same.symm⟩, time, at_⟩

/-- After a resend of `[start, finish)`, a packet with a send time is an old one clear of it. -/
theorem OnceKept.packet {start finish : Nat} (kept : OnceKept lw before after start finish)
    {sentAt : U64} {first last : Nat} (packet : HasPacket lw after sentAt first last) :
    HasPacket lw before sentAt first last ∧ (last ≤ start ∨ finish ≤ first) := by
  obtain ⟨known, g, held, time, at_⟩ := packet
  obtain ⟨old, present, sameTime, size, low, high, aligned, clear⟩ :=
    kept g held (by rw [time]; exact known)
  have start_ := at_.low
  have stop := at_.high
  refine ⟨⟨known, old, present, sameTime ▸ time, low.trans at_.low, at_.high.trans high,
    size ▸ at_.size, ?_⟩, clear.imp (by omega) (by omega)⟩
  have split : first - old.start.val = (first - g.start.val) + (g.start.val - old.start.val) := by omega
  rw [split]
  exact Nat.dvd_add (size ▸ at_.aligned) aligned

/-- After a record of one packet, a packet with a send time is an old one or that packet. -/
theorem FlightRecordPost.packet {recorded : flight.PacketRun}
    (post : FlightRecordPost lw before after recorded)
    (whole : recorded.end.val = recorded.start.val + recorded.packet_len.val)
    (filled : ∀ g ∈ flightGroups lw before,
      g.start.val ≤ g.end.val ∧ g.packet_len.val ∣ g.end.val - g.start.val)
    (positive : 0 < recorded.packet_len.val)
    {sentAt : U64} {first last : Nat} (packet : HasPacket lw after sentAt first last) :
    HasPacket lw before sentAt first last ∨
      (first = recorded.start.val ∧ last = recorded.end.val ∧ sentAt = recorded.sent_at) := by
  obtain ⟨known, g, held, time, low, high, size, aligned⟩ := packet
  rcases post.origin g held with old | ⟨prior, old, joins, sameSize, sameTime, rfl⟩ | rfl
  · exact .inl ⟨known, g, old, time, low, high, size, aligned⟩
  · dsimp only at time low high size aligned
    by_cases inside : last ≤ prior.end.val
    · exact .inl ⟨known, prior, old, time, low, inside, size, aligned⟩
    · obtain ⟨ordered, m, count⟩ := filled prior old
      obtain ⟨k, place⟩ := aligned
      have joinsVal : prior.end.val = recorded.start.val := congrArg UScalar.val joins
      rw [sameSize] at size count place
      have above : m < k + 1 := by
        refine Nat.lt_of_mul_lt_mul_left (a := recorded.packet_len.val) ?_
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have below : k < m + 1 := by
        refine Nat.lt_of_mul_lt_mul_left (a := recorded.packet_len.val) ?_
        rw [Nat.mul_add, Nat.mul_one]
        omega
      obtain rfl : k = m := by omega
      exact .inr ⟨by omega, by omega, time.symm.trans sameTime⟩
  · obtain ⟨k, place⟩ := aligned
    have none : k = 0 := by
      by_contra some
      have := Nat.le_mul_of_pos_right g.packet_len.val (Nat.pos_of_ne_zero some)
      omega
    rw [none, Nat.mul_zero] at place
    exact .inr ⟨by omega, by omega, time.symm⟩

end TcpLayerFlight
