import StackProofs.Top.Accept.StationsLink
import StackProofs.Top.Accept.StationsReplies

/-! # The station of a later fragment

IP owes the fragments of a datagram one behind the other, and each has the hop of the one before it. So the frame of a later
fragment goes along with the last frame that IP wrote of its own (`LastLeft`), and between the two there are only frames of Link and
of the transports. -/

open Aeneas Aeneas.Std fictionet_core fictionet_layer_ip
open FictionetSpec.Ip IpLayerHost IpLayerWire
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

variable {held : List (Nat × Nat)} {claimed more : List (Nat × List U8)} {sent : List (List U8)} {frame : List U8}
  {f : StackBoundary.Frame} {last : Option StackBoundary.Frame}

/-- `f` is an ICMP message for an IPv4 station. Of what IP sends for itself only these can go in fragments: a report of a group
is short. -/
def ownIcmp4 (f : StackBoundary.Frame) : Bool := f.nextHop.length == 4 && v4Protocol f.bytes == 1

/-- The frame has no IPv4 message of ICMP. -/
def NotOfIp (frame : List U8) : Prop := word frame 12 = 0x0800 → octet frame 23 ≠ 1

/-- `frame` is of IPv4 and has the message `f`, as long as a header at least. -/
structure Has (f : StackBoundary.Frame) (frame : List U8) : Prop where
  long : 20 ≤ f.bytes.length
  typed : word frame 12 = 0x0800
  octets : ∃ pad, ipWire (frame.drop 14) = f.bytes ++ pad

/-- `frame` carried the IPv4 message `f` of IP's own to a station that its hop had. The hop of one to every station is its
destination. -/
structure Carried (claimed : List (Nat × List U8)) (f : StackBoundary.Frame) (frame : List U8) : Prop extends Has f frame where
  station : ∃ hop : U32, f.nextHop = natBytes 4 hop.val ∧
    if hop.val / 2 ^ 28 = 14 then (frame.take 6).map (·.val) = groupStation hop.val
    else ToEvery frame ∧ hop.val = StackAccept.long frame 30 ∨ (hop.val, frame.take 6) ∈ claimed

/-- A frame that goes to the station of its hop now carries its message there. -/
theorem Has.carried (has : Has f frame) {hop : U32} (same : f.nextHop = natBytes 4 hop.val)
    (station : GoesToStation held claimed hop.val frame)
    (legal : ToAll held hop.val → hop.val = StackAccept.long frame 30) : Carried claimed f frame where
  toHas := has
  station := by
    refine ⟨hop, same, ?_⟩
    unfold GoesToStation at station
    split_ifs at station ⊢ with _ all
    · exact station
    · exact .inl ⟨station, legal all⟩
    · exact .inr station

theorem Has.protocol (has : Has f frame) : octet frame 23 = v4Protocol f.bytes := by
  obtain ⟨_, octets⟩ := has.octets
  exact octet_carried (i := 9) octets (by have := has.long; omega)

/-- The frames of two fragments of one datagram say so. -/
theorem Has.ofOneDatagram {g : StackBoundary.Frame} {frame' : List U8} (has : Has f frame) (has' : Has g frame')
    (same : Host.key4 g.bytes = Host.key4 f.bytes) : OfOneDatagram frame frame' := by
  obtain ⟨long_, typed, _, octets⟩ := has
  obtain ⟨long', typed', _, octets'⟩ := has'
  simp only [Host.key4, Host.Key.v4.injEq] at same
  obtain ⟨source, destination, protocol, identification⟩ := same
  refine ⟨typed, typed', ?_, ?_, ?_, ?_⟩
  · rw [word_carried (i := 4) octets (by omega), word_carried (i := 4) octets' (by omega)]; exact identification.symm
  · rw [octet_carried (i := 9) octets (by omega), octet_carried (i := 9) octets' (by omega)]; exact protocol.symm
  · rw [long_carried (i := 12) octets (by omega), long_carried (i := 12) octets' (by omega)]
    simp only [be32_slice]; exact congrArg (beNat · 0 4) source.symm
  · rw [long_carried (i := 16) octets (by omega), long_carried (i := 16) octets' (by omega)]
    simp only [be32_slice]; exact congrArg (beNat · 0 4) destination.symm

/-- One of the frames `sent` carried `last`, the last ICMP message that IP sent for itself to an IPv4 station, and none after that
has one. -/
def LastLeft (claimed : List (Nat × List U8)) (sent : List (List U8)) (last : Option StackBoundary.Frame) : Prop :=
  ∀ f ∈ last, ∃ before frame after, sent = before ++ frame :: after ∧ Carried claimed f frame ∧ ∀ x ∈ after, NotOfIp x

theorem LastLeft.mono (left : LastLeft claimed sent last) (grows : claimed ⊆ more) : LastLeft more sent last := by
  intro f is
  obtain ⟨before, frame, after, split, carried, rest⟩ := left f is
  obtain ⟨hop, same, station⟩ := carried.station
  refine ⟨before, frame, after, split, { carried with station := ⟨hop, same, ?_⟩ }, rest⟩
  split_ifs at station ⊢
  · exact station
  · exact station.imp_right fun there => grows there

/-- A frame of Link or of a transport went, or a report of a group. -/
theorem LastLeft.other (left : LastLeft claimed sent last) (other : NotOfIp frame) : LastLeft claimed (sent ++ [frame]) last := by
  intro f is
  obtain ⟨before, w, after, rfl, carried, rest⟩ := left f is
  refine ⟨before, w, after ++ [frame], by simp, carried, fun x inside => ?_⟩
  rcases List.mem_append.mp inside with old | new
  · exact rest x old
  · rwa [List.mem_singleton.mp new]

/-- A message of IP's own went. -/
theorem LastLeft.own (carried : Carried claimed f frame) : LastLeft claimed (sent ++ [frame]) (some f) := by
  rintro _ ⟨⟩
  exact ⟨sent, frame, [], rfl, carried, nofun⟩

/-- **The frame of a later fragment `g` goes along with that of `f`, the one before it.** It goes to the station that the hop of
both has now (`station`), and this hop is the destination if it is a broadcast address now (`legal`). -/
theorem LastLeft.goesAlong {g : StackBoundary.Frame} (left : LastLeft claimed sent (some f))
    (datagram : Host.key4 g.bytes = Host.key4 f.bytes) (more : v4MF f.bytes = true)
    (hops : f.nextHop = g.nextHop) (has : Has g frame) (own : v4Protocol g.bytes = 1) {hop : U32}
    (same : g.nextHop = natBytes 4 hop.val) (station : GoesToStation held claimed hop.val frame)
    (legal : ToAll held hop.val → hop.val = StackAccept.long frame 30) : GoesAlong held claimed sent frame := by
  obtain ⟨before, earlier, after, rfl, carried, rest⟩ := left f rfl
  have one := carried.toHas.ofOneDatagram has datagram
  refine ⟨before, earlier, after, rfl, fun x inside is => ?_, one, ?_, ?_⟩
  · exact rest x inside is.1 (is.2.2.2.1.trans (has.protocol.trans own))
  · obtain ⟨_, octets⟩ := carried.octets
    have flags : octet earlier 20 = byteAt f.bytes 6 := octet_carried (i := 6) octets (by have := carried.long; omega)
    rw [v4MF, decide_eq_true_iff, ← flags] at more
    have low := octet_lt earlier (20 + 1)
    unfold word
    omega
  · obtain ⟨hop', same', was⟩ := carried.station
    obtain rfl : hop' = hop :=
      UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (same'.symm.trans (hops.trans same)))
    have alike {a b : List U8} (is : a.map (·.val) = b.map (·.val)) : a = b :=
      List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) is
    dsimp only
    unfold GoesToStation at station
    split_ifs at station was with group all
    · refine .inl ⟨alike (station.trans was.symm), fun every => ?_⟩
      rw [ToEvery, station] at every
      simp [groupStation] at every
    · rw [← legal all]
      exact was.elim (fun ⟨every, _⟩ => .inl ⟨alike (station.trans every.symm), fun _ => all⟩) fun told =>
          .inr (.inr (.inr ⟨told, all, station⟩))
    · rcases was with ⟨every, is⟩ | told
      · rw [← one.2.2.2.2.2, ← is]
        exact .inr (.inr (.inl ⟨every, all, station⟩))
      · exact .inr (.inl ⟨_, told, station⟩)

#print axioms LastLeft.goesAlong

end StackAccept
