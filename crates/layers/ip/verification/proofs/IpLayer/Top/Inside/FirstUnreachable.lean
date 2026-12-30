import IpLayer.Lemmas.Queue.Frames
import IpLayer.Top.OwedWithout
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.Written6
import IpLayer.Top.Runs.Unreachable

/-! # The first frame of an owed Destination Unreachable names what the message does -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerQueue IpLayerWireFacts

set_option autoImplicit false

namespace IpLayerTop

variable {n : Nat} {told : List Whole.FromTransport} {b : List UInt8}

/-- The first fragment of a Destination Unreachable names the protocol: a fragment has the 48 octets that every IPv4 link carries.
-/
private theorem Unreachable4.fragment (about : Unreachable4 n b) {length : Nat} (long : 48 ≤ length) (fits : 20 + length < b.length)
    (small : b.length ≤ 65535) : Unreachable4 n (fragment4 b 0 length) := by
  obtain ⟨header, flags⟩ := OwedMessage.fragment4_octets b 0 length
  have total : v4TotalLength (fragment4 b 0 length) = 20 + length := by
    simp [v4TotalLength, fragment4, fragmentHeader4, be16, beNat, byteAt, natBytes, List.range_succ]
    omega
  have data (k : Nat) (inside : k < length) : byteAt (fragment4 b 0 length) (20 + k) = byteAt b (20 + k) := by
    have size (sum : Nat) : (fragmentHeader4 b 0 length sum).length = 20 := by simp [fragmentHeader4, IpLayerWire.length_natBytes]
    rw [fragment4, byteAt, List.getElem?_append_right (by rw [size]; omega), size, slice, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, byteAt]
    congr 3
    omega
  exact {
    header
    long := total ▸ (by omega)
    first := by unfold v4FragmentOffset; rw [flags]; split <;> decide
    icmp := by
      rw [← about.icmp]
      simp [v4Protocol, fragment4, fragmentHeader4, byteAt, natBytes, List.range_succ]
      exact Witness.byteAt_lt b 9
    type := (data 0 (by omega)).trans about.type
    names := (data 17 (by omega)).trans about.names }

/-- While the first frame of an owed message tells only of packets that were handed back, so does the message. -/
theorem _root_.IpLayerQueue.OwedMessage.Sound.unreachable {m : OwedMessage} (sound : m.Sound) (start : m.gone = 0)
    (first : UnreachableTold told m.first.bytes) : UnreachableTold told m.bytes := by
  unfold OwedMessage.first at first
  split at first
  · exact first
  rename_i some_
  have cut := sound.way
  rw [ite_eq_right some_] at cut
  have two := cut.two
  rintro n (about | about)
  · obtain ⟨four, -⟩ | ⟨-, six, -⟩ := cut.datagram
    · have large := cut.large four
      refine first n (.inl ?_)
      simp only [OwedMessage.fragment, OwedMessage.left, OwedMessage.header, four, ↓reduceIte, start, Nat.sub_zero] at two ⊢
      exact about.fragment (by omega) (by omega) (cut.most4 four)
    · rw [v6Version, about.header] at six; cases six
  · obtain ⟨-, formed, -⟩ | ⟨six, -⟩ := cut.datagram
    · exact absurd (about.version.symm.trans formed.2.1) (by decide)
    · exact absurd about.type (cut.undelivered six)

theorem OwedWithout.unreachable {f : StackBoundary.Frame} {owed left : List StackBoundary.Frame}
    (without : OwedWithout f owed left) (each : ∀ g ∈ owed, UnreachableTold told g.bytes) : UnreachableTold told f.bytes := by
  obtain ⟨_, m, _, rfl, start, sound, -, rfl, -⟩ := without
  exact (sound m (by simp)).unreachable start (each _ (by simp [OwedMessage.frames_cons m]))

/-- A datagram for another protocol than ICMP is no Destination Unreachable. -/
theorem _root_.IpLayerTop.Simple4.unreachable (plain : Simple4 b) (other : v4Protocol b ≠ 1) : UnreachableTold told b := by
  rintro n (about | about)
  · exact absurd about.icmp other
  · exact absurd (about.version.symm.trans plain.formed.2.1) (by decide)

/-- A packet for another upper layer than ICMPv6 is none. -/
theorem _root_.IpLayerTop.Simple6.unreachable {protocol : Nat} (plain : Simple6 b protocol) (other : protocol ≠ 58) :
    UnreachableTold told b := by
  rintro n (about | about)
  · exact absurd (plain.formed.2.1.symm.trans (congrArg (· / 16) about.header)) (by decide)
  · exact absurd (plain.next.symm.trans about.icmp) other

end IpLayerTop
