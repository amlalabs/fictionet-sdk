import IpSatisfiable
import IpEmit4Encoded

namespace IpSpec.Interface.SendOptionsExamples

open FictionetSpec.Ip

/-- Two completed Record Route options pass local receive interpretation,
but originating both violates RFC 791 section 3.1's at-most-once rule. -/
def duplicateRecord : List UInt8 := [7, 3, 4, 7, 3, 4]

theorem duplicate_record_locally_accepted : optionFault 26 duplicateRecord 20 = none := by
  decide +kernel

theorem duplicate_record_rejected (s : Machine) (req : Send) :
    ¬ SendOptions4 s { req with options := duplicateRecord } := by
  have area : wireOptions4 s { req with options := duplicateRecord } =
      [7, 3, 4, 7, 3, 4, 0, 0] := by
    simp [wireOptions4, originOptions4, Send.options, Send.source, duplicateRecord, stampArea]
  intro allowed
  have duplicate : Ipv4OptionsError [7, 3, 4, 7, 3, 4, 0, 0] (.optionDuplicate 23) true := by
    exact Or.inr (Or.inr (Or.inl
      ⟨0, 1, 20, 23, .tlv 7 3 [4], .tlv 7 3 [4], 7,
        by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩))
  exact allowed.2.1 _ (by simpa only [area] using duplicate)

/-- Structural interpretation cannot authorize an unassigned Security level
for transmission; RFC 791 section 3.1 supplies the assigned encodings. -/
def unassignedSecurity : List UInt8 := [130, 11, 0, 1, 0, 0, 0, 0, 0, 0, 0]

theorem unassigned_security_locally_accepted : optionFault 31 unassignedSecurity 20 = none := by
  decide +kernel

theorem unassigned_security_rejected (s : Machine) (req : Send) :
    ¬ SendOptions4 s { req with options := unassignedSecurity } := by
  have area : wireOptions4 s { req with options := unassignedSecurity } =
      [130, 11, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simp [wireOptions4, originOptions4, Send.options, Send.source, unassignedSecurity, stampArea]
  intro allowed
  have member : Ipv4Option.security (BitVec.ofNat 16 1) 0 0 0 ∈
      (frameIpv4Options 20 (wireOptions4 s { req with options := unassignedSecurity })).items.map
        (fun item => decodeIpv4Option item.2) := by
    rw [area]
    decide +kernel
  have forbidden : ¬ Ipv4SecurityLevel (BitVec.ofNat 16 1) := by simp [Ipv4SecurityLevel]
  exact forbidden (allowed.2.2 _ member)

/-- A reflected Timestamp whose overflow has just reached fifteen is a valid
wire value, although the next receiving node cannot increment it again. -/
def fullTimestamp : List UInt8 := [68, 4, 5, 240]

theorem full_timestamp_receiver_rejects :
    optionFault 24 fullTimestamp 20 = some 23 := by
  decide +kernel

theorem full_timestamp_sender_accepts (s : Machine) (req : Send) :
    SendOptions4 s { req with options := fullTimestamp } := by
  have area : wireOptions4 s { req with options := fullTimestamp } = fullTimestamp := by
    simp [wireOptions4, originOptions4, Send.options, Send.source, fullTimestamp, stampArea, reflectOption4, byteAt]
  unfold SendOptions4
  rw [area]
  refine ⟨by simp [fullTimestamp, Send.options], ?_, ?_⟩
  · apply sender_options_no_errors
    · decide +kernel
    · intro item member
      have same : item = (20, RawOption.tlv 68 4 [5, 240]) := by
        simpa [fullTimestamp, frameIpv4Options] using member
      subst item
      decide +kernel
    · simp [fullTimestamp, frameIpv4Options]
    · intro index inside
      simp [fullTimestamp, frameIpv4Options] at inside
  · intro option member
    have same : option = Ipv4Option.timestamp 5 (BitVec.ofNat 4 15) 0 [] := by
      simpa [fullTimestamp, frameIpv4Options, decodeIpv4Option, byteAt] using member
    subst option
    trivial

/-- RFC 791 3.1: an option ends where its length octet says, and the header
padding is zero. A Timestamp asked in 7 octets with length 8, or in 10 octets
with length 12, reaches into the padding; on the wire it is the option its
length says, and the originating host stamps it (RFC 1122 3.2.1.8(e)). -/
theorem padded_timestamp_stamped (s : Machine) (req : Send) (now : s.now = 5)
    (source : req.source = [10, 0, 0, 1]) :
    (req.options = [68, 8, 5, 0, 0, 0, 0] →
      wireOptions4 s req = [68, 8, 9, 0, 128, 0, 0, 5]) ∧
    (req.options = [68, 12, 5, 0, 0, 0, 0, 0, 0, 0] →
      wireOptions4 s req = [68, 12, 9, 0, 128, 0, 0, 5, 0, 0, 0, 0]) := by
  constructor <;> intro options <;>
    rw [wireOptions4, originOptions4, paddedOptions4, now, source, options] <;> decide +kernel

#print axioms padded_timestamp_stamped
#print axioms duplicate_record_rejected
#print axioms unassigned_security_rejected
#print axioms full_timestamp_sender_accepts

end IpSpec.Interface.SendOptionsExamples
