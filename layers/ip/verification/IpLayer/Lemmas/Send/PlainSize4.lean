import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.SpecFields.HostPaths

/-! # A datagram without options has a header of 20 octets (RFC 791 3.1)

Every octet of the header after the first 20 is of an option, so a datagram that a host builds for a SEND without
options is 20 octets longer than its data. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-- Octets that frame into no option are none. -/
private theorem no_octets {pos : Nat} {b : Bytes} (items : (frameIpv4Options pos b).items = [])
    (error : (frameIpv4Options pos b).error = none) : b = [] := by
  unfold frameIpv4Options at items error
  split at items
  · rfl
  · grind

/-- No item is dropped when the options are read. -/
private theorem no_items {items : List (Nat × RawOption)} {sending known : Bool} {opts : List (Nat × Ipv4Option)}
    (read : interpretAll items sending known = .ok opts) (none_ : opts = []) : items = [] := by
  subst none_
  cases items with
  | nil => rfl
  | cons item rest =>
    unfold interpretAll at read
    cases first : interpretIpv4Option item.1 item.2 sending known with
    | error => simp [first, bind, Except.bind] at read
    | ok => cases more : interpretAll rest sending known <;> simp [first, more, bind, Except.bind, pure, Except.pure] at read

/-- **The datagram of a SEND without options** is its data and 20 octets. -/
theorem built4_size {cfg : HostConfig} {clock : Nat} {req : Send} {d : Ipv4Datagram} {held : Bool}
    (built : Ipv4Built cfg clock req d held) (plain : req.options = []) :
    d.header.totalLength.toNat = 20 + req.payload.length := by
  obtain ⟨supplied, _, asked, -, count, -⟩ := built.fields.options
  obtain rfl : supplied = [] := by
    rw [plain] at asked
    simpa [requestOptions4, frameIpv4Options, interpretAll, eq_comm] using asked
  have bare : d.header.options = [] := List.length_eq_zero_iff.mp count.symm
  obtain ⟨b, encodes⟩ := built.fields.encodes
  have meaning := encodes.2.2.2.2
  rw [← built.fields.payload_eq]
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · rename_i shape
    split at meaning <;> cases meaning
    rename_i opts read
    have octets := no_octets (no_items read (List.map_eq_nil_iff.mp bare)) shape.2.2.2.2
    have header : v4HeaderLen b = 20 := by
      have size := congrArg List.length octets
      simp only [slice, List.length_take, List.length_drop, List.length_nil] at size
      have : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
      omega
    have small : v4TotalLength b < 65536 := by
      exact Witness.be16_lt b 2
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, slice, List.length_take, List.length_drop]
    omega
  · cases meaning

#print axioms built4_size

end IpLayerSend
