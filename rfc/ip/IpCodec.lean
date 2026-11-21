import IpWire

/-!
# The receiver and sender contracts can be met

Every receiver, sender and fragmenter contract of the spec has a function that
meets it: the IPv4, IPv6, ICMP and ICMPv6 receivers and senders, the IPv4 and
IPv6 fragmenters, and the AH, ESP and ESP-plaintext relations.

The receivers are the checked decoders of `IpReceive4`, `IpReceive6` and
`IpReceiveIcmp`; the AH, ESP and plaintext decoders are the spec's meaning
functions, as `IpsecHeaderContract` requires. Each sender and fragmenter
returns an output that meets the spec's sending relation whenever one exists
(`chooseEncode`): the spec defines what may be sent by a relation, and the
sender here is that relation's choice function, so it refuses exactly what no
conforming sender can send. It does send: it encodes an IPv4 datagram, an
IPv6 packet, an ICMP Echo and an ICMPv6 Echo Request (`senders_send`).
-/

namespace FictionetSpec.Ip
namespace Witness

open Classical in
/-- An output related to `x` by `R`, when there is one. -/
noncomputable def chooseEncode {α : Type} (R : α → Bytes → Prop) (x : α) : Option Bytes :=
  if h : ∃ b, R x b then some (Classical.choose h) else none

theorem chooseEncode_sound {α : Type} {R : α → Bytes → Prop} {x : α} {b : Bytes}
    (h : chooseEncode R x = some b) : R x b := by
  unfold chooseEncode at h
  split at h
  · rename_i e
    cases h
    exact Classical.choose_spec e
  · cases h

theorem chooseEncode_complete {α : Type} {R : α → Bytes → Prop} {x : α} (h : ∃ b, R x b) :
    ∃ b, chooseEncode R x = some b := by
  unfold chooseEncode
  split
  · exact ⟨_, rfl⟩
  · contradiction

/-- RFC 791 3.1: the octets for a datagram whose checksum field the sender fills. -/
def Ipv4Sends (d : Ipv4Datagram) (b : Bytes) : Prop :=
  ∃ d', Ipv4Encodes d' b ∧ d' = { d with header := { d.header with checksum := d'.header.checksum } }

open Classical in
noncomputable def chooseList {α β : Type} (R : α → List β → Prop) (x : α) : Option (List β) :=
  if h : ∃ l, R x l then some (Classical.choose h) else none

theorem chooseList_sound {α β : Type} {R : α → List β → Prop} {x : α} {l : List β}
    (h : chooseList R x = some l) : R x l := by
  unfold chooseList at h
  split at h
  · rename_i e
    cases h
    exact Classical.choose_spec e
  · cases h

theorem chooseList_complete {α β : Type} {R : α → List β → Prop} {x : α} (h : ∃ l, R x l) :
    ∃ l, chooseList R x = some l := by
  unfold chooseList
  split
  · exact ⟨_, rfl⟩
  · contradiction

/-- The IPv6 fragmentations `Ipv6FragmenterContract` allows. -/
def Ipv6Fragments (cfg : Ipv6Config) (mtu : Nat) (ident : BitVec 32) (orig : Bytes)
    (pkts : List Bytes) : Prop :=
  ∃ upperLen parts, Ipv6Split cfg upperLen orig parts ∧ Ipv6Fragmentation mtu ident parts pkts

/-- RFC 791 3.2 (receiving), RFC 791 3.1 (sending): the IPv4 contracts. -/
theorem ipv4_contracts :
    Ipv4ReceiverContract decode4 ∧ Ipv4EncoderContract (chooseEncode Ipv4Sends) :=
  ⟨decode4_contract, fun _ _ h => chooseEncode_sound h, fun _ h => chooseEncode_complete h⟩

/-- RFC 8200 (receiving and sending), for every recognition profile. -/
theorem ipv6_contracts (cfg : Ipv6Config) :
    Ipv6ReceiverContract cfg (decode6 cfg) ∧ Ipv6EncoderContract cfg (chooseEncode (Ipv6Encodes cfg)) :=
  ⟨decode6_contract cfg, fun _ _ h => chooseEncode_sound h, fun _ h => chooseEncode_complete h⟩

/-- RFC 792 and RFC 1122 3.2.2: the ICMP contracts. -/
theorem icmp4_contracts :
    Icmp4ReceiverContract decodeIcmp4 ∧ Icmp4EncoderContract (chooseEncode Icmp4Encodes) :=
  ⟨decodeIcmp4_contract, fun _ _ h => chooseEncode_sound h, fun _ h => chooseEncode_complete h⟩

/-- RFC 4443: the ICMPv6 contracts. -/
theorem icmp6_contracts :
    Icmp6ReceiverContract decodeIcmp6 ∧
      Icmp6EncoderContract (fun s d => chooseEncode (Icmp6Encodes s d)) :=
  ⟨decodeIcmp6_contract, fun _ _ _ _ h => chooseEncode_sound h,
    fun _ _ _ h => chooseEncode_complete h⟩

/-- RFC 791 2.3 and 3.2: an IPv4 fragmentation exists exactly when one is
returned, and each one returned is one `Ipv4Fragmentation` allows. -/
theorem fragment4_contract (mtu : Nat) (packet : Ipv4Datagram) :
    (∀ fragments, chooseList (Ipv4Fragmentation mtu) packet = some fragments →
      Ipv4Fragmentation mtu packet fragments) ∧
    ((∃ fragments, Ipv4Fragmentation mtu packet fragments) →
      ∃ fragments, chooseList (Ipv4Fragmentation mtu) packet = some fragments) :=
  ⟨fun _ h => chooseList_sound h, fun h => chooseList_complete h⟩

/-- RFC 8200 4.5: the IPv6 fragmenter contract. -/
theorem fragment6_contract (cfg : Ipv6Config) :
    Ipv6FragmenterContract cfg (fun mtu ident => chooseList (Ipv6Fragments cfg mtu ident)) :=
  fun _ _ _ => ⟨fun _ h => chooseList_sound h, fun h => chooseList_complete h⟩

/-- RFC 4302 and RFC 4303: the AH and ESP relations. -/
theorem ipsec_contract :
    IpsecHeaderContract ahMeaning (fun v => chooseEncode (AhEncodes v)) espMeaning
      (chooseEncode EspEncodes) :=
  { ah_decode := fun _ _ => rfl
    ah_encode := fun _ _ _ h => chooseEncode_sound h
    ah_complete := fun _ _ h => chooseEncode_complete h
    esp_decode := fun _ => rfl
    esp_encode := fun _ _ h => chooseEncode_sound h
    esp_complete := fun _ h => chooseEncode_complete h }

/-- RFC 4303 2.4 to 2.6: the ESP plaintext is read by its meaning and written
as `EspPlaintextEncodes` allows, whenever it can be. -/
theorem plaintext_contract :
    (∀ v iv block padding p b,
      chooseEncode (EspPlaintextEncodes v iv block padding) p = some b →
        EspPlaintextEncodes v iv block padding p b) ∧
    (∀ v iv block padding p, (∃ b, EspPlaintextEncodes v iv block padding p b) →
      ∃ b, chooseEncode (EspPlaintextEncodes v iv block padding) p = some b) :=
  ⟨fun _ _ _ _ _ _ h => chooseEncode_sound h, fun _ _ _ _ _ h => chooseEncode_complete h⟩

/-! ## The senders send -/

theorem echo4_encodes : Icmp4Encodes (.echo 0 1 1 [0x68, 0x69]) echo4 := by
  refine ⟨echo4_valid, by decide +kernel, by decide +kernel, ?_, trivial, trivial⟩
  intro k hk
  have : icmp4UnusedOctets (icmpType echo4) (icmpCode echo4) = [] := by decide +kernel
  rw [this] at hk
  cases hk

theorem echo6_encodes : Icmp6Encodes doc6a doc6b (.echoRequest 0 1 1 [0x68, 0x69]) echo6 := by
  refine ⟨echo6_valid, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; revert h; decide +kernel)

/-- `example6` is what a sender emits for its meaning, under every
recognition profile. -/
theorem example6_encodes (cfg : Ipv6Config) : ∃ p, Ipv6Encodes cfg p example6 := by
  have walk := example6_walk cfg
  have len : ¬ example6.length < 40 := by decide +kernel
  have ver : ¬ v6Version example6 ≠ 6 := by decide +kernel
  have pl : ¬ example6.length < 40 + v6PacketPayloadLength example6 := by decide +kernel
  obtain ⟨p, hp⟩ := meaning6_some (cfg := cfg) len ver pl (tail := .upper 58 40) (by rw [walk])
  have shape : p.exts = [] ∧ p.tail = .upper 58 40 := by
    unfold ipv6Meaning at hp
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega, by omega⟩), walk] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨rfl, rfl⟩
  refine ⟨p, example6_valid cfg, by decide +kernel, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (by decide +kernel : v6JumboField example6 = none) h
  · intro off h; rw [shape.2] at h; cases h
  · intro e he; rw [shape.1] at he; cases he
  · intro off h; rw [shape.2] at h; cases h
  · intro off h; rw [shape.2] at h; cases h
  · intro e he; rw [shape.1] at he; cases he

/-- The senders encode a datagram, a packet, an ICMP Echo and an ICMPv6 Echo
Request: they are not the sender that refuses everything. -/
theorem senders_send :
    (∃ d b, chooseEncode Ipv4Sends d = some b) ∧
    (∀ cfg, ∃ p b, chooseEncode (Ipv6Encodes cfg) p = some b) ∧
    (∃ b, chooseEncode Icmp4Encodes (.echo 0 1 1 [0x68, 0x69]) = some b) ∧
    (∃ b, chooseEncode (Icmp6Encodes doc6a doc6b) (.echoRequest 0 1 1 [0x68, 0x69]) = some b) := by
  refine ⟨?_, fun cfg => ?_, chooseEncode_complete ⟨_, echo4_encodes⟩,
    chooseEncode_complete ⟨_, echo6_encodes⟩⟩
  · obtain ⟨d, encodes, -⟩ := timestamp_partial_slot
    exact ⟨d, chooseEncode_complete ⟨partialSlot, d, encodes, rfl⟩⟩
  · obtain ⟨p, encodes⟩ := example6_encodes cfg
    exact ⟨p, chooseEncode_complete ⟨_, encodes⟩⟩

end Witness
end FictionetSpec.Ip
