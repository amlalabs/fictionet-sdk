import IpReassembly4
import IpEchoOptions

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- The actual padded option area constrained by Emits4. -/
def emittedOptions4 (s : Machine) (req : Send) : Bytes :=
  wireOptions4 s req

def emittedMeaning4 (s : Machine) (req : Send) (bytes : Bytes) : Ipv4Datagram :=
  Reassembly4.datagramOf bytes
    ((frameIpv4Options 20 (emittedOptions4 s req)).items.map (fun item => decodeIpv4Option item.2))

/-- The generic IPv4 sender envelope. Option-producing callers prove their
own structural sender rules; this theorem joins the actual emitted octets,
including options, padding, length and generated checksum, to Ipv4Encodes. -/
theorem emits4_encodes (s : Machine) (req : Send) (bytes : Bytes)
    (emits : Emits4 s req bytes) (short : req.options.length ≤ 40)
    (optionsValid : ∀ e, ¬ Ipv4OptionsError (emittedOptions4 s req) e true)
    (security : ∀ o ∈ (frameIpv4Options 20 (emittedOptions4 s req)).items.map
        (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True) :
    Ipv4Encodes (emittedMeaning4 s req bytes) bytes := by
  let words := (req.options.length + 3) / 4
  have wordsBound : words ≤ 10 := by dsimp [words]; omega
  change bytes.length = 20 + 4 * words + req.payload.length ∧ _ at emits
  obtain ⟨len, first, tos, total, reserved, df, mf, offset, ttl, protocol,
    source, destination, area, checksum, canonical, body⟩ := emits
  have ihl : v4Ihl bytes = 5 + words := by
    simp only [v4Ihl, first]
    omega
  have version : v4Version bytes = 4 := by
    simp only [v4Version, first]
    omega
  have header : v4HeaderLen bytes = 20 + 4 * words := by simp only [v4HeaderLen, ihl]; omega
  have optionsArea : slice bytes 20 (v4HeaderLen bytes - 20) = emittedOptions4 s req := by
    rw [header]
    simpa only [Nat.add_sub_cancel_left, emittedOptions4, wireOptions4, words] using area
  obtain ⟨framed, interpreted⟩ := sender_options_interpreted (emittedOptions4 s req) optionsValid
  have checked : bytes.length ≥ 20 ∧ v4Ihl bytes ≥ 5 ∧ v4HeaderLen bytes ≤ v4TotalLength bytes ∧
      v4TotalLength bytes ≤ bytes.length ∧
      (frameIpv4Options 20 (slice bytes 20 (v4HeaderLen bytes - 20))).error = none := by
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [optionsArea]
    exact framed
  have meaning : ipv4Meaning bytes true = some (emittedMeaning4 s req bytes) := by
    simp only [ipv4Meaning, checked, and_self, ite_true, optionsArea, framed, interpreted,
      emittedMeaning4, Reassembly4.datagramOf, List.map_map, Function.comp_def]
  have verifies : ChecksumVerifies (bytes.take (v4HeaderLen bytes)) := by rw [header]; exact checksum
  have wireOptionsValid (e : Ipv4Error) :
      ¬ Ipv4OptionsError (slice bytes 20 (v4HeaderLen bytes - 20)) e true := by
    rw [optionsArea]
    exact optionsValid e
  have valid : Ipv4Valid bytes true := by
    intro e
    cases e with
    | truncated => simp only [Ipv4HasError]; omega
    | badVersion => exact fun has => has.2 version
    | badIhl => simp only [Ipv4HasError]; omega
    | badChecksum => exact fun has => has.2.2.2 verifies
    | badTotalLength => exact fun has => Nat.not_lt_of_ge checked.2.2.1 has.2
    | reservedFlag =>
      intro has
      have clear : v4ReservedFlag bytes = false := by simp [v4ReservedFlag, reserved]
      have impossible : false = true := clear.symm.trans has.2
      cases impossible
    | fragmentMisaligned =>
      intro has
      have impossible : false = true := mf.symm.trans has.2.2.1
      cases impossible
    | _ => exact fun has => wireOptionsValid _ has.2
  exact ⟨valid, total.symm, by rw [header]; exact canonical, security, meaning⟩

#print axioms emits4_encodes

/-- An admitted ordinary send satisfies the sender option conditions at the
admission point, so its encoded refinement needs no extra semantic premise. -/
theorem emits4_encodes_of_sendable (cfg : Config) (s : Machine) (req : Send) (bytes : Bytes)
    (sendable : Sendable4 cfg s req) (emits : Emits4 s req bytes) :
    Ipv4Encodes (emittedMeaning4 s req bytes) bytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, short, options, _⟩ := sendable
  exact emits4_encodes s req bytes emits short options.2.1 options.2.2

#print axioms emits4_encodes_of_sendable

end IpSpec.Interface
