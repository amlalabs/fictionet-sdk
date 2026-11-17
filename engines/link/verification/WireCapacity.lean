import LinkEngineSpec

/-! The output reserve uses the option bound of the actual admitted IPv6
packet, not a restriction on arbitrary semantic actions. -/

namespace LinkWireCapacity

open LinkEngineSpec

/-- RFC 4861 section 4.6: every framed option occupies at least eight
octets, including options which later semantic processing ignores. -/
theorem scanOptions_count (bytes : Bytes) :
    8 * (Link.Nd.scanOptions bytes).1.length ≤ bytes.length := by
  match bytes with
  | [] => simp [Link.Nd.scanOptions, Link.Nd.scanOptionsAux]
  | [_] => simp [Link.Nd.scanOptions, Link.Nd.scanOptionsAux]
  | kind :: length :: rest =>
    rw [Link.Nd.scanOptions_eq]
    dsimp only
    split
    · simp
    · rename_i positive
      split
      · simp
      · rename_i fits
        have tail := scanOptions_count (rest.drop (8 * length.toNat - 2))
        cases parsed : Link.Nd.scanOptions (rest.drop (8 * length.toNat - 2)) with
        | mk options error =>
          simp only [parsed, List.length_drop] at tail
          simp only [List.length_cons]
          omega
termination_by bytes.length
decreasing_by simp; omega

theorem parseOptions_count (bytes : Bytes) (options : List Link.Nd.RawOption)
    (parsed : Link.Nd.parseOptions bytes = .ok options) : 8 * options.length ≤ bytes.length := by
  unfold Link.Nd.parseOptions at parsed
  split at parsed
  · rename_i result scanned
    cases parsed
    have count := scanOptions_count bytes
    simpa only [scanned] using count
  · cases parsed

theorem decodeFields_count (kind : Link.Nd.Kind) (icmp : Bytes) (message : NdMessage)
    (decoded : Link.Nd.decodeFields kind icmp = some message) :
    8 * message.options.length ≤ icmp.length := by
  unfold Link.Nd.decodeFields at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · rename_i options parsed
      cases Option.some.inj decoded
      have count := parseOptions_count (icmp.drop kind.fixedLen) options parsed
      simp only [List.length_drop] at count
      simp only [List.length_map]
      omega
    · cases decoded

theorem receives_count (rx : Link.Nd.Receiver) (ip : IpFields) (icmp : Bytes) (message : NdMessage)
    (received : Link.Nd.Receives rx ip icmp (.accept message.body message.options)) :
    8 * message.options.length ≤ icmp.length := by
  obtain ⟨_, received⟩ := received
  split at received
  · rcases received with impossible | ⟨_, impossible⟩ <;> cases impossible
  · rcases received with ⟨_, impossible⟩ | ⟨decoded, valid, accepted⟩
    · cases impossible
    · rcases accepted with ⟨ignore, _, accepted⟩ | ⟨_, impossible⟩
      · obtain ⟨_, kind, _, _, _, fields⟩ := valid
        have count := decodeFields_count kind icmp decoded fields
        have filtered := List.length_filter_le
          (fun o => !Link.Nd.unusableOnEthernet o && !Link.Nd.mustIgnore rx o && !ignore o)
          (Link.Nd.usedOptions decoded)
        have used := List.length_filter_le
          (fun o => decoded.body.kind.uses.contains o.type) decoded.options
        injection accepted with body options
        rw [options]
        change (Link.Nd.usedOptions decoded).length ≤ decoded.options.length at used
        omega
      · cases impossible

/-- RFC 8200 section 3: the actual IPv6 Payload Length is a 16-bit field. -/
theorem payload16_bound (bytes : Bytes) (offset : Nat) : Link.be16At bytes offset ≤ 65535 := by
  have first : Link.byteAt bytes offset < 256 := UInt8.toNat_lt_size _
  have second : Link.byteAt bytes (offset + 1) < 256 := UInt8.toNat_lt_size _
  unfold Link.be16At
  omega

/-- RFC 8200 section 3 and RFC 4861 section 4.6 bound every delivered
message, including packets with authenticated extension chains. -/
theorem delivered_options {rx : Link.Nd.Receiver} {layer : Link.Nd.Ipv6Layer}
    {wire : Bytes} {ip : IpFields} {message : NdMessage} {authenticated : Bool}
    (delivered : Interface.NdDelivers rx layer wire ip message authenticated) :
    message.options.length ≤ 8191 := by
  obtain ⟨_, _, icmp, header, payload, _, _, _, _, _, _, length,
    _, _, _, _, size, _, received, _⟩ := delivered
  have wireBound := payload16_bound header 4
  have options := receives_count rx ip icmp message received
  omega

#print axioms delivered_options

end LinkWireCapacity
