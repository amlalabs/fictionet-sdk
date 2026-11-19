import DhcpEngineSpec

/-! RFC 2132 section 3.3: subnet masks have an address value, not a
boolean. A length-only capacity witness cannot certify encodability. -/

namespace DhcpEngineSpec.Packing

private def bad : Parameter := ⟨1, .flag false⟩

private def message : Message := {
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 1
  parameters := [bad] }

theorem bad_fits : Fits message 576 := by
  refine ⟨⟨[(53, 1), (1, 1)], [], []⟩, ?_⟩
  decide

/-- Freeze the former setup predicate: it checked option codes but not
whether the configured value could obey that option's RFC rule. -/
def FormerSound (c : ServerConfig) : Prop :=
  2 ≤ c.outputCapacity ∧ 0 < c.offerMilliseconds ∧ c.addresses ≠ [] ∧
  (∀ p ∈ c.pools, ∀ a ∈ p.addresses, a ≠ 0 ∧ onSubnet p a = true) ∧
  (∀ p ∈ c.pools, Dhcp.durLe p.defaultLease p.maximumLease ∧
    (∀ n, p.defaultLease = .seconds n → 0 < n) ∧
    (∀ n, p.maximumLease = .seconds n → 0 < n)) ∧
  (∀ entry ∈ c.clientLeaseDurations, ∀ n, entry.2 = .seconds n → 0 < n) ∧
  (∀ entry ∈ c.interfacePools ++ c.relayPools, entry.2 < c.pools.length) ∧
  (∀ entry ∈ c.reachableIdentifiers, entry.2 ≠ [] ∧
    ∀ a ∈ entry.2, a ∈ c.addresses) ∧
  (∀ i, i < c.pools.length → ∃ addresses, (i, addresses) ∈ c.reachableIdentifiers) ∧
  (∀ p ∈ c.explicitDefaults, configurationCode p.code = true)

theorem former_bad_config_sound {c : ServerConfig} (h : FormerSound c) :
    FormerSound ({ c with explicitDefaults := [bad] } : ServerConfig) := by
  rcases h with ⟨hc, ht, ha, hp, hl, hd, hi, hr, he, _⟩
  exact ⟨hc, ht, ha, hp, hl, hd, hi, hr, he, by
    change ∀ p ∈ [bad], configurationCode p.code = true
    decide⟩

theorem bad_not_valid : ¬ bad.Valid := by
  rintro ⟨kind, bytes, code, value⟩
  have actual : Dhcp.kindOf bad.code = some .addr := rfl
  rw [actual] at code
  cases code
  simp only [Dhcp.Kind.decode, Value.toWire, bad] at value
  split at value <;> cases value

/-- The corrected setup predicate rejects the former counterexample;
the protocol's mask rule, encoding contract and receive rules are unchanged. -/
theorem bad_config_rejected (c : ServerConfig) :
    ¬ ({ c with explicitDefaults := [bad] } : ServerConfig).Sound := by
  intro sound
  have valid := sound.2.2.2.2.2.2.2.2.2.2 bad (by simp) (by decide)
  exact bad_not_valid valid

private theorem no_flag_mask (w : Dhcp.Message) :
    bad ∉ Interface.parametersOfWire w := by
  simp only [Interface.parametersOfWire, List.mem_filterMap]
  rintro ⟨n, hn, h⟩
  split at h
  · obtain ⟨v, hv, heq⟩ := Option.map_eq_some_iff.mp h
    have hc : UInt8.ofNat n = 1 := congrArg Parameter.code heq
    have hval : v = .flag false := congrArg Parameter.value heq
    rw [hc, hval] at hv
    have hk : Dhcp.kindOf 1 = some .addr := rfl
    cases ho : w.opts 1 with
    | none => simp [Dhcp.Message.value, ho, hk] at hv
    | some bytes =>
      simp only [Dhcp.Message.value, ho, hk, Dhcp.Kind.decode] at hv
      split at hv <;> simp_all [Interface.valueOfWire]
  · cases h

theorem bad_not_means {m : Message} (hb : bad ∈ m.parameters) (w : Dhcp.Message) :
    ¬ Interface.Means w m := by
  rintro ⟨ps, hw, hp⟩
  have member : bad ∈ ps := hp.mem_iff.mpr hb
  cases hm : w.msgType with
  | none => simp [Interface.ofWire, hm] at hw
  | some t =>
    have projected := congrArg (Option.map Message.parameters) hw
    have heq : Interface.parametersOfWire w = ps := by
      simpa [Interface.ofWire, hm] using projected
    rw [← heq] at member
    exact no_flag_mask w member

/-- The capacity predicate accepts a message for which no correct server
datagram exists, regardless of request or routing. -/
theorem fits_without_datagram (request : Dhcp.Message) (d : Dest) :
    Fits message 576 ∧ ¬ ∃ o, Interface.ServerDatagram request message d o := by
  refine ⟨bad_fits, ?_⟩
  rintro ⟨o, w, s, hw, _⟩
  exact bad_not_means (by simp [message]) w hw.1

private def pool : Pool := {
    network := 0xc0000200
    mask := 0xffffff00
    addresses := []
    defaultLease := .infinity
    maximumLease := .infinity }

private def config : ServerConfig := {
  addresses := [0xc0000201]
  pools := [pool]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := []
  renewalAuthority := []
  offerMilliseconds := 60000
  explicitDefaults := [bad]
  recognizesHostParameter := fun _ => false
  clientParameters := []
  classParameters := []
  subnetParameters := [] }

private theorem former_config_sound : FormerSound config := by
  have hc : configurationCode 1 = true := by decide
  simp [FormerSound, config, pool, Dhcp.durLe, bad, hc]

private def request : Received := {
  message := {
    msgType := .inform
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 1
    ciaddr := 0xc000020a
    prl := some [1] }
  interfaceAddress := 0xc0000201 }

private def payload : Dhcp.Bytes :=
  [1, 1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 192, 0, 2, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++
    Dhcp.cookie ++ [53, 1, 8, 55, 1, 1, 255]

/-- The request is a conforming UDP payload. A correct adapter cannot
avoid the bad reply by rejecting this input as malformed. -/
theorem conforming_request :
    ∃ w, Dhcp.Conforms payload w ∧ Interface.ofWire w = some request.message := by
  have accepted : (Dhcp.decode payload).map
      (fun rd => (rd.deviations, Interface.ofWire rd.msg)) =
      .ok ([], some request.message) := by decide +kernel
  cases h : Dhcp.decode payload with
  | error e => simp [h, Except.map] at accepted
  | ok rd =>
    have pair : rd.deviations = [] ∧ Interface.ofWire rd.msg = some request.message := by
      simpa [h, Except.map] using accepted
    exact ⟨rd.msg, ⟨rd, h, rfl, pair.1⟩, pair.2⟩

private def reply : Message :=
  { replyBase config request.message .ack 0xc0000201 with parameters := [bad] }

private def dest : Dest := serverDestination request.message reply

private theorem reply_fits : Fits reply 576 := by
  refine ⟨⟨[(53, 1), (54, 4), (56, 2), (1, 1)], [], []⟩, ?_⟩
  decide

private theorem reply_allowed : InformReply config request 0 reply := by
  refine ⟨0xc0000201, by decide, ?_⟩
  change Packed [bad] request.message (replyBase config request.message .ack 0xc0000201) reply
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, ⟨[bad], .refl _, by decide⟩, Or.inl rfl, reply_fits, ?_⟩
  intro other _ _ _ sub _ _
  have hl : other.parameters.length ≤ 1 := sub.length_le
  change (other.parameters.filter (fun p => ([1] : List UInt8).contains p.code)).length ≤ 1 ∧
    ((other.parameters.filter (fun p => ([1] : List UInt8).contains p.code)).length = 1 →
      other.parameters.length ≤ 1)
  exact ⟨(List.length_filter_le _ _).trans hl, fun _ => hl⟩

private theorem reply_receive (r : Entropy) :
    ServerReceive config r {} request { outputs := [.send ⟨reply, dest⟩] } := by
  apply ServerReceive.inform (pool := 0) (p := pool)
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · exact reply_allowed
  · exact (informRoute request.message reply request.directUnicastPossible dest rfl).mpr rfl

/-- The former setup predicate allowed this actual server transition,
whose reply has no conforming datagram. The current sound setup rejects
the configuration; no message or encoder rule has been weakened. -/
theorem required_reply_without_datagram (r : Entropy) :
    FormerSound config ∧ ServerTransition config r {} (.receive request) .consumed
      { outputs := [.send ⟨reply, dest⟩] } ∧
    ∀ wireRequest, ¬ ∃ o, Interface.ServerDatagram wireRequest reply dest o := by
  refine ⟨former_config_sound, ?_, ?_⟩
  · exact .receive (reply_receive r) rfl (by decide)
  · intro wireRequest
    rintro ⟨o, w, s, hw, _⟩
    exact bad_not_means (by simp [reply]) w hw.1

theorem valid_mask : (⟨1, .addr 0xffffff00⟩ : Parameter).Valid :=
  ⟨.addr, [255, 255, 255, 0], rfl, by decide⟩

theorem malformed_restored_mask_rejected (now : Nat) (committed : List Binding)
    (unavailable : List Dhcp.IPv4) (binding : Binding)
    (member : binding ∈ committed) (configured : bad ∈ binding.parameters) :
    ¬ DatabaseSound now committed unavailable := by
  intro sound
  exact bad_not_valid (sound.2.2 binding member bad configured (by decide))

#print axioms bad_fits
#print axioms former_bad_config_sound
#print axioms bad_not_valid
#print axioms bad_config_rejected
#print axioms fits_without_datagram
#print axioms required_reply_without_datagram
#print axioms conforming_request
#print axioms valid_mask
#print axioms malformed_restored_mask_rejected
#print axioms Interface.valueOfWire_toWire
#print axioms Interface.parametersOfWire_valid

end DhcpEngineSpec.Packing
