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

theorem bad_config_sound {c : ServerConfig} (h : c.Sound) :
    ({ c with explicitDefaults := [bad] } : ServerConfig).Sound := by
  rcases h with ⟨hc, ht, ha, hp, hl, hd, hi, hr, he, _, offers⟩
  exact ⟨hc, ht, ha, hp, hl, hd, hi, hr, he, by
    change ∀ p ∈ [bad], configurationCode p.code = true
    decide, offers⟩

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

private theorem config_sound : config.Sound := by
  have hc : configurationCode 1 = true := by decide
  simp [ServerConfig.Sound, config, pool, Dhcp.durLe, bad, hc]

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
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, .refl _, Or.inl rfl, reply_fits, ?_⟩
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

/-- An actual enabled server run under a sound configuration produces a
reply that no conforming wire message can mean. The ordinary INFORM
requests a subnet mask; the configured parameter has the wrong value kind. -/
theorem required_reply_without_datagram (r : Entropy) :
    ServerRun config r 0 [] [] [.receive request] [.consumed]
      { outputs := [.send ⟨reply, dest⟩] } ∧
    ∀ wireRequest, ¬ ∃ o, Interface.ServerDatagram wireRequest reply dest o := by
  refine ⟨?_, ?_⟩
  · exact .append (.nil config_sound (by simp [DatabaseSound]))
      (.receive (reply_receive r) rfl (by decide))
  · intro wireRequest
    rintro ⟨o, w, s, hw, _⟩
    exact bad_not_means (by simp [reply]) w hw.1

#print axioms bad_fits
#print axioms bad_config_sound
#print axioms fits_without_datagram
#print axioms required_reply_without_datagram
#print axioms conforming_request

end DhcpEngineSpec.Packing
