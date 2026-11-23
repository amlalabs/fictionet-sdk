import RfcAcceptance
import DhcpEngineRfc
import DhcpEngineCheck

/-! # RFC acceptance: the DHCPv4 engine

Checks every top theorem of `engines/dhcp` (`DhcpEngineRfc`) against the
RFC 2131 / 2132 / 6842 specification (`rfc/dhcp`: `DhcpProtoSpec`,
`DhcpBehavior`). Each theorem has a non-vacuous witness and a concrete
semantic mutant that breaks the RFC rule and is refuted by the theorem. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck

/-! ## 1. Wire decoding, option validation, and address usability -/

#rfc_acceptance DhcpEngineRfc.received_new_rfc
  (witness := ⟨Slice U8, sliceAsRef, DhcpRfcCheck.discoverWire, DhcpRfcCheck.discoverWire, rfl, trivial⟩)
  (mutant Received.new := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ :=
      h (Slice U8) sliceAsRef DhcpRfcCheck.discoverWire DhcpRfcCheck.discoverWire rfl
    rw [Result.ok.injEq] at hr
    subst hr
    rw [DhcpRfcCheck.discover_bytes] at hv
    obtain ⟨rd, hd, hdev, -⟩ := DhcpRfcCheck.discover_read
    rcases hv with ⟨e, he⟩ | ⟨rd', hd', hop⟩
    · rw [hd] at he; cases he
    · rw [hd, Except.ok.injEq] at hd'; subst hd'
      rw [hdev] at hop; cases hop)
  (pin := 432389844097020133)

#rfc_acceptance DhcpEngineRfc.values_valid_rfc
  (witness := ⟨1#u8, sl [255#u8, 255#u8, 255#u8, 0#u8], by decide, trivial⟩)
  (mutant values.valid := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h 1#u8 (sl [255#u8, 255#u8, 255#u8, 0#u8]) (by decide)
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 13061290907396346071)

#rfc_acceptance DhcpEngineRfc.host_address_rfc
  (witness := ⟨clientIp, trivial⟩)
  (mutant host_address := fun _ => ok false)
  (refutes := by
    intro h
    have hv := h clientIp
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 683497928774084890)

#rfc_acceptance DhcpEngineRfc.usable_address_rfc
  (witness := ⟨clientIp, some subnetMask24, trivial⟩)
  (mutant usable := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h clientIp (some subnetMask24)
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 1521106186624153867)

/-! ## 2. Outgoing client messages (`Client.message`) -/

#rfc_acceptance DhcpEngineRfc.client_message_must_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone (sampleClient .Init) .Discover
    exact ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone, sampleClient .Init, .Discover,
      sampleAckMsg, send, by decide, (fun _ _ _ h => by cases h), hsend, trivial⟩)
  (mutant Client.message := fun _ _ _ _ => ok
    { kind := .Request, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := 0#u32,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := 0#u32, destination := BROADCAST,
      link_broadcast := true })
  (refutes := by
    intro h
    have hv := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone (sampleClient .Init) .Discover
      sampleAckMsg _ (by decide) (fun _ _ _ hc => by cases hc) rfl
    have hmt : Dhcp.Message.msgType _ = some Dhcp.MessageType.discover := hv.2.2.2.2.2.2.2.2.2.2.1
    revert hmt
    decide +kernel)
  (pin := 7351052569629162299)

#rfc_acceptance DhcpEngineRfc.client_message_dest_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone (sampleClient .Init) .Discover
    exact ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone, sampleClient .Init, .Discover,
      sampleAckMsg, send, (fun _ ha => by cases ha),
      (fun _ _ h => by rcases h with h | h <;> cases h), hsend, trivial⟩)
  (mutant Client.message := fun _ _ _ _ => ok
    { kind := .Discover, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := 0#u32,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := 1#u32, destination := 0#u32,
      link_broadcast := false })
  (refutes := by
    intro h
    have hv := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone (sampleClient .Init) .Discover
      sampleAckMsg _ (fun _ ha => by cases ha) (fun _ _ hc => by rcases hc with hc | hc <;> cases hc) rfl
    have hsrc := hv.2.2.2
    revert hsrc
    decide)
  (pin := 3294433073360328225)

#rfc_acceptance DhcpEngineRfc.client_message_should_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone (sampleClient .Init) .Discover
    exact ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone, sampleClient .Init, .Discover,
      sampleAckMsg, send, (fun _ h => by cases h), hsend, trivial⟩)
  (mutant Client.message := fun _ _ _ _ => ok
    { kind := .Discover, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := 0#u32,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := 0#u32, destination := BROADCAST,
      link_broadcast := true })
  (refutes := by
    intro h
    have hv := (h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone (sampleClient .Init) .Discover
      sampleAckMsg _ (fun _ hc => by cases hc) rfl).1
    have h57 := hv.2.2.1 (Or.inl rfl)
    revert h57
    decide)
  (pin := 10110480268930615683)

/-! ## 3. Lease timing, fuzzing, backoff, and restart delays -/

#rfc_acceptance DhcpEngineRfc.client_times_rfc
  (witness := ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone, sampleClient .Requesting,
    clientIp, sampleFacts, sampleAckMsg, by decide, rfl, sampleFacts_match, trivial⟩)
  (mutant Client.times := fun _ _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone
      (sampleClient .Requesting) clientIp sampleFacts sampleAckMsg (by decide) rfl sampleFacts_match
    rw [Result.ok.injEq] at hr
    subst hr
    apply hv
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    unfold Dhcp.ServerTimesMust
    rw [sampleAck_d51, sampleAck_d58, sampleAck_d59]
    exact Or.inl ⟨rfl, rfl⟩)
  (pin := 16873259472427753787)

#rfc_acceptance DhcpEngineRfc.client_fuzz_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    sampleClient .Requesting, (), clientIp, sampleFacts, sampleTimes, 1000, sampleAckMsg,
    (fun _ => ⟨0#u64, rfl⟩), sampleFacts_match, sampleAck_leaseFrom, sampleAck_leaseShould0, trivial⟩)
  (mutant Client.fuzz := fun _ _ _ _ _ _ _ => ok
    { server := serverIp, t1 := some 5000000#u64, t2 := some 3151000#u64, expires := some 3601000#u64 })
  (refutes := by
    intro h
    obtain ⟨fuzzed, hfz, -, hok, -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Requesting) () clientIp sampleFacts sampleTimes 1000 sampleAckMsg
      (fun _ => ⟨0#u64, rfl⟩) sampleFacts_match sampleAck_leaseFrom sampleAck_leaseShould0
    rw [Result.ok.injEq] at hfz
    subst hfz
    unfold Dhcp.LeaseTimesOk at hok
    revert hok
    decide)
  (pin := 11227002171357077090)

#rfc_acceptance DhcpEngineRfc.client_backoff_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    sampleClient .Selecting, (), by decide, by decide, ⟨0#u64, rfl⟩, trivial⟩)
  (mutant Client.schedule_retry := fun _ _ _ self _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨self', t, hr, hnext, hbo⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Selecting) () (by decide) (by decide) ⟨0#u64, rfl⟩
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.BackoffShould at hbo
    simp [sampleClient] at hbo)
  (pin := 10016175354491950842)

#rfc_acceptance DhcpEngineRfc.client_renewal_wait_rfc
  (witness := ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone, sampleClient .Renewing,
    3151000#u64, by rw [U64.max_eq]; decide, trivial⟩)
  (mutant Client.schedule_renewal := fun _ _ self _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨self', t, hr, hnext, hrw⟩ := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone
      (sampleClient .Renewing) 3151000#u64 (by rw [U64.max_eq]; decide)
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.RenewWaitShould at hrw
    simp [sampleClient] at hrw)
  (pin := 1051955382917913448)

#rfc_acceptance DhcpEngineRfc.client_restart_delay_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    sampleClient .Init, (), by rw [U64.max_eq]; decide, by rw [U64.max_eq]; decide,
    ⟨0#u64, rfl⟩, trivial⟩)
  (mutant Client.restart := fun _ _ _ self _ _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨⟨self0, t0, hr, hnext, hsd⟩, -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef
      sliceClone zeroEntropy (sampleClient .Init) () (by rw [U64.max_eq]; decide)
      (by rw [U64.max_eq]; decide) ⟨0#u64, rfl⟩
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.StartDelayShould at hsd
    simp [sampleClient] at hsd)
  (pin := 14765043956804708162)

/-! ## 4. Client state-machine transitions -/

#rfc_acceptance DhcpEngineRfc.client_tick_expire_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), 3600000#u64,
    sampleLease, 3601000#u64, [], emptyQueue_holds _, by decide, rfl, rfl,
    by decide, by decide, by decide, by decide, 0#u64, rfl,
    sampleClientState .bound (some sampleSpecLease), Or.inl rfl, rfl, trivial⟩)
  (mutant Client.tick := fun _ _ _ self _ _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', q', htick, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () 3600000#u64
      sampleLease 3601000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl
      (by decide) (by decide) (by decide) (by decide) 0#u64 rfl
      (sampleClientState .bound (some sampleSpecLease)) (Or.inl rfl) rfl
    rw [Result.ok.injEq, Prod.mk.injEq] at htick
    obtain ⟨-, rfl⟩ := htick
    cases hp')
  (pin := 5910259507582877987)

#rfc_acceptance DhcpEngineRfc.client_fire_renew_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease }, (),
    sampleLease, 1801000#u64, [], emptyQueue_holds _, by decide, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, rfl, by decide,
    (fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    0#u32, rfl, sampleClientState .bound (some sampleSpecLease), rfl, rfl, sampleReqMsg, trivial⟩)
  (mutant Client.fire := fun _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, hfire, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease } ()
      sampleLease 1801000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) rfl (by decide)
      (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
      0#u32 rfl (sampleClientState .bound (some sampleSpecLease)) rfl rfl sampleReqMsg
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    cases hp')
  (pin := 7758468734392200725)

#rfc_acceptance DhcpEngineRfc.client_fire_rebind_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease }, (),
    sampleLease, 3151000#u64, [], emptyQueue_holds _, by decide, rfl, rfl, rfl,
    by decide, by decide, by decide, rfl, by decide,
    (fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    0#u32, rfl, sampleClientState .renewing (some sampleSpecLease), rfl, rfl, sampleReqMsg, trivial⟩)
  (mutant Client.fire := fun _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, hfire, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease } ()
      sampleLease 3151000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl rfl
      (by decide) (by decide) (by decide) rfl (by decide)
      (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
      0#u32 rfl (sampleClientState .renewing (some sampleSpecLease)) rfl rfl sampleReqMsg
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    cases hp')
  (pin := 1446210429190029716)

#rfc_acceptance DhcpEngineRfc.client_input_nak_rfc
  (witness := by
    obtain ⟨m, hm, hkind, hxid⟩ := nak_decoded
    refine ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
      sampleClient .Requesting, (), { payload := nakWire, reading := m }, nakWire, [],
      emptyQueue_holds _, by decide, rfl, hm, nakWire_len, Or.inl rfl, hkind, hxid,
      by decide, by decide, 0#u64, rfl, sampleClientState .requesting, rfl, rfl, rfl, rfl, ?_, trivial⟩
    intro rd hrd
    rw [nakWire_bytes] at hrd
    obtain ⟨rd0, hd0, -, hop, -, hx, hht, hhw, hcid⟩ := nak_read
    rw [hd0, Except.ok.injEq] at hrd
    subst hrd
    exact ⟨hop, hx, by simp [sampleClientState, hht, hhw, hcid]⟩)
  (mutant Client.input := fun _ _ _ self _ _ => ok self)
  (refutes := by
    intro h
    obtain ⟨m, hm, hkind, hxid⟩ := nak_decoded
    obtain ⟨rd, self', t, -, hin, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Requesting) () { payload := nakWire, reading := m } nakWire []
      (emptyQueue_holds _) (by decide) rfl hm nakWire_len (Or.inl rfl) hkind hxid
      (by decide) (by decide) 0#u64 rfl (sampleClientState .requesting) rfl rfl rfl rfl
      (fun rd hrd => by
        rw [nakWire_bytes] at hrd
        obtain ⟨rd0, hd0, -, hop, -, hx, hht, hhw, hcid⟩ := nak_read
        rw [hd0, Except.ok.injEq] at hrd; subst hrd
        exact ⟨hop, hx, by simp [sampleClientState, hht, hhw, hcid]⟩)
    rw [Result.ok.injEq] at hin
    subst hin
    cases hp')
  (pin := 113846746783747241)

#rfc_acceptance DhcpEngineRfc.client_probe_clear_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), sampleLease, [],
    (fun _ => rfl), emptyQueue_holds _, by decide, by decide, by decide, by decide, by decide,
    rfl, by decide, by decide, by decide,
    sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg,
    Or.inl rfl, sampleAck_matches, by decide +kernel, sampleAck_leaseOf,
    (fun h => by cases h), trivial⟩)
  (mutant Client.probe := fun _ _ _ self _ _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, hpr, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      (fun _ => rfl) (emptyQueue_holds _) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (by decide) (by decide)
      (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (fun hc => by cases hc)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 6019466547756987281)

#rfc_acceptance DhcpEngineRfc.client_probe_in_use_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), sampleLease, [],
    emptyQueue_holds _, by decide, by decide, by decide, by decide, by decide,
    rfl, 0#u64, rfl, sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg, sampleReqMsg,
    Or.inl rfl, sampleAck_matches, by decide +kernel, sampleAck_leaseOf,
    by decide +kernel, trivial⟩)
  (mutant Client.probe := fun _ _ _ self _ _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, hpr, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      (emptyQueue_holds _) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl 0#u64 rfl (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg sampleReqMsg
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (by decide +kernel)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 7903315843462992852)

#rfc_acceptance DhcpEngineRfc.client_command_release_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), sampleLease, [],
    emptyQueue_holds _, by decide, by decide, by decide, by decide, by decide,
    rfl, sampleClientState .bound (some sampleSpecLease), Or.inl rfl, rfl, sampleReqMsg, trivial⟩)
  (mutant Client.command := fun _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, hcmd, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () sampleLease []
      (emptyQueue_holds _) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (sampleClientState .bound (some sampleSpecLease)) (Or.inl rfl) rfl sampleReqMsg
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 3935751141026917362)

#rfc_acceptance DhcpEngineRfc.client_command_inform_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    sampleClient .Stopped, (), clientIp, [], emptyQueue_holds _, by decide, by decide,
    by decide, by decide, by decide, rfl, rfl, rfl, by decide +kernel, 0#u32, rfl,
    (fun _ _ => ⟨0#u64, rfl⟩), sampleClientState .init, Dhcp.limitedBroadcast, sampleReqMsg, trivial⟩)
  (mutant Client.command := fun _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, hcmd, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Stopped) () clientIp [] (emptyQueue_holds _) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) 0#u32 rfl
      (fun _ _ => ⟨0#u64, rfl⟩) (sampleClientState .init) Dhcp.limitedBroadcast sampleReqMsg
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 13174864018409214181)

/-! ## 5. Server engine paths -/

#rfc_acceptance DhcpEngineRfc.server_reply_dest_rfc
  (witness := ⟨fun _ _ => true, sampleServerRequest, sampleServerReply .Nak, .Possible,
    sampleReqMsg, sampleReqMsg, .nak sampleReqMsg, rfl, ⟨(fun hc => by cases hc), rfl⟩,
    rfl, rfl, rfl, by decide +kernel, rfl, (fun hc => by cases hc), trivial⟩)
  (mutant server.reply.reply_destination := fun _ reply _ => ok
    { src_ip := reply.server_id, dst_ip := 0#u32, dst_port := 68#u16,
      link_broadcast := false, link_dst := none })
  (refutes := by
    intro h
    obtain ⟨d, hd, -, hok⟩ := h (fun _ _ => true) sampleServerRequest (sampleServerReply .Nak)
      .Possible sampleReqMsg sampleReqMsg (.nak sampleReqMsg) rfl ⟨(fun hc => by cases hc), rfl⟩
      rfl rfl rfl (by decide +kernel) rfl (fun hc => by cases hc)
    rw [Result.ok.injEq] at hd
    subst hd
    simp only [Dhcp.ReplyDestOk, Dhcp.ServerSend.req, sampleReqMsg, ne_eq] at hok
    have hdst := hok.1
    revert hdst
    decide)
  (pin := 13568645474242734139)

#rfc_acceptance DhcpEngineRfc.server_reply_base_nak_rfc
  (witness := ⟨fun a => a = UInt32.ofNat serverIp.val, sampleServerConfig,
    sampleServerRequest serverIp false, serverIp, { sampleReqMsg with giaddr := UInt32.ofNat serverIp.val },
    rfl, by decide +kernel, rfl, by decide +kernel, rfl, rfl, rfl, rfl, trivial⟩)
  (mutant server.reply.reply_base := fun _ _ _ _ => ok (sampleServerReply .Nak))
  (refutes := by
    intro h
    obtain ⟨r, hr, hmust⟩ := h (fun a => a = UInt32.ofNat serverIp.val) sampleServerConfig
      (sampleServerRequest serverIp false) serverIp
      { sampleReqMsg with giaddr := UInt32.ofNat serverIp.val }
      rfl (by decide +kernel) rfl (by decide +kernel) rfl rfl rfl rfl
    rw [Result.ok.injEq] at hr
    subst hr
    have hbc := hmust.2.2.2.2.2.2.2.2.2.2.1
    revert hbc
    decide +kernel)
  (pin := 10242505916560335129)

#rfc_acceptance DhcpEngineRfc.server_on_subnet_rfc
  (witness := ⟨sampleSpecServerConfig, samplePool, clientIp, (fun _ => rfl), trivial⟩)
  (mutant server.receive.on_subnet := fun _ _ => ok false)
  (refutes := by
    intro h
    have hiff := h sampleSpecServerConfig samplePool clientIp (fun _ => rfl)
    have htrue : sampleSpecServerConfig.onSubnet (UInt32.ofNat samplePool.network.val)
        (UInt32.ofNat clientIp.val) := by
      unfold Dhcp.ServerConfig.onSubnet
      decide
    have hok := hiff.mpr htrue
    rw [Result.ok.injEq] at hok
    cases hok)
  (pin := 17981177729265297818)

#rfc_acceptance DhcpEngineRfc.server_timers_rfc
  (witness := ⟨Duration.Seconds 3600#u32, none, none, 0#u32, (fun h => by cases h), trivial⟩)
  (mutant server.receive.server_timers := fun _ _ _ _ => ok (some (.Seconds 5000#u32), some (.Seconds 3000#u32)))
  (refutes := by
    intro h
    obtain ⟨r1, r2, ht, hmust⟩ := h (Duration.Seconds 3600#u32) none none 0#u32 (fun hc => by cases hc)
    rw [Result.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    let m : Dhcp.Message :=
      { sampleAckMsg with
        opts := fun c =>
          match c.toNat with
          | 51 => some [0, 0, 14, 16]
          | 58 => some [0, 0, 19, 136]
          | 59 => some [0, 0, 11, 184]
          | _ => none }
    have h51 : m.durationOpt 51 = some (.seconds 3600) := by decide +kernel
    have h58 : m.durationOpt 58 = some (.seconds 5000) := by decide +kernel
    have h59 : m.durationOpt 59 = some (.seconds 3000) := by decide +kernel
    have hm := hmust m h51 h58 h59
    unfold Dhcp.ServerTimesMust at hm
    rw [h51, h58, h59] at hm
    rcases hm with ⟨h1, _⟩ | ⟨hinf, _⟩
    · revert h1; decide
    · cases hinf)
  (pin := 791616879023693286)

#rfc_acceptance DhcpEngineRfc.server_tick_rfc
  (witness := ⟨Slice U8, 8#usize, sampleServer, 100#u64, (fun _ => .hw 1 sampleHwBytes),
    by decide, by decide, trivial⟩)
  (mutant server.Server.tick := fun self _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', ht, hrec⟩ := h (Slice U8) 8#usize sampleServer 100#u64
      (fun _ => .hw 1 sampleHwBytes) (by decide) (by decide)
    rw [Result.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    have hoffers : sampleServer.offers.val = [sampleHeldOffer] := rfl
    let view : Dhcp.IPv4 → Option Dhcp.ClientKey := fun a =>
      (sampleServer.offers.val.find? (fun o => decide (UInt32.ofNat o.address.val = a))).map
        (fun _ => .hw 1 sampleHwBytes)
    have hnone := hrec (sampleSpecServerDb view) rfl (UInt32.ofNat clientIp.val) (by
      intro o ho _
      rw [hoffers] at ho
      have : o = sampleHeldOffer := by simpa using ho
      subst this
      decide)
    change view (UInt32.ofNat clientIp.val) = none at hnone
    have hsome : view (UInt32.ofNat clientIp.val) = some (.hw 1 sampleHwBytes) := by
      simp [view, hoffers, sampleHeldOffer]
    rw [hsome] at hnone
    cases hnone)
  (pin := 17916873172313908241)

/-! ## RFC coverage across `DhcpProtoSpec` and `DhcpBehavior` -/

#rfc_coverage (spec := DhcpProtoSpec, DhcpBehavior)
  Dhcp.decode => DhcpEngineRfc.received_new_rfc
  Dhcp.OverloadIs => DhcpEngineRfc.received_new_rfc
  Dhcp.Kind.decode => DhcpEngineRfc.values_valid_rfc
  Dhcp.Kind.lengthOk => DhcpEngineRfc.values_valid_rfc
  Dhcp.ClientSendMust => DhcpEngineRfc.client_message_must_rfc
  Dhcp.ClientDestOk => DhcpEngineRfc.client_message_dest_rfc
  Dhcp.ClientSendShould => DhcpEngineRfc.client_message_should_rfc
  Dhcp.VendorClassShould => DhcpEngineRfc.client_message_should_rfc
  Dhcp.ReplyDestOk => DhcpEngineRfc.server_reply_dest_rfc
  Dhcp.ServerSendMust => DhcpEngineRfc.server_reply_base_nak_rfc
  Dhcp.ServerTimesMust => DhcpEngineRfc.server_timers_rfc
  Dhcp.LeaseFrom => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesOk => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesShould => DhcpEngineRfc.client_fuzz_rfc
  Dhcp.BackoffShould => DhcpEngineRfc.client_backoff_rfc
  Dhcp.RenewWaitShould => DhcpEngineRfc.client_renewal_wait_rfc
  Dhcp.StartDelayShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.DeclineRestartShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.ClientStep => DhcpEngineRfc.client_tick_expire_rfc
  Dhcp.ClientExpiryMust => DhcpEngineRfc.client_tick_expire_rfc
  Dhcp.ClientTimersMust => DhcpEngineRfc.client_fire_renew_rfc
  Dhcp.ClientAnnounceShould => DhcpEngineRfc.client_probe_clear_rfc
  Dhcp.ServerConfig.onSubnet => DhcpEngineRfc.server_on_subnet_rfc
  Dhcp.OfferReclaimShould => DhcpEngineRfc.server_tick_rfc
