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

#rfc_acceptance DhcpEngineRfc.client_random_must_rfc
  (witness := ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone,
    sampleClient .Selecting, by decide, by decide, rfl, trivial⟩)
  (mutant Client.schedule_retry := fun _ _ _ self _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨pol, xidOf, hsched, _, hrand⟩ := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone
      (sampleClient .Selecting) (by decide) (by decide) rfl
    obtain ⟨s', t, hs', ht, hdiff⟩ := hsched 0 0
    rw [Result.ok.injEq] at hs'
    subst hs'
    rw [Option.some.injEq] at ht
    subst ht
    dsimp only at hdiff
    have hpol0 : pol 0 0 = 0 := by omega
    rcases hrand.1 with ⟨cap, base, num, den, jMax, _, hcap, _, _, _, hjlt, hbounds, _, _, _⟩
    have h0 := (hbounds 0 0).1
    have hmean0 : min (base * num ^ 0 / den ^ 0) (cap.getD (base * num ^ 0 / den ^ 0)) = base := by
      simp only [Nat.pow_zero, Nat.mul_one, Nat.div_one]
      cases cap with
      | none => simp
      | some c =>
        simp only [Option.getD_some]
        have h2 := hcap c rfl
        exact Nat.min_eq_left (by omega)
    dsimp only at h0
    rw [hmean0, hpol0] at h0
    omega)
  (pin := 11834387105002621643)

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

#rfc_acceptance DhcpEngineRfc.client_expiry_must_rfc
  (witness := ⟨Slice U8, 4#usize, 8#usize, sliceAsRef, sliceClone,
    { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease },
    sampleClientState .bound (some sampleSpecLease), sampleAckMsg, Timer.Expire,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩,
    DhcpEngineClient.timer_expire_priority sliceAsRef sliceClone
      { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease }
      sampleLease 3601000#u64 rfl rfl (by decide), trivial⟩)
  (mutant Client.timer := fun _ _ _ => ok (some Timer.Renew))
  (refutes := by
    intro h
    have hexp := h (Slice U8) 4#usize 8#usize sliceAsRef sliceClone
      { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease }
      (sampleClientState .bound (some sampleSpecLease)) sampleAckMsg Timer.Renew
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩ rfl
    have hcontra := hexp sampleSpecLease 3601000 rfl rfl rfl (by decide)
    cases hcontra)
  (pin := 12791900097823822363)

#rfc_acceptance DhcpEngineRfc.client_tick_expire_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), 3600000#u64,
    sampleLease, 3601000#u64, [], emptyQueue_holds _, by decide, rfl, rfl,
    by decide, by decide, by decide, by decide, 0#u64, rfl,
    sampleClientState .bound (some sampleSpecLease),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, Or.inl rfl, trivial⟩)
  (mutant Client.tick := fun _ _ _ self _ _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, htick, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () 3600000#u64
      sampleLease 3601000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl
      (by decide) (by decide) (by decide) (by decide) 0#u64 rfl
      (sampleClientState .bound (some sampleSpecLease))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩ (Or.inl rfl)
    rw [Result.ok.injEq, Prod.mk.injEq] at htick
    obtain ⟨-, rfl⟩ := htick
    cases hp')
  (pin := 15500179804525610080)

#rfc_acceptance DhcpEngineRfc.client_fire_renew_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease }, (),
    sampleLease, 1801000#u64, [], emptyQueue_holds _, by decide, rfl, rfl, rfl,
    by decide, (fun _ ha => by cases ha), (by decide +kernel),
    by decide, by decide, by decide, by decide, rfl, by decide,
    (fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    0#u32, rfl, sampleClientState .bound (some sampleSpecLease),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, trivial⟩)
  (mutant Client.fire := fun _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, s', hfire, href', -, -, -, -, -, -, htimers, -⟩ :=
      h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
        zeroEntropy { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease } ()
        sampleLease 1801000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl rfl
        (by decide) (fun _ ha => by cases ha) (by decide +kernel)
        (by decide) (by decide) (by decide) (by decide) rfl (by decide)
        (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
        0#u32 rfl (sampleClientState .bound (some sampleSpecLease))
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    exact htimers.1 sampleSpecLease 1801000 rfl rfl (by decide) rfl (by decide) href'.1)
  (pin := 12374104998004331865)

#rfc_acceptance DhcpEngineRfc.client_fire_rebind_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease }, (),
    sampleLease, 3151000#u64, [], emptyQueue_holds _, by decide, rfl, rfl, rfl,
    by decide, (fun _ ha => by cases ha),
    by decide, by decide, by decide, rfl, by decide,
    (fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    0#u32, rfl, sampleClientState .renewing (some sampleSpecLease),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, trivial⟩)
  (mutant Client.fire := fun _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, s', hfire, href', -, -, -, -, -, -, htimers, -⟩ :=
      h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
        zeroEntropy { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease } ()
        sampleLease 3151000#u64 [] (emptyQueue_holds _) (by decide) rfl rfl rfl
        (by decide) (fun _ ha => by cases ha)
        (by decide) (by decide) (by decide) rfl (by decide)
        (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
        0#u32 rfl (sampleClientState .renewing (some sampleSpecLease))
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    exact htimers.2 sampleSpecLease 3151000 rfl rfl (by decide) rfl (by decide) href'.1)
  (pin := 7690571771633593562)

#rfc_acceptance DhcpEngineRfc.client_input_nak_rfc
  (witness := by
    obtain ⟨m, hm, hkind, hxid⟩ := nak_decoded
    refine ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
      sampleClient .Requesting, (), { payload := nakWire, reading := m }, nakWire, [],
      emptyQueue_holds _, by decide, rfl, hm, nakWire_len, Or.inl rfl, hkind, hxid,
      by decide, by decide, 0#u64, rfl, sampleClientState .requesting,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, ?_, trivial⟩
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
    obtain ⟨rd, self', t, s', -, hin, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Requesting) () { payload := nakWire, reading := m } nakWire []
      (emptyQueue_holds _) (by decide) rfl hm nakWire_len (Or.inl rfl) hkind hxid
      (by decide) (by decide) 0#u64 rfl (sampleClientState .requesting)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
      (fun rd hrd => by
        rw [nakWire_bytes] at hrd
        obtain ⟨rd0, hd0, -, hop, -, hx, hht, hhw, hcid⟩ := nak_read
        rw [hd0, Except.ok.injEq] at hrd; subst hrd
        exact ⟨hop, hx, by simp [sampleClientState, hht, hhw, hcid]⟩)
    rw [Result.ok.injEq] at hin
    subst hin
    cases hp')
  (pin := 3232670622089133238)

#rfc_acceptance DhcpEngineRfc.client_probe_clear_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), sampleLease, [],
    (fun _ => rfl), emptyQueue_holds _, by decide, by decide, by decide, by decide, by decide,
    rfl, by decide, by decide, by decide,
    sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩,
    Or.inl rfl, sampleAck_matches, by decide +kernel, sampleAck_leaseOf,
    (fun h => by cases h), trivial⟩)
  (mutant Client.probe := fun _ _ _ self _ _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, hpr, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      (fun _ => rfl) (emptyQueue_holds _) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (by decide) (by decide)
      (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (fun hc => by cases hc)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 5323627057485619968)

#rfc_acceptance DhcpEngineRfc.client_probe_in_use_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), sampleLease, [],
    emptyQueue_holds _, by decide, by decide, by decide, (fun _ ha => by cases ha),
    by decide, by decide, by decide,
    rfl, 0#u64, rfl, sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩,
    Or.inl rfl, sampleAck_matches, by decide +kernel, sampleAck_leaseOf,
    by decide +kernel, trivial⟩)
  (mutant Client.probe := fun _ _ _ self _ _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, -, hpr, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      (emptyQueue_holds _) (by decide) (by decide) (by decide) (fun _ ha => by cases ha)
      (by decide) (by decide) (by decide)
      rfl 0#u64 rfl (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (by decide +kernel)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 10847676727144551588)

#rfc_acceptance DhcpEngineRfc.client_command_release_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), sampleLease, [],
    emptyQueue_holds _, by decide, by decide, by decide, (fun _ ha => by cases ha),
    (by decide +kernel), by decide, by decide, by decide,
    rfl, sampleClientState .bound (some sampleSpecLease),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, Or.inl rfl, trivial⟩)
  (mutant Client.command := fun _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, hcmd, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () sampleLease []
      (emptyQueue_holds _) (by decide) (by decide) (by decide) (fun _ ha => by cases ha)
      (by decide +kernel) (by decide) (by decide) (by decide)
      rfl (sampleClientState .bound (some sampleSpecLease))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩ (Or.inl rfl)
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 6514183684568775522)

#rfc_acceptance DhcpEngineRfc.client_command_inform_rfc
  (witness := ⟨Slice U8, Unit, 4#usize, 8#usize, sliceAsRef, sliceClone, zeroEntropy,
    sampleClient .Stopped, (), clientIp, [], emptyQueue_holds _, by decide, by decide,
    by decide, (fun _ ha => by cases ha),
    by decide, by decide, by decide, rfl, rfl, rfl, by decide +kernel, 0#u32, rfl,
    (fun _ _ => ⟨0#u64, rfl⟩), sampleClientState .init,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩, trivial⟩)
  (mutant Client.command := fun _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, -, -, hcmd, -, hp', -⟩ := h (Slice U8) Unit 4#usize 8#usize sliceAsRef sliceClone
      zeroEntropy (sampleClient .Stopped) () clientIp [] (emptyQueue_holds _) (by decide) (by decide)
      (by decide) (fun _ ha => by cases ha)
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) 0#u32 rfl
      (fun _ _ => ⟨0#u64, rfl⟩) (sampleClientState .init)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hc => by cases hc⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 17779345809738630250)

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

#rfc_acceptance DhcpEngineRfc.server_reply_base_rfc
  (witness := ⟨fun a => a = UInt32.ofNat serverIp.val, sampleServerConfig,
    sampleServerRequest serverIp false, serverIp,
    .nak { sampleReqMsg with giaddr := UInt32.ofNat serverIp.val },
    clientIp, Duration.Seconds 3600#u32,
    rfl, by decide +kernel, trivial, rfl, by decide +kernel, by decide +kernel,
    rfl, rfl, rfl, rfl, rfl, trivial⟩)
  (mutant server.reply.reply_base := fun _ _ _ _ => ok
    { sampleServerReply .Nak with
      broadcast := true, giaddr := serverIp, lease_time := some (Duration.Seconds 3600#u32) })
  (refutes := by
    intro h
    obtain ⟨r, hr, hmust⟩ := h (fun a => a = UInt32.ofNat serverIp.val) sampleServerConfig
      (sampleServerRequest serverIp false) serverIp
      (.nak { sampleReqMsg with giaddr := UInt32.ofNat serverIp.val })
      clientIp (Duration.Seconds 3600#u32)
      rfl (by decide +kernel) trivial rfl (by decide +kernel) (by decide +kernel)
      rfl rfl rfl rfl rfl
    rw [Result.ok.injEq] at hr
    subst hr
    have hopt51 := hmust.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 51
    simp [Dhcp.serverOptionRule, Dhcp.Req.mustHold, Dhcp.Message.has] at hopt51)
  (pin := 2440241067628516)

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
  (pin := 1449409159370272174)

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
  (witness := ⟨Slice U8, 8#usize, fun a => a = UInt32.ofNat serverIp.val,
    sampleSpecServerConfig, UInt32.ofNat network24.val, sampleServer, 100#u64,
    by decide, by decide,
    (fun o1 h1 o2 h2 _ => by
      have h1' : o1 = sampleHeldOffer := by
        simpa [sampleServer, alloc.vec.Vec.val, Slice.from_val] using h1
      have h2' : o2 = sampleHeldOffer := by
        simpa [sampleServer, alloc.vec.Vec.val, Slice.from_val] using h2
      rw [h1', h2']),
    trivial⟩)
  (mutant server.Server.tick := fun self _ => ok (.Consumed, { self with now := 1100#u64 }))
  (refutes := by
    intro h
    obtain ⟨self', ht, -, -, -, hrec⟩ := h (Slice U8) 8#usize
      (fun a => a = UInt32.ofNat serverIp.val) sampleSpecServerConfig (UInt32.ofNat network24.val)
      sampleServer 100#u64 (by decide) (by decide)
      (fun o1 h1 o2 h2 _ => by
        have h1' : o1 = sampleHeldOffer := by
          simpa [sampleServer, alloc.vec.Vec.val, Slice.from_val] using h1
        have h2' : o2 = sampleHeldOffer := by
          simpa [sampleServer, alloc.vec.Vec.val, Slice.from_val] using h2
        rw [h1', h2'])
    rw [Result.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    have hnone := hrec (UInt32.ofNat clientIp.val) (by
      intro o ho _
      have : o = sampleHeldOffer := by
        simpa [sampleServer, alloc.vec.Vec.val, Slice.from_val] using ho
      subst this
      decide)
    simp [sampleServer, sampleHeldOffer, alloc.vec.Vec.val, Slice.from_val] at hnone)
  (pin := 9010349886282822669)

#rfc_acceptance DhcpEngineRfc.server_available_rfc
  (witness := ⟨Slice U8, 8#usize, UInt32.ofNat network24.val, sampleServerEmpty,
    sampleServerKey, clientIp, sampleServerEmpty_available, trivial⟩)
  (mutant server.receive.Server.available := fun _ _ _ => ok true)
  (refutes := by
    intro h
    have hmg := h (Slice U8) 8#usize (UInt32.ofNat network24.val)
      sampleServerUnavailable sampleServerKey clientIp rfl
    exact hmg.1 ⟨clientIp, by simp [sampleServerUnavailable, alloc.vec.Vec.val, Slice.from_val], rfl⟩)
  (pin := 5431692548127310025)

#rfc_acceptance DhcpEngineRfc.server_offer_duration_rfc
  (witness := ⟨Slice U8, 8#usize, sampleSpecServerConfig, UInt32.ofNat serverIp.val,
    sampleReqMsg, sampleServer, 0#usize, sampleServerKey, none, samplePool,
    by decide, rfl, rfl, rfl,
    (by
      unfold Dhcp.Message.key
      simp [sampleReqMsg, sampleAckMsg, sampleServerKey, Dhcp.Message.hwAddr, sampleHw,
        sampleHwBytes, vecU8, sl, alloc.vec.Vec.val, Slice.from_val]),
    rfl, trivial⟩)
  (mutant server.receive.Server.offer_duration := fun _ _ _ _ => ok (Duration.Seconds 99999#u32))
  (refutes := by
    intro h
    obtain ⟨d, hd, hmust⟩ := h (Slice U8) 8#usize sampleSpecServerConfig (UInt32.ofNat serverIp.val)
      sampleReqMsg sampleServer 0#usize sampleServerKey none samplePool
      (by decide) rfl rfl rfl
      (by
        unfold Dhcp.Message.key
        simp [sampleReqMsg, sampleAckMsg, sampleServerKey, Dhcp.Message.hwAddr, sampleHw,
          sampleHwBytes, vecU8, sl, alloc.vec.Vec.val, Slice.from_val])
      rfl
    rw [Result.ok.injEq] at hd
    subst hd
    let m : Dhcp.Message :=
      { sampleAckMsg with
        opts := fun c => match c.toNat with | 51 => some [0, 1, 134, 159] | _ => none }
    have h51 : m.durationOpt 51 = some (.seconds 99999) := by decide +kernel
    obtain ⟨d', hd', hle⟩ := hmust m h51
    rw [h51, Option.some.injEq] at hd'
    subst hd'
    have hle' := hle rfl
    simp [sampleServer, Dhcp.ServerDb.active, sampleSpecServerConfig, Dhcp.durLe] at hle')
  (pin := 3142383099580528152)

#rfc_acceptance DhcpEngineRfc.server_init_reboot_rfc
  (witness := ⟨Slice U8, 8#usize, sampleSpecServerConfig, UInt32.ofNat network24.val,
    sampleServer, 0#usize, samplePool, sampleServerKey, clientIp, by decide, rfl, (fun _ => rfl), trivial⟩)
  (mutant server.receive.Server.should_nak := fun _ _ _ _ => ok true)
  (refutes := by
    intro h
    have hpair := (h (Slice U8) 8#usize sampleSpecServerConfig (UInt32.ofNat network24.val)
      sampleServer 0#usize samplePool sampleServerKey clientIp (by decide) rfl (fun _ => rfl)).1
    have hnak := (hpair (by unfold Dhcp.ServerConfig.onSubnet; decide) rfl).2
    rw [Result.ok.injEq] at hnak
    cases hnak)
  (pin := 16154148435675695586)

#rfc_acceptance DhcpEngineRfc.server_ack_expiry_rfc
  (witness := ⟨Slice U8, 8#usize, UInt32.ofNat network24.val, sampleServerWithBinding,
    0#usize, sampleServerKey, clientIp, Duration.Seconds 7200#u32,
    { addr := UInt32.ofNat clientIp.val, expiry := some 3600, t1 := none, t2 := none,
      params := fun _ => none, released := false },
    by decide,
    (by
      simp only [sampleServerWithBinding, sampleServerBinding, sampleServerKey, vecU8, sl,
        sampleHw, alloc.vec.Vec.val, Slice.from_val, List.find?_cons, List.map_cons,
        List.map_nil, decide_true, Option.map_some]
      rfl),
    trivial⟩)
  (mutant server.receive.Server.ack_expiry := fun _ _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨exp, hexp, heq⟩ := h (Slice U8) 8#usize (UInt32.ofNat network24.val)
      sampleServerWithBinding 0#usize sampleServerKey clientIp (Duration.Seconds 7200#u32)
      { addr := UInt32.ofNat clientIp.val, expiry := some 3600, t1 := none, t2 := none,
        params := fun _ => none, released := false }
      (by decide)
      (by
        simp only [sampleServerWithBinding, sampleServerBinding, sampleServerKey, vecU8, sl,
          sampleHw, alloc.vec.Vec.val, Slice.from_val, List.find?_cons, List.map_cons,
          List.map_nil, decide_true, Option.map_some]
        rfl)
    rw [Result.ok.injEq] at hexp
    subst hexp
    cases heq)
  (pin := 845230528389041229)

/-! ## RFC coverage across `DhcpProtoSpec` and `DhcpBehavior`

Every covered entry below points to an `#rfc_acceptance`-verified theorem that
genuinely establishes that rule on the translated engine. Rules requiring
wire-level encoding (owned by the codec/wire layer), full multi-step client
runs, or `Server::receive` (not yet implemented in `engines/dhcp/src/server.rs`)
are explicitly marked `not covered`. Note that `server_tick_rfc` proves the
`.tick` step (`ServerTickStep`) and single-tick trace of `ServerRunOk`, while
`ServerRunStepOk` and full `ServerRunOk` (including `.recv` steps) remain
`not covered` until `Server::receive` is implemented. -/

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
  Dhcp.ServerSendMust => DhcpEngineRfc.server_reply_base_rfc
  Dhcp.ServerTimesMust => DhcpEngineRfc.server_timers_rfc
  Dhcp.LeaseFrom => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesOk => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesShould => DhcpEngineRfc.client_fuzz_rfc
  Dhcp.BackoffShould => DhcpEngineRfc.client_backoff_rfc
  Dhcp.BackoffMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.XidMapMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.ClientRandomMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.RenewWaitShould => DhcpEngineRfc.client_renewal_wait_rfc
  Dhcp.StartDelayShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.DeclineRestartShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.ClientStep => DhcpEngineRfc.client_tick_expire_rfc
  Dhcp.ClientExpiryMust => DhcpEngineRfc.client_expiry_must_rfc
  Dhcp.ClientTimersMust => DhcpEngineRfc.client_fire_renew_rfc
  Dhcp.ClientAnnounceShould => DhcpEngineRfc.client_probe_clear_rfc
  Dhcp.ServerConfig.onSubnet => DhcpEngineRfc.server_on_subnet_rfc
  Dhcp.OfferReclaimShould => DhcpEngineRfc.server_tick_rfc
  Dhcp.ServerTickStep => DhcpEngineRfc.server_tick_rfc
  Dhcp.ServerDb.mayGive => DhcpEngineRfc.server_available_rfc
  Dhcp.OfferLeaseMust => DhcpEngineRfc.server_offer_duration_rfc
  Dhcp.DecoderCorrect => not covered
  Dhcp.EncoderCorrect => not covered
  Dhcp.EncodingShould => not covered
  Dhcp.EncodeOk => not covered
  Dhcp.ReplyOk => not covered
  Dhcp.Conforms => not covered
  Dhcp.PadsAfterEnd => not covered
  Dhcp.TextNulFree => not covered
  Dhcp.Whole => not covered
  Dhcp.SplitsOnlyForced => not covered
  Dhcp.InRequestedOrder => not covered
  Dhcp.ServerOrderMust => not covered
  Dhcp.ServerBytesMust => not covered
  Dhcp.DatagramSizeOk => not covered
  Dhcp.ServerStep => not covered
  Dhcp.ServerStepOk => not covered
  Dhcp.ServerReplyOk => not covered
  Dhcp.ServerImplOk => not covered
  Dhcp.ServerRunStepOk => not covered
  Dhcp.ServerRunOk => not covered
  Dhcp.AckCommits => not covered
  Dhcp.ServerParamsMust => not covered
  Dhcp.ServerAddressMust => not covered
  Dhcp.ServerSendShould => not covered
  Dhcp.PreferenceOrderShould => not covered
  Dhcp.StaticRouteOrderShould => not covered
  Dhcp.VendorReplyShould => not covered
  Dhcp.VendorEncapsulationShould => not covered
  Dhcp.OfferProbeShould => not covered
  Dhcp.RequestProbeShould => not covered
  Dhcp.DeclineNoticeShould => not covered
  Dhcp.ServerAccuracyShould => not covered
  Dhcp.ClientStepOk => not covered
  Dhcp.ClientRunOk => not covered
  Dhcp.ClientRunsOk => not covered
  Dhcp.ClientPrefixOk => not covered
  Dhcp.ClientLiveRunOk => not covered
  Dhcp.ClientImplOk => not covered
  Dhcp.ClientRetryDeadlineMust => not covered
  Dhcp.ClientDeadlineMust => not covered
  Dhcp.ClientRestartMust => not covered
  Dhcp.XidMust => not covered
  Dhcp.ClientSessionMust => not covered
  Dhcp.ClientIdentifiersMust => not covered
  Dhcp.ClientArpProbeMust => not covered
  Dhcp.ClientIdTypeShould => not covered
  Dhcp.ClientCheckShould => not covered
  Dhcp.UnconfiguredReceiveShould => not covered
  Dhcp.RestartNoticeShould => not covered
  Dhcp.AckParametersShould => not covered
  Dhcp.InterfacesMust => not covered
  Dhcp.ReacquireShould => not covered
  Dhcp.ExtraInsts => not covered
  Dhcp.Violates => not covered
  Dhcp.lenOk => not covered
  Dhcp.FieldContent.altOf => not covered
  Dhcp.Req.mustHold => not covered
  Dhcp.Req.shouldHold => not covered
  Dhcp.InformGiveUpDue => not covered
  Dhcp.OfferAddrShould => not covered
  Dhcp.ServerEncodeMust => not covered
  Dhcp.ServerRequestOk => not covered
  Dhcp.ServerStepShould => not covered
  Dhcp.selectableOffer => not covered
  Dhcp.ClientState.LeaseOf => not covered
  Dhcp.ClientState.fallbackDestOk => not covered
  Dhcp.ClientState.matches => not covered
  Dhcp.ServerConfig.SelectOk => not covered
  Dhcp.ServerConfig.authority => not covered
  Dhcp.ServerConfig.pool => not covered
  Dhcp.ServerConfig.reachable => not covered
  Dhcp.ServerDb.sameLeases => not covered
  Dhcp.ServerDb.unavailable => not covered
