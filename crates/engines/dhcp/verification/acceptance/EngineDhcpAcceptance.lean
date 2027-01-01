import RfcAcceptance
import StatementPin
import RestsOnFoundations
import DhcpEngine.Top.Client.Returns
import DhcpEngine.Top.Rfc
import DhcpEngine.Top.Check
import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Server.Clock.Check
import DhcpEngine.Top.Server.Clock.Keeps
import DhcpEngine.Top.Server.Total.Check
import DhcpEngine.Top.Server.Should.Check
import DhcpEngine.Top.Server.Vendor.Check
import DhcpEngine.Top.Server.Send.Check
import DhcpEngine.Top.Server.Both.Check
import DhcpEngine.Top.Client.Check
import DhcpEngine.Top.Client.WakeCheck

/-! # RFC acceptance: the DHCPv4 engine

Checks every top theorem of `crates/engines/dhcp` (`DhcpEngineRfc`) against the
RFC 2131 / 2132 / 6842 specification (`rfc/dhcp`: `DhcpProtoSpec`,
`DhcpBehavior`). Each theorem has a non-vacuous witness and a concrete
semantic mutant that breaks the RFC rule and is refuted by the theorem. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck

/-! ## 1. Wire decoding, option validation, and address usability -/

#rfc_acceptance DhcpEngineRfc.received_new_rfc
  (witness := ⟨Slice U8, sliceAsRef, DhcpRfcCheck.discoverWire, ⟨DhcpRfcCheck.discoverWire, rfl, trivial⟩⟩)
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
  (pin := 4115008462701899518)

#rfc_acceptance DhcpEngineRfc.values_valid_rfc
  (witness := ⟨1#u8, sl [255#u8, 255#u8, 255#u8, 0#u8], by decide, trivial⟩)
  (mutant values.valid := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h 1#u8 (sl [255#u8, 255#u8, 255#u8, 0#u8]) (by decide)
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 2494157195841394178)

#rfc_acceptance DhcpEngineRfc.host_address_rfc
  (witness := ⟨clientIp, trivial⟩)
  (mutant host_address := fun _ => ok false)
  (refutes := by
    intro h
    have hv := h clientIp
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 5781867834329242275)

#rfc_acceptance DhcpEngineRfc.usable_address_rfc
  (witness := ⟨clientIp, some subnetMask24, trivial⟩)
  (mutant usable := fun _ _ => ok false)
  (refutes := by
    intro h
    have hv := h clientIp (some subnetMask24)
    rw [Result.ok.injEq] at hv
    revert hv
    decide +kernel)
  (pin := 1964136274659463438)

/-! ## 2. Outgoing client messages (`Client.message`) -/

#rfc_acceptance DhcpEngineRfc.client_message_must_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
    exact ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory, sampleClient .Init, ⟨.Discover,
      sampleAckMsg, send, ⟨emptySlice U8, (fun _ _ _ h => by cases h), hsend, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.message := fun _ _ _ _ _ => ok
    { kind := .Request, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := DhcpAddress.unspecified,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := DhcpAddress.unspecified, destination := DhcpAddress.broadcast,
      link_broadcast := true })
  (refutes := by
    intro h
    have hv := h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
      sampleAckMsg _ (emptySlice U8) (fun _ _ _ hc => by cases hc) rfl
    obtain ⟨_, _, _, hv1⟩ := hv
    obtain ⟨_, _, _, hv2⟩ := hv1
    obtain ⟨_, _, _, hv3⟩ := hv2
    obtain ⟨_, hmt, _⟩ := hv3
    have hmt : Dhcp.Message.msgType _ = some Dhcp.MessageType.discover := hmt
    revert hmt
    decide +kernel)
  (pin := 18018801490646791506)

#rfc_acceptance DhcpEngineRfc.client_message_dest_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
    exact ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory, sampleClient .Init, ⟨.Discover,
      sampleAckMsg, send, ⟨(fun _ ha => by cases ha),
      (fun _ _ h => by rcases h with h | h <;> cases h), hsend, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.message := fun _ _ _ _ _ => ok
    { kind := .Discover, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := DhcpAddress.unspecified,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := clientAddr, destination := serverAddr,
      link_broadcast := false })
  (refutes := by
    intro h
    have hv := h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
      sampleAckMsg _ (fun _ ha => by cases ha) (fun _ _ hc => by rcases hc with hc | hc <;> cases hc) rfl
    obtain ⟨_, _, _, hsrc⟩ := hv
    revert hsrc
    decide)
  (pin := 11296120659778482477)

#rfc_acceptance DhcpEngineRfc.client_message_should_rfc
  (witness := by
    obtain ⟨send, hsend⟩ := DhcpEngineClient.message_ok sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
    exact ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory, sampleClient .Init, ⟨.Discover,
      sampleAckMsg, send, ⟨emptySlice U8, (fun _ h => by cases h), hsend, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.message := fun _ _ _ _ _ => ok
    { kind := .Discover, xid := 0#u32, secs := 0#u16, broadcast := false, ciaddr := DhcpAddress.unspecified,
      server_id := none, requested_ip := none, lease_time := none, prl := .Omitted,
      extras := false, diagnostic := .None, source := DhcpAddress.unspecified, destination := DhcpAddress.broadcast,
      link_broadcast := true })
  (refutes := by
    intro h
    have hv := (h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory (sampleClient .Init) .Discover
      sampleAckMsg _ (emptySlice U8) (fun _ hc => by cases hc) rfl).1
    have h57 := hv.2.2.1 (Or.inl rfl)
    revert h57
    decide)
  (pin := 13619509607698686024)

/-! ## 3. Lease timing, fuzzing, backoff, and restart delays -/

#rfc_acceptance DhcpEngineRfc.client_times_rfc
  (witness := ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory, sampleClient .Requesting,
    ⟨clientIp, sampleFacts, sampleAckMsg, ⟨by decide, rfl,
      ⟨sampleFacts_match.server_id, sampleFacts_match.lease_time, sampleFacts_match.renewal,
        ⟨sampleFacts_match.rebinding, sampleFacts_match.mask⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.times := fun _ _ _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      (sampleClient .Requesting) clientIp sampleFacts sampleAckMsg (by decide) rfl
      ⟨sampleFacts_match.server_id, sampleFacts_match.lease_time, sampleFacts_match.renewal,
        ⟨sampleFacts_match.rebinding, sampleFacts_match.mask⟩⟩
    rw [Result.ok.injEq] at hr
    subst hr
    exact hv ⟨sampleSpecLease, (Dhcp.leaseFromWithMin_zero_iff _ _ _).mpr sampleAck_leaseFrom⟩)
  (pin := 5993515941074616117)

#rfc_acceptance DhcpEngineRfc.client_fuzz_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨sliceAsRef, sliceClone, sampleMemory, ⟨zeroEntropy,
    sampleClient .Requesting, (), ⟨clientIp, sampleFacts, sampleTimes, ⟨1000, sampleAckMsg,
    (fun _ => ⟨0#u64, rfl⟩), ⟨⟨sampleFacts_match.server_id, sampleFacts_match.lease_time,
      sampleFacts_match.renewal, ⟨sampleFacts_match.rebinding, sampleFacts_match.mask⟩⟩,
      sampleAck_leaseFrom, (by unfold Dhcp.LeaseTimesOk; decide),
    ⟨sampleAck_leaseShould0, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.fuzz := fun _ _ _ _ _ _ _ _ => ok
    { server := serverAddr, t1 := some 5000000#u64, t2 := some 3151000#u64, expires := some 3601000#u64 })
  (refutes := by
    intro h
    obtain ⟨fuzzed, hfz, -, ⟨hok, -⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      zeroEntropy (sampleClient .Requesting) () clientIp sampleFacts sampleTimes 1000 sampleAckMsg
      (fun _ => ⟨0#u64, rfl⟩)
      ⟨sampleFacts_match.server_id, sampleFacts_match.lease_time, sampleFacts_match.renewal,
        ⟨sampleFacts_match.rebinding, sampleFacts_match.mask⟩⟩
      sampleAck_leaseFrom
      (by unfold Dhcp.LeaseTimesOk; decide) sampleAck_leaseShould0
    rw [Result.ok.injEq] at hfz
    subst hfz
    unfold Dhcp.LeaseTimesOk at hok
    revert hok
    decide)
  (pin := 11509656207470930555)

#rfc_acceptance DhcpEngineRfc.client_backoff_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨sliceAsRef, sliceClone, sampleMemory, ⟨zeroEntropy,
    sampleClient .Selecting, (), ⟨by decide, by decide, ⟨0#u64, rfl⟩, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.schedule_retry := fun _ _ _ _ self _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨self', t, hr, ⟨hnext, hbo⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      zeroEntropy (sampleClient .Selecting) () (by decide) (by decide) ⟨0#u64, rfl⟩
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.BackoffShould at hbo
    simp [sampleClient] at hbo)
  (pin := 6991383302026220744)

#rfc_acceptance DhcpEngineRfc.client_random_must_rfc
  (witness := ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory,
    sampleClient .Selecting, ⟨by decide, by decide, rfl, trivial⟩⟩⟩⟩⟩)
  (mutant Client.schedule_retry := fun _ _ _ _ self _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨pol, xidOf, hsched, ⟨_, hrand⟩⟩ := h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      (sampleClient .Selecting) (by decide) (by decide) rfl
    obtain ⟨s', t, hs', ⟨ht, hdiff⟩⟩ := hsched 0 0
    rw [Result.ok.injEq] at hs'
    subst hs'
    rw [Option.some.injEq] at ht
    subst ht
    dsimp only at hdiff
    have hpol0 : pol 0 0 = 0 := by omega
    rcases hrand.1 with ⟨cap, base, num, ⟨den, jMax, _, ⟨hcap, _, _, ⟨_, hjlt, hbounds, ⟨_, _, _⟩⟩⟩⟩⟩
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
  (pin := 10115490183867948612)

#rfc_acceptance DhcpEngineRfc.client_renewal_wait_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory, zeroEntropy,
    sampleClient .Renewing, (), ⟨3151000#u64, by rw [U64.max_eq]; decide, trivial⟩⟩⟩⟩⟩)
  (mutant Client.schedule_renewal := fun _ _ _ _ self _ _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨self', t, hr, ⟨hnext, hrw⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      zeroEntropy (sampleClient .Renewing) () 3151000#u64 (by rw [U64.max_eq]; decide)
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.RenewWaitShould at hrw
    simp [sampleClient] at hrw)
  (pin := 5693199414968493525)

#rfc_acceptance DhcpEngineRfc.client_restart_delay_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨sliceAsRef, sliceClone, sampleMemory, block_lawful _, ⟨zeroEntropy,
    sampleClient .Init, (), ⟨by rw [U64.max_eq]; decide, by rw [U64.max_eq]; decide,
    ⟨0#u64, rfl⟩, trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.restart := fun _ _ _ _ self _ _ => ok { self with next_at := some self.now })
  (refutes := by
    intro h
    obtain ⟨⟨self0, t0, hr, ⟨hnext, hsd⟩⟩, -⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values sliceAsRef
      sliceClone sampleMemory (block_lawful _) zeroEntropy (sampleClient .Init) () (by rw [U64.max_eq]; decide)
      (by rw [U64.max_eq]; decide) ⟨0#u64, rfl⟩
    rw [Result.ok.injEq] at hr
    subst hr
    rw [Option.some.injEq] at hnext
    subst hnext
    unfold Dhcp.StartDelayShould at hsd
    simp [sampleClient] at hsd)
  (pin := 15464757712481791155)

/-! ## 4. Client state-machine transitions -/

#rfc_acceptance DhcpEngineRfc.client_expiry_must_rfc
  (witness := ⟨Slice U8, Own, Offers, ⟨Outputs, Values, Vendors, ⟨Values, sliceAsRef, ⟨sliceClone, sampleMemory,
    { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease },
    ⟨sampleClientState .bound (some sampleSpecLease), sampleAckMsg, Timer.Expire,
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩,
    DhcpEngineClient.timer_expire_priority sliceAsRef sliceClone sampleMemory
      { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease }
      sampleLease 3601000#u64 rfl rfl (by decide), trivial⟩⟩⟩⟩⟩⟩)
  (mutant Client.timer := fun _ _ _ _ => ok (some Timer.Renew))
  (refutes := by
    intro h
    have hexp := h (Slice U8) Own Offers Outputs Values Vendors Values sliceAsRef sliceClone sampleMemory
      { sampleClient .Bound with now := 3601000#u64, lease := some sampleLease }
      (sampleClientState .bound (some sampleSpecLease)) sampleAckMsg Timer.Renew
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩ rfl
    have hcontra := hexp sampleSpecLease 3601000 rfl rfl rfl (by decide)
    cases hcontra)
  (pin := 11992754892601123863)

#rfc_acceptance DhcpEngineRfc.client_step_expire_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), ⟨⟨3601000000#u64⟩,
    sampleLease, 3601000#u64, ⟨[], emptyQueue_holds, by decide, ⟨rfl, rfl,
    by decide, by decide, ⟨by decide, by decide, by decide, ⟨0#u64, rfl,
    sampleClientState .bound (some sampleSpecLease),
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, Or.inl rfl, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.step := fun _ _ _ _ self _ _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨htick, -, hp', -⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _) (block_lawful _)
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () ⟨3601000000#u64⟩
      sampleLease 3601000#u64 [] emptyQueue_holds (by decide) rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide) 0#u64 rfl
      (sampleClientState .bound (some sampleSpecLease))
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩ (Or.inl rfl)
    rw [Result.ok.injEq, Prod.mk.injEq] at htick
    obtain ⟨-, rfl⟩ := htick
    cases hp')
  (pin := 14095525741601760294)

#rfc_acceptance DhcpEngineRfc.client_fire_renew_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease }, (),
    ⟨sampleLease, 1801000#u64, [], ⟨emptyQueue_holds, by decide, rfl, ⟨rfl, rfl,
    emptySlice U8, ⟨(fun _ ha => by cases ha), (by decide +kernel),
    by decide, ⟨by decide, by decide, rfl, ⟨by decide,
    (fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    ⟨0#u32, rfl, fun _ _ _ => ⟨0#u64, rfl⟩, sampleClientState .bound (some sampleSpecLease),
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.fire := fun _ _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨s', hfire, href', ⟨-, -, -, ⟨-, -, -, ⟨htimers, -⟩⟩⟩⟩⟩ :=
      h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _)
        zeroEntropy { sampleClient .Bound with now := 1801000#u64, lease := some sampleLease } ()
        sampleLease 1801000#u64 [] emptyQueue_holds (by decide) rfl rfl rfl
        (emptySlice U8) (fun _ ha => by cases ha) (by decide +kernel)
        (by decide) (by decide) (by decide) rfl (by decide)
        (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
        0#u32 rfl (fun _ _ _ => ⟨0#u64, rfl⟩) (sampleClientState .bound (some sampleSpecLease))
        ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    exact htimers.1 sampleSpecLease 1801000 rfl rfl (by decide) rfl (by decide) href'.1)
  (pin := 17455518010660613344)

#rfc_acceptance DhcpEngineRfc.client_fire_rebind_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease }, (),
    ⟨sampleLease, 3151000#u64, [], ⟨emptyQueue_holds, by decide, rfl, ⟨rfl, rfl,
    emptySlice U8, ⟨(fun _ ha => by cases ha),
    by decide, by decide, ⟨by decide, rfl, by decide,
    ⟨(fun t ht => by cases ht; decide), (fun t ht => by cases ht; decide),
    0#u32, ⟨rfl, fun _ _ _ => ⟨0#u64, rfl⟩, sampleClientState .renewing (some sampleSpecLease),
    ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.fire := fun _ _ _ _ self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨s', hfire, href', ⟨-, -, -, ⟨-, -, -, ⟨htimers, -⟩⟩⟩⟩⟩ :=
      h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _)
        zeroEntropy { sampleClient .Renewing with now := 3151000#u64, lease := some sampleLease } ()
        sampleLease 3151000#u64 [] emptyQueue_holds (by decide) rfl rfl rfl
        (emptySlice U8) (fun _ ha => by cases ha)
        (by decide) (by decide) (by decide) rfl (by decide)
        (fun t ht => by cases ht; decide) (fun t ht => by cases ht; decide)
        0#u32 rfl (fun _ _ _ => ⟨0#u64, rfl⟩) (sampleClientState .renewing (some sampleSpecLease))
        ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hfire
    obtain ⟨-, rfl⟩ := hfire
    exact htimers.2 sampleSpecLease 3151000 rfl rfl (by decide) rfl (by decide) href'.1)
  (pin := 6585245276362276378)

#rfc_acceptance DhcpEngineRfc.client_input_nak_rfc
  (witness := by
    obtain ⟨m, hm, hkind, hxid⟩ := nak_decoded
    refine ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, block_lawful _, ⟨zeroEntropy,
      sampleClient .Requesting, (), ⟨{ payload := nakWire, reading := m }, nakWire, [],
      ⟨emptyQueue_holds, by decide, rfl, ⟨hm, block_lawful _, nakWire_fits _, ⟨block_lawful _, Or.inl rfl, hkind, ⟨hxid,
      by decide, ⟨by decide, by decide, ⟨0#u64, rfl, sampleClientState .requesting,
      ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, ?_, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    intro rd hrd
    rw [nakWire_bytes] at hrd
    obtain ⟨nr⟩ := nak_read
    rw [nr.decode_ok, Except.ok.injEq] at hrd
    subst hrd
    exact ⟨nr.op, nr.xid,
      by simp [sampleClientState, nr.htype, nr.hw_addr, nr.client_id]⟩)
  (mutant Client.input := fun _ _ _ _ self _ _ => ok self)
  (refutes := by
    intro h
    obtain ⟨m, hm, hkind, hxid⟩ := nak_decoded
    obtain ⟨rd, self', t, ⟨s', -, hin, ⟨-, hp', -⟩⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _) (block_lawful _)
      zeroEntropy (sampleClient .Requesting) () { payload := nakWire, reading := m } nakWire []
      emptyQueue_holds (by decide) rfl hm (block_lawful _) (nakWire_fits _) (block_lawful _) (Or.inl rfl) hkind hxid
      (by decide) (by decide) (by decide) 0#u64 rfl (sampleClientState .requesting)
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
      (fun rd hrd => by
        rw [nakWire_bytes] at hrd
        obtain ⟨nr⟩ := nak_read
        rw [nr.decode_ok, Except.ok.injEq] at hrd; subst hrd
        exact ⟨nr.op, nr.xid,
          by simp [sampleClientState, nr.htype, nr.hw_addr, nr.client_id]⟩)
    rw [Result.ok.injEq] at hin
    subst hin
    cases hp')
  (pin := 4574775261903146480)

#rfc_acceptance DhcpEngineRfc.client_probe_clear_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), ⟨sampleLease, [],
    (fun _ => rfl), ⟨emptyQueue_holds, by decide, by decide, ⟨by decide, by decide, by decide,
    ⟨rfl, by decide, by decide, ⟨by decide,
    sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg,
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩,
    Or.inl rfl, sampleAck_matches, ⟨by decide +kernel, sampleAck_leaseOf,
    (fun h => by cases h), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.take_above := fun _ _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨hpr, -, hp', -⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _) (block_lawful _)
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      (fun _ => rfl) emptyQueue_holds (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (by decide) (by decide)
      (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (fun hc => by cases hc)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 2830730562950733808)

#rfc_acceptance DhcpEngineRfc.client_probe_in_use_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Requesting with candidate := some sampleLease }, (), ⟨sampleLease, [],
    emptyQueue_holds, ⟨by decide, by decide, emptySlice U8, ⟨(fun _ ha => by cases ha),
    by decide, by decide, ⟨by decide,
    rfl, 0#u32, ⟨rfl, 0#u64, (fun _ _ => rfl), ⟨sampleClientState .requesting none (some sampleAckMsg), sampleAckMsg,
    ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩,
    ⟨Or.inl rfl, sampleAck_matches, by decide +kernel, ⟨sampleAck_leaseOf,
    by decide +kernel, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.take_above := fun _ _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨-, -, hpr, ⟨-, hp', -⟩⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _) (block_lawful _)
      zeroEntropy { sampleClient .Requesting with candidate := some sampleLease } () sampleLease []
      emptyQueue_holds (by decide) (by decide) (emptySlice U8) (fun _ ha => by cases ha)
      (by decide) (by decide) (by decide)
      rfl 0#u32 rfl 0#u64 (fun _ _ => rfl) (sampleClientState .requesting none (some sampleAckMsg)) sampleAckMsg
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
      (Or.inl rfl) sampleAck_matches (by decide +kernel) sampleAck_leaseOf (by decide +kernel)
    rw [Result.ok.injEq, Prod.mk.injEq] at hpr
    obtain ⟨-, rfl⟩ := hpr
    cases hp')
  (pin := 2049168371156291897)

#rfc_acceptance DhcpEngineRfc.client_command_release_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, ⟨zeroEntropy,
    { sampleClient .Bound with lease := some sampleLease }, (), ⟨sampleLease, [],
    emptyQueue_holds, ⟨by decide, by decide, emptySlice U8, ⟨(fun _ ha => by cases ha),
    (by decide +kernel), by decide, ⟨by decide, by decide,
    rfl, ⟨0#u32, rfl, sampleClientState .bound (some sampleSpecLease),
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, Or.inl rfl, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.take_above := fun _ _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨-, hcmd, -, ⟨hp', -⟩⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _)
      zeroEntropy { sampleClient .Bound with lease := some sampleLease } () sampleLease []
      emptyQueue_holds (by decide) (by decide) (emptySlice U8) (fun _ ha => by cases ha)
      (by decide +kernel) (by decide) (by decide) (by decide)
      rfl 0#u32 rfl (sampleClientState .bound (some sampleSpecLease))
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩ (Or.inl rfl)
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 4279771144094818190)

#rfc_acceptance DhcpEngineRfc.client_command_inform_rfc
  (witness := ⟨Slice U8, Unit, Own, ⟨Offers, Outputs, Values, ⟨Vendors, Values, ⟨8, sliceAsRef, sliceClone, sampleMemory, block_lawful _, ⟨zeroEntropy,
    sampleClient .Stopped, (), ⟨clientAddr, [], emptyQueue_holds, ⟨by decide, by decide,
    emptySlice U8, ⟨(fun _ ha => by cases ha),
    by decide, by decide, ⟨by decide, rfl, rfl, ⟨rfl, by decide +kernel, 0#u32, ⟨rfl,
    (fun _ _ => ⟨0#u64, rfl⟩), sampleClientState .init,
    ⟨⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun h => by cases h⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  (mutant Client.take_above := fun _ _ _ _ self _ _ => ok (.Consumed, self))
  (refutes := by
    intro h
    obtain ⟨self', -, -, ⟨-, -, hcmd, ⟨-, hp', -⟩⟩⟩ := h (Slice U8) Unit Own Offers Outputs Values Vendors Values 8 sliceAsRef sliceClone sampleMemory (block_lawful _)
      zeroEntropy (sampleClient .Stopped) () clientAddr [] emptyQueue_holds (by decide) (by decide)
      (emptySlice U8) (fun _ ha => by cases ha)
      (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) 0#u32 rfl
      (fun _ _ => ⟨0#u64, rfl⟩) (sampleClientState .init)
      ⟨rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, fun hc => by cases hc⟩⟩
    rw [Result.ok.injEq, Prod.mk.injEq] at hcmd
    obtain ⟨-, rfl⟩ := hcmd
    cases hp')
  (pin := 5802498353096496371)

/-! ## 5. The server (`Builder::build_in`, `receive`, `step`)

`DhcpEngineRfc.server_meets_rfc_rfc` states that every run of the
translated server from `Builder::build_in`, on every setting and every
lawful memory, is a trace `Dhcp.ServerRunOk` allows, and that a datagram it
refuses (no step of the trace) is refused only for a `srvRefusal`: a reply
buffer under 548 octets, a payload the spec does not read or reads with 'op'
against its type, a DHCPINFORM whose client identifier is longer than
`client_id_bytes`, or a DHCPDECLINE of an unmarked address outside every pool
when the declined rows past one per pool address are all in use. The spec's
configuration is read from the settings the program gave the builder, not from
the server's copy of them. Its witness and its refutation are proved in
`DhcpEngine.Top.Server.Check`: `DhcpServerCheck.witness` is a server
`Builder::build_in` makes of one pool and one restored binding, run through one
real `step` a millisecond later, which reports `true`, and
`DhcpServerCheck.refutes_forget` shows that a `step` that forgets every binding
breaks the statement (RFC 2131: a tick keeps every active binding,
`Dhcp.ServerTickStep`). -/

#rfc_acceptance DhcpEngineRfc.server_meets_rfc_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.step := @DhcpServerCheck.mutStep)
  (refutes := DhcpServerCheck.refutes_forget)
  (pin := 5570332628990123213)

/-! ## 5b. Panic freedom of the server

`DhcpEngineRfc.server_never_panics_rfc` adds panic freedom to the same
runs: every run from `Builder::build_in` is a trace `Dhcp.ServerRunOk` allows, and
from every state a run reaches every `step` and every `receive` returns (no
overflow, no index or slice out of bounds). Its witness is the server one;
`DhcpServerTotalCheck.refutes_backwards` shows that a `step` that measures the time
passed with no test that the reading is not before the last one panics on the
server `Builder::build_in` returns, which breaks the statement. -/

#rfc_acceptance DhcpEngineRfc.server_never_panics_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.step := @DhcpServerTotalCheck.mutStep)
  (refutes := DhcpServerTotalCheck.refutes_backwards)
  (pin := 7959121422493379677)

/-! `DhcpEngineRfc.server_shoulds_rfc` states, for every run of the same
kind, that every `step` reporting `true` lets go of each offer whose hold
has ended (`Dhcp.OfferReclaimShould`, RFC 2131 sections 3.1 and 4.3.2), and
that every reply keeps the administrator's order of the address lists and
static routes the RFC 2131 section 4.3.1 rules select for the client
(`Dhcp.PreferenceOrderShould`, `Dhcp.StaticRouteOrderShould`, RFC 2132
sections 3.5 to 3.13, 5.8 and 8). Its witness is `DhcpServerCheck.witness`;
`DhcpServerShouldCheck.refutes_keep` shows that a `step` keeping an offer row
whose hold has ended (an arena row `Offer::EMPTY`, held until 0 ms) breaks the
statement. -/

#rfc_acceptance DhcpEngineRfc.server_shoulds_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.step := @DhcpServerShouldCheck.keepStep)
  (refutes := DhcpServerShouldCheck.refutes_keep)
  (pin := 1815368894370501296)

/-! `DhcpEngineRfc.server_send_should_rfc` states, for every run of the same
kind, that every reply meets RFC 2131's SHOULDs on a reply
(`Dhcp.ServerRunSendShould`): the 'message' option (Table 3), no 'yiaddr'
in a DHCPACK to a DHCPINFORM (section 4.3.5), T1 and T2 as section 4.4.5
asks under the MUSTs (`Dhcp.TimersReturned`), and in a DHCPACK to a
DHCPREQUEST that carries a 'server identifier' no configuration parameter in
conflict with the latest offer to the client, or, after the hold ends,
with its live binding. In the latter case, options configurable by class
other than T1 and T2 must also be selected for the request with no
binding. The address must match both that source and option
50 of the request (sections 3.1, 4.1 and 4.3.2). Its witness is the
server one; `DhcpServerSendCheck.refutes_nomsg` shows that a `receive`
answering with an offer of the message type alone (no option 56) breaks the
statement on the one-call run from the server `Builder::build_in` makes. -/

#rfc_acceptance DhcpEngineRfc.server_send_should_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.receive := @DhcpServerSendCheck.mutReceive)
  (refutes := DhcpServerSendCheck.refutes_nomsg)
  (pin := 5058977125557233000)

/-! `DhcpEngineRfc.server_send_both_rfc` states, for every run of the same
kind, RFC 2131 section 4.4.5 "The server SHOULD return T1 and T2" as first
written (both timers in every DHCPOFFER and every DHCPACK to a DHCPREQUEST,
`Dhcp.TimersBoth`) wherever it can hold: whenever a reply that differs only
in its unrequested timers and in content the server MAY leave out meets
every MUST and carries both (`Dhcp.TimersBothPossible`). It follows from
`server_send_should_rfc` by `Dhcp.run_send_should_timers_both`. Its witness
is the server one; `DhcpServerBothCheck.refutes_timers` shows that a
`receive` answering with an hour's offer that carries no T1 and no T2, where
the same offer with both meets every MUST, breaks the statement on the
one-call run from the server `Builder::build_in` makes. -/

#rfc_acceptance DhcpEngineRfc.server_send_both_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.receive := @DhcpServerBothCheck.mutReceive)
  (refutes := DhcpServerBothCheck.refutes_timers)
  (pin := 3954356069271887485)

/-! ## 6. The vendor SHOULDs on the server's replies

`DhcpEngineRfc.server_vendor_rfc` states that every reply of every run of
the translated server from `Builder::build_in`, on every setting and every
lawful memory, meets `Dhcp.VendorReplyShould` (RFC 2132 §9.13: vendor
information only in option 43) and `Dhcp.VendorEncapsulationShould` (RFC
2132 §8.4: with several items, option 43 is encapsulated vendor-specific
options). Its witness is `DhcpServerCheck.witness`, whose settings say
option 43 holds several items; `DhcpServerVendorCheck.refutes_raw` shows that
a `receive` answering with option 43 the one octet 1 (an option with no
length octet) breaks the statement. -/

#rfc_acceptance DhcpEngineRfc.server_vendor_rfc
  (witness := DhcpServerCheck.witness)
  (mutant server.Server.receive := @DhcpServerVendorCheck.mutReceive)
  (refutes := DhcpServerVendorCheck.refutes_raw)
  (pin := 1057269825807638005)

/-! ## 4b. Every run of the client

`DhcpEngineRfc.client_meets_rfc_rfc` covers the public calls from
`Builder::build_in` at every opening time. Each timed call arrives by the
reported wake. A receipt at a later instant runs the clock first. For
every builder accepted, lawful memory and entropy source, the calls cut
into stages whose trace
`Dhcp.ClientRunOk` allows (RFC 2131 Figure 5, sections 4.1 and 4.4), with the
strategy meeting `Dhcp.ClientRandomMust`, and after every call no deadline of
the spec is overdue. Its witness, `DhcpClientCheck.witness`, is the run of
no calls from the client `Builder::build_in` makes on the memory `Builder::build`
takes. `DhcpClientCheck.one_address` shows that a builder that copies another
hardware address into the client breaks the statement on a run of one
DHCPINFORM. `DhcpClientCheck.refutes_drain` rules out a client that answers
`Consumed` to `Give` with no output. `DhcpClientCheck.refutes_refusal` rules out
a client that refuses every step, even at the opening instant with an empty queue.
No wake is before the time of the client: `DhcpClientCheck.refutes_wrap` rules out one
that starts again from zero past the last moment of the clock. -/

#rfc_acceptance DhcpEngineRfc.client_meets_rfc_rfc
  (witness := DhcpClientCheck.witness)
  (mutant builder.Builder.build_in := @DhcpClientCheck.wrongCopy)
  (refutes := fun claim => by
    obtain ⟨c, made, queue⟩ := DhcpClientCheck.build_ok 2#u8 ⟨0#u64⟩
    obtain ⟨c', run⟩ := DhcpClientCheck.inform_runs made queue
    obtain ⟨-, stages, cut, allowed, -⟩ := claim DhcpEngineCheck.sliceAsRef
      DhcpEngineCheck.sliceClone DhcpEngineCheck.sampleMemory DhcpEngineCheck.zeroEntropy
      (DhcpEngineCheck.block_lawful _) (DhcpEngineCheck.block_lawful _)
      (DhcpEngineCheck.block_lawful _) (DhcpEngineCheck.block_lawful _)
      (DhcpEngineCheck.block_lawful _) DhcpClientCheck.clone_law
      (DhcpClientCheck.sampleBuilder 1#u8) ⟨0#u64⟩ DhcpClientCheck.builderArenas c made () 1
      (fun i => Nat.casesOn i c fun _ => c') (fun _ => .Command (.Inform (DhcpAddress.addr 167772162#u32)))
      (fun _ => .Consumed) rfl
      (fun i first => by obtain rfl := Nat.lt_one_iff.mp first; exact run) (fun _ _ => trivial)
      (fun _ _ _ _ received => by cases received)
    cases cut 0 Nat.one_pos with
    | command given =>
      exact DhcpClientCheck.other_address (DhcpClientCheck.one_address
        (DhcpEngineCheck.block_lawful _) (DhcpEngineCheck.block_lawful _)
        (DhcpEngineCheck.block_lawful _) (DhcpEngineCheck.block_lawful _)
        (DhcpEngineCheck.block_lawful _) DhcpClientCheck.clone_law
        (b' := DhcpClientCheck.sampleBuilder 1#u8) (st := fun i => Nat.casesOn i c fun _ => c') made run
        given allowed))
  (pin := 13442364536648780783)

/-! ## Client construction and public calls

Return includes refused calls, an empty output and work still pending.
The only premises on caller operations are that they return. -/

#rests_on_foundations
  DhcpReturns.client_builder_returns
  DhcpReturns.layout_returns
  DhcpReturns.construction_returns
  DhcpReturns.received_returns
  DhcpReturns.received_queries
  DhcpReturns.public_returns

/--
info: DhcpEngine.Effect.Returns.Default 4719145751938500019
DhcpEngine.PublicReturns 779053027821010391
-/
#guard_msgs in
#statement_pin DhcpReturns.client_builder_returns

/--
info: DhcpEngine.Effect.Returns.Layout 9973296399400422007
DhcpEngine.Effect.Returns.VendorSize 14230328806760749277
-/
#guard_msgs in
#statement_pin DhcpReturns.layout_returns

/--
info: DhcpEngine.ClientCalls 14779947551937540363
DhcpEngine.PublicReturns 11583066292634515908
DhcpEngine.Top.Client.Returns 11141710545762650290
-/
#guard_msgs in
#statement_pin DhcpReturns.construction_returns

/--
info: DhcpEngine.ClientCalls 10226747415479342158
DhcpEngine.PublicReturns 779053027821010391
DhcpEngine.Top.Client.Returns 2759865542320130172
-/
#guard_msgs in
#statement_pin DhcpReturns.received_returns

/--
info: DhcpEngine.Effect.Returns.Default 8692244132494428059
DhcpEngine.PublicReturns 779053027821010391
-/
#guard_msgs in
#statement_pin DhcpReturns.received_queries

/--
info: DhcpEngine.ClientCalls 4930830090720451443
DhcpEngine.PublicReturns 17172491314577679232
DhcpEngine.Top.Client.Returns 1416390918963133128
-/
#guard_msgs in
#statement_pin DhcpReturns.public_returns

/-! ## The server's clock

A server's clock is the time that the program gave: the one it was built with, or that of the last
`step` that it took, in whole milliseconds. That holds after every `step`, `receive` and `clone`, on lawful memory whose copies have the rows of the original. Arrays are such memory. For a
server that `Builder::build` made it holds as long as no copy is made: that a copy of memory from an allocator has the same rows
is not proved. Six servers that do not keep the time are refused. -/

#rests_on_foundations
  DhcpServerClock.server_keeps_time
  DhcpServerClock.allocated_keeps_time
  DhcpServerClock.allocated_reached
  DhcpServerClock.step_returns
  DhcpServerClock.arrays_faithful
  DhcpServerClockCheck.step_allowed
  DhcpServerClockCheck.still_refuted
  DhcpServerClockCheck.back_refuted
  DhcpServerClockCheck.never_refuted
  DhcpServerClockCheck.earlier_refuted
  DhcpServerClockCheck.receive_refuted
  DhcpServerClockCheck.copy_refuted

/--
info: DhcpEngine.Top.Server.Clock 12709142573864630621
DhcpEngine.Top.Server.Clock.Keeps 1800243186238294392
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpServerClock.server_keeps_time

/--
info: DhcpEngine.Top.Server.Build 16572217031060966475
DhcpEngine.Top.Server.Clock 6031380379564881478
DhcpEngine.Top.Server.Clock.Keeps 4134882683562663434
-/
#guard_msgs in
#statement_pin DhcpServerClock.allocated_keeps_time

/--
info: DhcpEngine.Top.Server.Build 16572217031060966475
DhcpEngine.Top.Server.Clock 14663997265183963976
DhcpEngine.Top.Server.Clock.Keeps 17297972660405078488
-/
#guard_msgs in
#statement_pin DhcpServerClock.allocated_reached

/--
info: DhcpEngine.Top.Server.Clock 17062659490530908069
DhcpEngine.Top.Server.Clock.Keeps 7650618416010573601
StorageLaws 2801115541096138724
-/
#guard_msgs in
#statement_pin DhcpServerClock.step_returns

/--
info: DhcpEngine.Top.Server.Build 1809754802148209367
DhcpEngine.Top.Server.Clock 16162214821641050478
DhcpEngine.Top.Server.Clock.Keeps 4385368109771124853
-/
#guard_msgs in
#statement_pin DhcpServerClock.arrays_faithful

/-! ## RFC coverage across `DhcpProtoSpec` and `DhcpBehavior`

Every covered entry below points to an `#rfc_acceptance`-verified theorem that
genuinely establishes that rule on the translated engine. Rules requiring
wire-level encoding (owned by the codec/wire layer) or full multi-step client
runs are explicitly marked `not covered`. -/

#rfc_coverage (spec := DhcpProtoSpec, DhcpBehavior)
  Dhcp.decode => DhcpEngineRfc.received_new_rfc
  Dhcp.OverloadIs => DhcpEngineRfc.received_new_rfc
  Dhcp.Kind.decode => DhcpEngineRfc.values_valid_rfc
  Dhcp.Kind.lengthOk => DhcpEngineRfc.values_valid_rfc
  Dhcp.ClientSendMust => DhcpEngineRfc.client_message_must_rfc
  Dhcp.ClientDestOk => DhcpEngineRfc.client_message_dest_rfc
  Dhcp.ClientSendShould => DhcpEngineRfc.client_message_should_rfc
  Dhcp.VendorClassShould => DhcpEngineRfc.client_message_should_rfc
  Dhcp.ReplyDestOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerSendMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerTimesMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.LeaseFrom => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseFromWithMin => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimers => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimersWithMin => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesOk => DhcpEngineRfc.client_times_rfc
  Dhcp.LeaseTimesShould => DhcpEngineRfc.client_fuzz_rfc
  Dhcp.LeaseTimesShouldWithMin => DhcpEngineRfc.client_times_rfc
  Dhcp.BackoffShould => DhcpEngineRfc.client_backoff_rfc
  Dhcp.BackoffMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.XidMapMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.ClientRandomMust => DhcpEngineRfc.client_random_must_rfc
  Dhcp.RenewWaitShould => DhcpEngineRfc.client_renewal_wait_rfc
  Dhcp.StartDelayShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.DeclineRestartShould => DhcpEngineRfc.client_restart_delay_rfc
  Dhcp.ClientStep => DhcpEngineRfc.client_step_expire_rfc
  Dhcp.ClientExpiryMust => DhcpEngineRfc.client_expiry_must_rfc
  Dhcp.ClientTimersMust => DhcpEngineRfc.client_fire_renew_rfc
  Dhcp.ClientAnnounceShould => DhcpEngineRfc.client_probe_clear_rfc
  Dhcp.ServerConfig.onSubnet => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.OfferReclaimShould => DhcpEngineRfc.server_shoulds_rfc
  Dhcp.ServerTickStep => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerDb.mayGive => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.OfferLeaseMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.DecoderCorrect => not covered
  Dhcp.EncoderCorrect => not covered
  Dhcp.EncodingShould => not covered
  Dhcp.EncodeOk => not covered
  Dhcp.ReplyOk => not covered
  Dhcp.Conforms => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.PadsAfterEnd => not covered
  Dhcp.TextNulFree => not covered
  Dhcp.Whole => not covered
  Dhcp.SplitsOnlyForced => not covered
  Dhcp.InRequestedOrder => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerOrderMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerBytesMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.DatagramSizeOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerStep => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerStepOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerReplyOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerImplOk => not covered
  Dhcp.ServerRunStepOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerRunOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.AckCommits => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerParamsMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerAddressMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerSendShould => DhcpEngineRfc.server_send_should_rfc
  Dhcp.TimersReturned => DhcpEngineRfc.server_send_should_rfc
  Dhcp.BindingRetry => DhcpEngineRfc.server_send_should_rfc
  Dhcp.ClassRetry => DhcpEngineRfc.server_send_should_rfc
  Dhcp.ServerRunSendShould => DhcpEngineRfc.server_send_should_rfc
  Dhcp.TimersBoth => DhcpEngineRfc.server_send_both_rfc
  Dhcp.TimersBothPossible => DhcpEngineRfc.server_send_both_rfc
  Dhcp.ServerRunTimersBoth => DhcpEngineRfc.server_send_both_rfc
  Dhcp.PreferenceOrderShould => DhcpEngineRfc.server_shoulds_rfc
  Dhcp.StaticRouteOrderShould => DhcpEngineRfc.server_shoulds_rfc
  Dhcp.VendorReplyShould => DhcpEngineRfc.server_vendor_rfc
  Dhcp.VendorEncapsulationShould => DhcpEngineRfc.server_vendor_rfc
  Dhcp.OfferProbeShould => not covered
  Dhcp.RequestProbeShould => not covered
  Dhcp.DeclineNoticeShould => not covered
  Dhcp.ServerAccuracyShould => not covered
  Dhcp.ClientStepOk => DhcpEngineRfc.client_meets_rfc_rfc
  Dhcp.ClientRunOk => DhcpEngineRfc.client_meets_rfc_rfc
  Dhcp.ClientRunsOk => not covered
  Dhcp.ClientPrefixOk => not covered
  Dhcp.ClientLiveRunOk => not covered
  Dhcp.ClientImplOk => not covered
  Dhcp.ClientRetryDeadlineMust => DhcpEngineRfc.client_meets_rfc_rfc
  Dhcp.ClientDeadlineMust => DhcpEngineRfc.client_meets_rfc_rfc
  Dhcp.ClientRestartMust => not covered
  Dhcp.XidMust => DhcpEngineRfc.client_meets_rfc_rfc
  Dhcp.ClientSessionMust => DhcpEngineRfc.client_meets_rfc_rfc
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
  Dhcp.FieldContent.altOf => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.Req.mustHold => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.Req.shouldHold => not covered
  Dhcp.InformGiveUpDue => not covered
  Dhcp.OfferAddrShould => not covered
  Dhcp.ServerEncodeMust => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerRequestOk => not covered
  Dhcp.ServerStepShould => not covered
  Dhcp.InitRebootNakShould => not covered
  Dhcp.SelectingExpiryShould => not covered
  Dhcp.Binding.ownedElsewhere => not covered
  Dhcp.ServerDb.holds => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.selectableOffer => not covered
  Dhcp.ClientState.LeaseOf => not covered
  Dhcp.ClientState.fallbackDestOk => not covered
  Dhcp.ClientState.matches => not covered
  Dhcp.ServerConfig.SelectOk => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerConfig.authority => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerConfig.pool => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerConfig.reachable => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerDb.sameLeases => DhcpEngineRfc.server_meets_rfc_rfc
  Dhcp.ServerDb.unavailable => DhcpEngineRfc.server_meets_rfc_rfc
