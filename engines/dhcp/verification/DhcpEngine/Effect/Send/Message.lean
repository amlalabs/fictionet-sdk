import DhcpEngine.Effect.Send.Defs

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-! ## Elapsed seconds (`Client.elapsed`) -/

/-- `Client.elapsed` always succeeds and returns either `0` or
`(self.now.val - self.started_at.val) / 1000` (RFC 2131 Table 5 'secs'). -/
theorem elapsed_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self = ok s ∧
      (s.val = 0 ∨ s.val = (self.now.val - self.started_at.val) / 1000) ∧
      s.val =
        if self.started_at.val ≤ self.now.val ∧
            (self.now.val - self.started_at.val) / 1000 ≤ 65535 then
          (self.now.val - self.started_at.val) / 1000
        else 0 := by
  unfold Client.elapsed
  by_cases hge : self.now ≥ self.started_at
  · have hge_nat : self.started_at.val ≤ self.now.val := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨since, hsince_eq, hsince_val, -⟩ :=
      ok_of_spec (U64.sub_spec (x := self.now) (y := self.started_at) hge_nat)
    obtain ⟨seconds, hsec_eq, hsec_val⟩ :=
      ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    have h1000 : (1000#u64).val = 1000 := rfl
    have h65535 : (65535#u64).val = 65535 := rfl
    have hu16 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
    have hsec_nat : seconds.val = (self.now.val - self.started_at.val) / 1000 := by
      rw [hsec_val, hsince_val, h1000]
    simp only [hge, ↓reduceIte, hsince_eq, bind_ok, hsec_eq]
    by_cases hle65 : seconds ≤ 65535#u64
    · have hle65_nat : seconds.val ≤ 65535 := by
        have := (UScalar.le_equiv _ _).1 hle65
        omega
      have hcast_val : (UScalar.cast .U16 seconds).val = seconds.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨UScalar.cast .U16 seconds, by simp [hle65], ?_, ?_⟩
      · right; rw [hcast_val, hsec_nat]
      · have hcond : self.started_at.val ≤ self.now.val ∧
            (self.now.val - self.started_at.val) / 1000 ≤ 65535 := by omega
        simp [hcond, hcast_val, hsec_nat]
    · have hgt65_nat : ¬ ((self.now.val - self.started_at.val) / 1000 ≤ 65535) := by
        have := (UScalar.le_equiv seconds 65535#u64).not.1 hle65
        omega
      refine ⟨0#u16, by simp [hle65], Or.inl rfl, ?_⟩
      simp [hgt65_nat]
  · have hlt_nat : ¬ (self.started_at.val ≤ self.now.val) := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨z, hz_eq, hz_val⟩ :=
      ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    have hz0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz_val)
    subst hz0
    have hle0 : (0#u64 : U64) ≤ 65535#u64 := by decide
    simp only [hge, ↓reduceIte, bind_ok, hz_eq, hle0]
    refine ⟨UScalar.cast .U16 0#u64, rfl, Or.inl rfl, ?_⟩
    simp [hlt_nat]

/-- `Client.elapsed` depends only on `now` and `started_at`. -/
private theorem elapsed_irrel
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self self' : Client B M V D W S OFFERS OUT)
    (hnow : self'.now = self.now) (hstart : self'.started_at = self.started_at) :
    Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self' =
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self := by
  unfold Client.elapsed
  rw [hnow, hstart]

/-! ## Outgoing message builder (`Client.message`) -/

/-- `Client.message` always succeeds for any client state and `Kind`, producing
a send with exactly the fields `expectedSend` fixes. -/
theorem message_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ secs send,
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self = ok secs ∧
      Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send ∧
      (secs.val = 0 ∨ secs.val = (self.now.val - self.started_at.val) / 1000) ∧
      send = expectedSend self secs send kind := by
  obtain ⟨secs, hsecs, hsecs_val, -⟩ :=
    elapsed_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self
  suffices h : ∃ send,
      Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send ∧
      send = expectedSend self secs send kind by
    obtain ⟨send, h1, h2⟩ := h
    exact ⟨secs, send, hsecs, ⟨h1, hsecs_val, h2⟩⟩
  unfold Client.message
  dsimp only
  have hel : ∀ (s' : Client B M V D W S OFFERS OUT), s'.now = self.now → s'.started_at = self.started_at →
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst s' = ok secs :=
    fun s' h1 h2 => (elapsed_irrel _ _ _ self s' h1 h2).trans hsecs
  cases hkt : self.known_tried with
  | true =>
    simp only [↓reduceIte, bind_ok, hel]
    cases kind with
    | Discover => simp [expectedSend, knownDest, hkt]
    | Select xid server address =>
      by_cases ht : self.tries = 1#u64
      · simp [expectedSend, selectDest, hkt, ht]
      · by_cases hgt : 1 < self.tries.val <;>
          simp [expectedSend, selectDest, hkt, ht, hgt]
    | Reboot address => simp [expectedSend, knownDest, hkt]
    | Renew address server => simp [expectedSend]
    | Rebind address => simp [expectedSend]
    | Inform address => cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hds]
    | Decline address server => simp [expectedSend]
    | Release address server => simp [expectedSend]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hks : self.config.known_server with
    | none =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]
    | some s =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]

/-! ## RFC 2131 / 2132 conformance of `Client.message` -/

/-- The hardware address is at most the 16 octets of 'chaddr'. -/
theorem hwOf_length_le (cfg : ClientConfig) : (hwOf cfg).length ≤ 16 := by
  have h : cfg.chaddr.val.length = 16 := cfg.chaddr.property
  simp only [hwOf, List.length_take]
  omega

private theorem sendToMessage_hwAddr (cfg : ClientConfig)
    (vals : List U8) (s : Send) :
    (sendToMessage cfg vals s).hlen.toNat = (specBytes (hwOf cfg)).length ∧
    (sendToMessage cfg vals s).hwAddr = specBytes (hwOf cfg) := by
  have hhw := hwOf_length_le cfg
  have hlen_nat : (UInt8.ofNat (hwOf cfg).length).toNat = (hwOf cfg).length := by
    simp [Nat.mod_eq_of_lt (by omega : (hwOf cfg).length < 256)]
  have hspec_len : (specBytes (hwOf cfg)).length = (hwOf cfg).length := by
    simp [specBytes]
  refine ⟨by simp [sendToMessage, hlen_nat, hspec_len], ?_⟩
  simp only [Dhcp.Message.hwAddr, sendToMessage, chaddrOf, hlen_nat]
  have htake16 : (specBytes (hwOf cfg)).take 16 = specBytes (hwOf cfg) :=
    List.take_of_length_le (by omega)
  rw [htake16, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem sendToMessage_msgType (cfg : ClientConfig)
    (vals : List U8) (s : Send) :
    (sendToMessage cfg vals s).msgType = some (sendTypeToMessageType s.kind) := by
  cases h : s.kind <;>
    simp [Dhcp.Message.msgType, Dhcp.Message.value, Dhcp.kindOf, Dhcp.Kind.decode,
      Dhcp.Kind.lengthOk, sendToMessage, sendTypeToMessageType, h, Dhcp.MessageType.code,
      Dhcp.MessageType.ofCode, Dhcp.byteAt]

private theorem sendToMessage_serverId (cfg : ClientConfig)
    (vals : List U8) (s : Send) :
    (sendToMessage cfg vals s).serverId = s.server_id.map u32Of := by
  cases h : s.server_id with
  | none =>
    simp [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some srv =>
    simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, be32Bytes]
    simpa [be32Bytes] using congrArg Option.some (word32_be32Bytes srv)

private theorem sendToMessage_requestedIp (cfg : ClientConfig)
    (vals : List U8) (s : Send) :
    (sendToMessage cfg vals s).requestedIp = s.requested_ip.map u32Of := by
  cases h : s.requested_ip with
  | none =>
    simp [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some ip =>
    simp only [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, be32Bytes]
    simpa [be32Bytes] using congrArg Option.some (word32_be32Bytes ip)

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendMust`
(RFC 2131 §2, §3, §4.3.2 Table 4, §4.4 Table 5). -/
theorem message_client_send_must
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hoffer : ∀ xid server address, kind = .Select xid server address →
      offer.serverId = some (u32Of server) ∧
      offer.yiaddr = u32Of address ∧
      offer.xid = u32Of xid)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendMust (⟨self.config.htype.bv⟩) (specBytes (hwOf self.config))
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  obtain ⟨secs, send', -, ⟨hmsg', -, hsend_eq⟩⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  rw [hsend_eq]
  obtain ⟨hhlen, hhwAddr⟩ := sendToMessage_hwAddr self.config vals _
  have hmt := sendToMessage_msgType self.config vals (expectedSend self secs send' kind)
  have hsid := sendToMessage_serverId self.config vals (expectedSend self secs send' kind)
  have hrip := sendToMessage_requestedIp self.config vals (expectedSend self secs send' kind)
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, trivial⟩⟩⟩⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Select xid server address =>
    obtain ⟨hsid_o, hyi_o, hxid_o⟩ := hoffer xid server address rfl
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, ?_⟩⟩⟩⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · refine ⟨?_, ?_, ?_, ⟨?_, rfl⟩⟩
      · rw [hsid, hsid_o]; rfl
      · rw [hsid]; rfl
      · rw [hrip, hyi_o]; rfl
      · intro hretry
        have ht1 : self.tries = 1#u64 := by
          simpa [bne_eq_false_iff_eq] using hretry
        simp [sendToMessage, expectedSend, ht1, hxid_o]
  | Reboot address =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, ?_⟩⟩⟩⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · rw [hrip]; rfl
  | Renew address server =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, trivial⟩⟩⟩⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Rebind address =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, trivial⟩⟩⟩⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Inform address =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, trivial⟩⟩⟩⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Decline address server =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, ?_⟩⟩⟩⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> first | trivial | (split <;> trivial)
    · exact ⟨by rw [hrip]; rfl, by rw [hsid]; rfl, rfl, rfl⟩
  | Release address server =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, hmt, ?_, ?_⟩⟩⟩⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> first | trivial | (split <;> trivial)
    · exact ⟨by rw [hsid]; rfl, rfl, rfl⟩

private theorem hostAddress_ne_broadcast (a : U32)
    (h : Dhcp.hostAddress (u32Of a) = true) : a ≠ BROADCAST := by
  intro heq
  subst heq
  rw [u32Of_broadcast] at h
  exact absurd h (by decide)

/-- Helper: `knownDest` is either `limitedBroadcast` (with `linkBroadcast = true`)
or equals `known_server` (a host address, with `linkBroadcast = false`). -/
private theorem knownDest_ok (known_tried : Bool) (known_server : Option U32)
    (hknown : ∀ a, known_server = some a → Dhcp.hostAddress (u32Of a) = true) :
    (u32Of (knownDest known_tried known_server) = Dhcp.limitedBroadcast ∧
      decide (knownDest known_tried known_server = BROADCAST) = true) ∨
    (∃ a, known_server.map u32Of = some a ∧ Dhcp.hostAddress a = true ∧
      u32Of (knownDest known_tried known_server) = a ∧
      decide (knownDest known_tried known_server = BROADCAST) = false) := by
  unfold knownDest
  cases known_tried with
  | true =>
    left
    exact ⟨u32Of_broadcast, decide_eq_true rfl⟩
  | false =>
    cases known_server with
    | none =>
      left
      exact ⟨u32Of_broadcast, decide_eq_true rfl⟩
    | some s =>
      right
      have hh := hknown s rfl
      have hne := hostAddress_ne_broadcast s hh
      exact ⟨u32Of s, rfl, hh, ⟨rfl, decide_eq_false hne⟩⟩

/-- `selectDest` falls back to `BROADCAST` on retransmissions after `known_tried`. -/
theorem selectDest_fallback (tries : U64) (discover_destination : U32)
    (ht : tries > 1#u64) :
    selectDest tries true discover_destination = BROADCAST := by
  simp [selectDest, ht]

/-- If `discover_destination` is `BROADCAST` or the configured `known_server`,
then so is `selectDest`. -/
theorem selectDest_known_or_broadcast (tries : U64) (known_tried : Bool)
    (known_server : Option U32) (discover_destination : U32)
    (hdisc : discover_destination = BROADCAST ∨ known_server = some discover_destination) :
    selectDest tries known_tried discover_destination = BROADCAST ∨
    known_server = some (selectDest tries known_tried discover_destination) := by
  unfold selectDest
  split
  · left; rfl
  · exact hdisc

/-- Every message built by `Client.message` satisfies `Dhcp.ClientDestOk`
(RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1–§4.4.4). -/
theorem message_client_dest_ok
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hsrv : ∀ a s, (kind = .Renew a s ∨ kind = .Release a s) → s ≠ BROADCAST)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientDestOk (kindToClientSend self offer kind)
      (self.config.known_server.map u32Of) (sendToDest send) := by
  obtain ⟨secs, send', -, ⟨hmsg', -, hsend_eq⟩⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  rw [hsend_eq]
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Select xid server address =>
    refine ⟨rfl, rfl, ?_, ⟨?_, rfl⟩⟩
    · intro hbcast
      simp only [sendToDest, expectedSend, decide_eq_true_eq]
      exact (u32Of_eq_limitedBroadcast _).mp hbcast
    · intro hnbcast
      simp only [sendToDest, expectedSend, decide_eq_false_iff_not]
      exact mt (u32Of_eq_limitedBroadcast _).mpr hnbcast
  | Reboot address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Renew address server =>
    exact ⟨rfl, rfl, decide_eq_false (hsrv address server (Or.inl rfl)), rfl⟩
  | Rebind address =>
    exact ⟨rfl, ⟨u32Of_broadcast, rfl⟩, rfl⟩
  | Inform address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Decline address server =>
    exact ⟨rfl, ⟨u32Of_broadcast, rfl⟩, rfl⟩
  | Release address server =>
    exact ⟨rfl, rfl, decide_eq_false (hsrv address server (Or.inr rfl)), rfl⟩

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendShould`:
BROADCAST bit per §4.1, option 56 ('message') per Table 5, option 57 ('maximum
DHCP message size') on DISCOVER/REQUEST per §3.5, and no lease-time codes
(51, 58, 59) in INFORM's PRL when `!self.discover_sent` per §4.4.3. -/
theorem message_client_send_should
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hinform : ∀ a, kind = .Inform a → self.discover_sent = false)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendShould (needsBroadcastFor self.config kind)
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  obtain ⟨secs, send', -, ⟨hmsg', -, hsend_eq⟩⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  rw [hsend_eq]
  have hbcast_eq :
      ((!self.config.can_receive_unconfigured_unicast) ||
        decide (self.config.hlen = 0#u8)) =
      (!self.config.can_receive_unconfigured_unicast ||
        self.config.hlen == 0#u8) := by
    by_cases h : self.config.hlen = 0#u8 <;> simp [h]
  cases kind with
  | Discover =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Select xid server address =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Reboot address =>
    refine ⟨?_, (fun _ => by simpa [sendToMessage, expectedSend, needsBroadcastFor] using hbcast_eq),
      (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Renew address server =>
    refine ⟨?_, (fun _ => rfl), (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Rebind address =>
    refine ⟨?_, (fun _ => rfl), (fun _ => rfl), (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Inform address =>
    have hds := hinform address rfl
    refine ⟨?_, (fun _ => rfl), (fun h => by rcases h with h | h <;> cases h), ?_⟩
    · intro c
      simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
        Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
      generalize c.toNat = n
      split <;> trivial
    · intro _ l hl
      have h55 : (55 : UInt8).toNat = 55 := rfl
      simp only [Dhcp.Message.prl, sendToMessage, expectedSend, hds, Bool.false_eq_true,
        ↓reduceIte, h55] at hl
      cases hpf : self.config.prl with
      | none =>
        rw [hpf] at hl
        cases hl
      | some sp =>
        rw [hpf] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        subst hl
        have hno := no_lease_codes_filtered (spanOctets vals sp)
        rintro (h51 | h58 | h59)
        · exact (hno 51 h51).1 rfl
        · exact (hno 58 h58).2.1 rfl
        · exact (hno 59 h59).2.2 rfl
  | Decline address server =>
    refine ⟨?_, (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> first | trivial | (split <;> trivial)
  | Release address server =>
    refine ⟨?_, (fun h => by cases h), (fun h => by rcases h with h | h <;> cases h),
      (fun h => by cases h)⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, diagnosticBytes, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> first | trivial | (split <;> trivial)

/-- Every message built by `Client.message` satisfies `Dhcp.VendorClassShould`:
option 60 on non-Decline/Release messages equals `config.vendor_class`
(RFC 2131 §4.2, Table 5). -/
theorem message_vendor_class_should
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.VendorClassShould (self.config.vendor_class.map (fun sp => specBytes (spanOctets vals sp)))
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  obtain ⟨secs, send', -, ⟨hmsg', -, hsend_eq⟩⟩ :=
    message_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind
  rw [hmsg', Result.ok.injEq] at hmsg
  subst hmsg
  rw [hsend_eq]
  cases kind <;> intro hdr
  all_goals first
    | rfl
    | (simp [kindToClientSend, Dhcp.ClientSend.declineOrRelease] at hdr)


end DhcpEngineSend
