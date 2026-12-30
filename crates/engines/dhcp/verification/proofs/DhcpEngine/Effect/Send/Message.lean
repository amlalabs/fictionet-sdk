import DhcpEngine.Effect.Client.Message

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpAddress (broadcast)
open core.net.ip_addr (Ipv4Addr)

namespace DhcpEngineSend

variable {B M O Q V W S : Type _}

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
    (sendToMessage cfg vals s).serverId = s.server_id.map ipOf := by
  cases h : s.server_id with
  | none =>
    simp [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some srv =>
    simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk]
    simpa [specBytes, List.length_map, srv.octets.property] using congrArg Option.some
      (word32_octets srv)

private theorem sendToMessage_requestedIp (cfg : ClientConfig)
    (vals : List U8) (s : Send) :
    (sendToMessage cfg vals s).requestedIp = s.requested_ip.map ipOf := by
  cases h : s.requested_ip with
  | none =>
    simp [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h]
  | some ip =>
    simp only [Dhcp.Message.requestedIp, Dhcp.Message.addrOpt, Dhcp.Message.value, sendToMessage, h,
      Option.map_some, Dhcp.kindOf, Dhcp.Kind.decode, Dhcp.Kind.lengthOk]
    simpa [specBytes, List.length_map, ip.octets.property] using congrArg Option.some
      (word32_octets ip)

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendMust`
(RFC 2131 §2, §3, §4.3.2 Table 4, §4.4 Table 5). -/
theorem message_client_send_must
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hoffer : ∀ xid server address, kind = .Select xid server address →
      offer.serverId = some (ipOf server) ∧
      offer.yiaddr = ipOf address ∧
      offer.xid = u32Of xid)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendMust (⟨self.config.htype.bv⟩) (specBytes (hwOf self.config))
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  rw [message_eq coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind,
    Result.ok.injEq] at hmsg
  subst hmsg
  unfold messageOf
  obtain ⟨hhlen, hhwAddr⟩ := sendToMessage_hwAddr self.config vals _
  have hmt := sendToMessage_msgType self.config vals (expectedSend self (DhcpEffect.elapsedOf self.now self.started_at) kind)
  have hsid := sendToMessage_serverId self.config vals (expectedSend self (DhcpEffect.elapsedOf self.now self.started_at) kind)
  have hrip := sendToMessage_requestedIp self.config vals (expectedSend self (DhcpEffect.elapsedOf self.now self.started_at) kind)
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl,
      ⟨rfl, rfl, rfl, ⟨ipOf_unspecified, hmt, ?_, trivial⟩⟩⟩⟩
    intro c
    simp only [Dhcp.clientOptionRule, kindToClientSend, Dhcp.ClientSend.declineOrRelease,
      Dhcp.Message.has, sendToMessage, expectedSend, Bool.false_eq_true, ↓reduceIte]
    generalize c.toNat = n
    split <;> trivial
  | Select xid server address =>
    obtain ⟨hsid_o, hyi_o, hxid_o⟩ := hoffer xid server address rfl
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨ipOf_unspecified, hmt, ?_, ?_⟩⟩⟩⟩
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
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨ipOf_unspecified, hmt, ?_, ?_⟩⟩⟩⟩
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
    refine ⟨rfl, rfl, hhlen, ⟨hhwAddr, rfl, rfl, ⟨rfl, rfl, rfl, ⟨ipOf_unspecified, hmt, ?_, ?_⟩⟩⟩⟩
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

private theorem hostAddress_ne_broadcast (a : Ipv4Addr)
    (h : Dhcp.hostAddress (ipOf a) = true) : a ≠ broadcast := by
  intro heq
  subst heq
  rw [ipOf_broadcast] at h
  exact absurd h (by decide)

/-- Helper: `knownDest` is either `limitedBroadcast` (with `linkBroadcast = true`)
or equals `known_server` (a host address, with `linkBroadcast = false`). -/
private theorem knownDest_ok (known_tried : Bool) (known_server : Option Ipv4Addr)
    (hknown : ∀ a, known_server = some a → Dhcp.hostAddress (ipOf a) = true) :
    (ipOf (knownDest known_tried known_server) = Dhcp.limitedBroadcast ∧
      decide (knownDest known_tried known_server = broadcast) = true) ∨
    (∃ a, known_server.map ipOf = some a ∧ Dhcp.hostAddress a = true ∧
      ipOf (knownDest known_tried known_server) = a ∧
      decide (knownDest known_tried known_server = broadcast) = false) := by
  unfold knownDest
  cases known_tried with
  | true =>
    left
    exact ⟨ipOf_broadcast, decide_eq_true rfl⟩
  | false =>
    cases known_server with
    | none =>
      left
      exact ⟨ipOf_broadcast, decide_eq_true rfl⟩
    | some s =>
      right
      have hh := hknown s rfl
      have hne := hostAddress_ne_broadcast s hh
      exact ⟨ipOf s, rfl, hh, ⟨rfl, decide_eq_false hne⟩⟩

/-- `selectDest` falls back to `broadcast` on retransmissions after `known_tried`. -/
theorem selectDest_fallback (tries : U64) (discover_destination : Ipv4Addr)
    (ht : tries > 1#u64) :
    selectDest tries true discover_destination = broadcast := by
  simp [selectDest, ht]

/-- If `discover_destination` is `broadcast` or the configured `known_server`,
then so is `selectDest`. -/
theorem selectDest_known_or_broadcast (tries : U64) (known_tried : Bool)
    (known_server : Option Ipv4Addr) (discover_destination : Ipv4Addr)
    (hdisc : discover_destination = broadcast ∨ known_server = some discover_destination) :
    selectDest tries known_tried discover_destination = broadcast ∨
    known_server = some (selectDest tries known_tried discover_destination) := by
  unfold selectDest
  split
  · left; rfl
  · exact hdisc

/-- Every message built by `Client.message` satisfies `Dhcp.ClientDestOk`
(RFC 2131 §3.1 step 3, §4.1, §4.3.2, §4.4.1–§4.4.4). -/
theorem message_client_dest_ok
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hsrv : ∀ a s, (kind = .Renew a s ∨ kind = .Release a s) → ipOf s ≠ Dhcp.limitedBroadcast)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientDestOk (kindToClientSend self offer kind)
      (self.config.known_server.map ipOf) (sendToDest send) := by
  rw [message_eq coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind,
    Result.ok.injEq] at hmsg
  subst hmsg
  unfold messageOf
  cases kind with
  | Discover =>
    refine ⟨rfl, rfl, knownDest_ok self.known_tried self.config.known_server hknown,
      congrArg some ipOf_unspecified⟩
  | Select xid server address =>
    refine ⟨rfl, rfl, ?_, ⟨?_, congrArg some ipOf_unspecified⟩⟩
    · intro hbcast
      simp only [sendToDest, expectedSend, decide_eq_true_eq]
      exact (ipOf_eq_limitedBroadcast _).mp hbcast
    · intro hnbcast
      simp only [sendToDest, expectedSend, decide_eq_false_iff_not]
      exact mt (ipOf_eq_limitedBroadcast _).mpr hnbcast
  | Reboot address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown,
      congrArg some ipOf_unspecified⟩
  | Renew address server =>
    exact ⟨rfl, rfl, decide_eq_false (mt (ipOf_eq_limitedBroadcast server).mpr
      (hsrv address server (Or.inl rfl))), rfl⟩
  | Rebind address =>
    exact ⟨rfl, ⟨ipOf_broadcast, rfl⟩, rfl⟩
  | Inform address =>
    exact ⟨rfl, knownDest_ok self.known_tried self.config.known_server hknown, rfl⟩
  | Decline address server =>
    exact ⟨rfl, ⟨ipOf_broadcast, rfl⟩, congrArg some ipOf_unspecified⟩
  | Release address server =>
    exact ⟨rfl, rfl, decide_eq_false (mt (ipOf_eq_limitedBroadcast server).mpr
      (hsrv address server (Or.inr rfl))), rfl⟩

/-- Every message built by `Client.message` satisfies `Dhcp.ClientSendShould`:
BROADCAST bit per §4.1, option 56 ('message') per Table 5, option 57 ('maximum
DHCP message size') on DISCOVER/REQUEST per §3.5, and no lease-time codes
(51, 58, 59) in INFORM's PRL when `!self.discover_sent` per §4.4.3. -/
theorem message_client_send_should
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hinform : ∀ a, kind = .Inform a → self.discover_sent = false)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.ClientSendShould (needsBroadcastFor self.config kind)
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  rw [message_eq coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind,
    Result.ok.injEq] at hmsg
  subst hmsg
  unfold messageOf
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
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : List U8)
    (hmsg : Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send) :
    Dhcp.VendorClassShould (self.config.vendor_class.map (fun sp => specBytes (spanOctets vals sp)))
      (kindToClientSend self offer kind)
      (sendToMessage self.config vals send) := by
  rw [message_eq coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind,
    Result.ok.injEq] at hmsg
  subst hmsg
  unfold messageOf
  cases kind <;> intro hdr
  all_goals first
    | rfl
    | (simp [kindToClientSend, Dhcp.ClientSend.declineOrRelease] at hdr)


end DhcpEngineSend
