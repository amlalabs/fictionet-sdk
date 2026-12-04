import DhcpRun
import DhcpConformsCheck

/-!
# A server that offers and acknowledges, meeting every server rule

The server side of the exchange in `DhcpRun`: server 192.0.2.1, with an
empty binding database and no configured parameters, answers the client's
DHCPDISCOVER with the DHCPOFFER of 192.0.2.10 (`server_offers`), and the
client's DHCPREQUEST with the DHCPACK, committing the binding
(`server_acks`). Each reply is given with its octets and addressing, and each
step meets `ServerStepOk`: the step is allowed, and the reply meets every
server MUST on the message, its encoding, its parameters and where it goes.
`dora_exchange` puts the two sides together: the messages each side sends are
the ones the other receives, and the client ends BOUND.
-/

namespace Dhcp

namespace Run

open Examples

/-- Server 192.0.2.1 on the client's subnet, with no configured parameters,
a one-hour default lease, and authority over its addresses. -/
def cfg : ServerConfig where
  explicit _ := none
  recognizesHostParameter _ := false
  perClient _ _ := none
  perClass _ _ := none
  perSubnet _ _ := none
  pool _ _ := True
  subnetOf a := a &&& 0xFFFFFF00
  subnetMask _ := 0xFFFFFF00
  reachable _ _ := True
  understandsClass _ := false
  understandsVendor _ := false
  canUnicast _ _ := true
  defaultLease := .seconds 3600
  authority _ := True

/-- The server's own address. -/
def self : IPv4 → Prop := fun a => a = 0xC0000201

def iface : IPv4 := 0xC0000201

/-- The server's database before the exchange: no bindings, no address
marked not available. -/
def db0 : ServerDb := ⟨fun _ => none, fun _ => False, fun _ => none, fun _ => none⟩

/-- The binding the DHCPACK commits: 192.0.2.10 for one hour from time 0 on
the server's clock (seconds), with the parameters the DHCPACK carries. -/
def binding : Binding := ⟨0xC000020A, some 3600, none, none, ack.opts, false⟩

/-- The database after the DHCPACK. -/
def db1 : ServerDb :=
  { db0 with binding := fun k => if k = cfg.key request iface then some binding else none }

/-- The reply addressing: from 192.0.2.1 to 0xffffffff, 'DHCP client' port,
link-layer broadcast (§4.1, the client set the BROADCAST bit). -/
def replyDest : Dest := ⟨some 0xC0000201, limitedBroadcast, clientPort, true, none, 20⟩

/-- A BOOTREPLY header for the client of `DhcpRun` with 'yiaddr'
192.0.2.10. -/
def replyHeader : Bytes :=
  [2, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 128, 0] ++ [0, 0, 0, 0] ++ [192, 0, 2, 10] ++
    List.replicate 8 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0

def offerBytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 255]

def ackBytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 255]

theorem offer_conforms : Conforms offerBytes offer :=
  conforms_of_check (by decide +kernel)

theorem ack_conforms : Conforms ackBytes ack :=
  conforms_of_check (by decide +kernel)

/-- No parameter is selected: the client requests none, and the server is
configured with none (§4.3.1). -/
theorem select_none (b : Option Binding) (hb : b = none) (req : Message)
    (hprl : req.opts 55 = none) (h60 : req.opts 60 = none) :
    cfg.SelectOk b (netOf req iface) req (fun _ => none) := by
  intro c
  subst hb
  have hr : req.requests c = false := by simp [Message.requests, Message.prl, hprl]
  simp [ServerConfig.choices, hr, ServerConfig.later, cfg, h60]

theorem params_none (s : ServerSend) (m : Message) (hs : s ≠ .nak s.req)
    (hprl : s.req.opts 55 = none)
    (hno : ∀ c, isConfigParam c = true → m.has c = false) :
    ServerParamsMust self (fun _ => none) s m := by
  unfold ServerParamsMust
  split
  · rename_i r; exact absurd rfl hs
  · refine ⟨fun c hc _ _ => hno c hc, fun c v _ h => (by cases h), ?_⟩
    intro m' _ _ _ _ _ _ _ _ _
    simp [carried]

theorem discover_opts : discoverMessage.opts 55 = none ∧ discoverMessage.opts 60 = none ∧
    discoverMessage.opts 61 = none ∧ discoverMessage.u16Opt 57 = none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem request_opts : request.opts 55 = none ∧ request.opts 60 = none ∧
    request.opts 61 = none ∧ request.u16Opt 57 = none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem offerBytes_length : offerBytes.length = 256 := by decide +kernel

theorem ackBytes_length : ackBytes.length = 256 := by decide +kernel

/-! ## The DHCPOFFER -/

theorem offer_send_must : ServerSendMust self (.offer discoverMessage) offer := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, Or.inl rfl, rfl, rfl, rfl,
    by decide +kernel, ?_, ?_, ⟨0xC0000201, by decide +kernel, rfl⟩, by decide +kernel⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change discoverMessage.opts 61 = some id at h
    rw [discover_opts.2.2.1] at h
    cases h

theorem offer_times : ServerTimesMust offer := by
  have h51 : offer.durationOpt 51 = some (.seconds 3600) := by decide +kernel
  have h58 : offer.durationOpt 58 = none := by decide +kernel
  have h59 : offer.durationOpt 59 = none := by decide +kernel
  unfold ServerTimesMust
  simp only [h51, h58, h59, Option.map_none, Option.getD_none]
  left
  decide

theorem offer_address : ServerAddressMust (.offer discoverMessage) offer := by
  simp only [ServerAddressMust]
  decide +kernel

theorem offer_bytes : ServerBytesMust (.offer discoverMessage) offerBytes := by
  refine ⟨fun rd hd h1 _ => ?_, ?_⟩
  · obtain ⟨rd', hd', hm, _⟩ := offer_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · simp only [ServerSend.req, discover_opts.2.2.2, offerBytes_length, ipUdpHeaders]
    decide

theorem offer_order : ServerOrderMust (.offer discoverMessage) offer offerBytes := by
  intro l hl
  change discoverMessage.opts 55 = some l at hl
  rw [discover_opts.1] at hl
  cases hl

theorem offer_dest : ReplyDestOk cfg.canUnicast (.offer discoverMessage) offer replyDest := by
  unfold ReplyDestOk
  have hg : discoverMessage.giaddr = 0 := rfl
  have hc : discoverMessage.ciaddr = 0 := rfl
  have hb : discoverMessage.broadcast = true := rfl
  simp only [ServerSend.req, hg, hc, hb, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

theorem offer_size : DatagramSizeOk offerBytes replyDest := by
  unfold DatagramSizeOk
  rw [offerBytes_length]
  decide

theorem offer_fits : offerBytes.length + replyDest.ipHeaderLength + 8 ≤
    ((discoverMessage.u16Opt 57).map UInt16.toNat).getD 576 := by
  rw [discover_opts.2.2.2, offerBytes_length]
  decide

theorem offer_no_config : ∀ c, isConfigParam c = true → offer.has c = false := by
  intro c hc
  by_cases h53 : c = 53
  · subst h53; exact absurd hc (by decide)
  · by_cases h54 : c = 54
    · subst h54; exact absurd hc (by decide)
    · by_cases h51 : c = 51
      · subst h51; exact absurd hc (by decide)
      · unfold Message.has offer collect
        simp [Ne.symm h53, Ne.symm h54, Ne.symm h51]

theorem offer_reply_ok : ServerReplyOk self cfg iface db0 discoverMessage
    (.offer discoverMessage, offer, offerBytes, replyDest) := by
  -- The size bound is stated with the tuple's projections; reduce them so
  -- the bound is compared as written, not by evaluating the octets' length.
  refine ⟨⟨fun _ => none, select_none _ rfl _ discover_opts.1 discover_opts.2.1,
      offer_conforms, offer_send_must, offer_times,
      params_none _ _ (fun h => (by cases h)) discover_opts.1 offer_no_config, offer_bytes,
      offer_order, offer_address⟩,
    offer_dest, offer_size, ?_, ⟨0xC0000201, rfl, rfl⟩,
    ⟨0xC0000201, by decide +kernel, trivial⟩⟩
  dsimp only
  exact offer_fits

/-- The server answers the client's DHCPDISCOVER with the DHCPOFFER of
192.0.2.10, and the step meets every server rule. -/
theorem server_offers : ServerStepOk self cfg 0 iface db0 discoverMessage
    (some (.offer discoverMessage, offer, offerBytes, replyDest)) db0 := by
  refine ⟨?_, fun x hx => by cases hx; exact offer_reply_ok⟩
  unfold ServerStep
  rw [show discoverMessage.op = .bootRequest from rfl,
    show discoverMessage.msgType = some .discover by decide +kernel]
  refine ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨offer, rfl, by unfold ServerConfig.onSubnet; decide +kernel, Or.inl trivial,
    ⟨id, fun k' _ b hb => ?_⟩, ?_⟩⟩
  · simp [ServerDb.active, db0] at hb
  · refine ⟨.seconds 3600, by decide +kernel, fun _ => ?_⟩
    simp [ServerDb.active, db0, cfg, durLe]

/-! ## The DHCPACK -/

theorem ack_send_must : ServerSendMust self (.ackRequest request) ack := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, by decide +kernel, Or.inl rfl,
    rfl, rfl, rfl, by decide +kernel, ?_, ?_, ⟨0xC0000201, by decide +kernel, rfl⟩,
    by decide +kernel⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change request.opts 61 = some id at h
    rw [request_opts.2.2.1] at h
    cases h

theorem ack_times : ServerTimesMust ack := by
  have h51 : ack.durationOpt 51 = some (.seconds 3600) := by decide +kernel
  have h58 : ack.durationOpt 58 = none := by decide +kernel
  have h59 : ack.durationOpt 59 = none := by decide +kernel
  unfold ServerTimesMust
  simp only [h51, h58, h59, Option.map_none, Option.getD_none]
  left
  decide

theorem ack_address : ServerAddressMust (.ackRequest request) ack := by
  simp only [ServerAddressMust]
  decide +kernel

theorem ack_bytes : ServerBytesMust (.ackRequest request) ackBytes := by
  refine ⟨fun rd hd h1 _ => ?_, ?_⟩
  · obtain ⟨rd', hd', hm, _⟩ := ack_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · simp only [ServerSend.req, request_opts.2.2.2, ackBytes_length, ipUdpHeaders]
    decide

theorem ack_order : ServerOrderMust (.ackRequest request) ack ackBytes := by
  intro l hl
  change request.opts 55 = some l at hl
  rw [request_opts.1] at hl
  cases hl

theorem ack_dest : ReplyDestOk cfg.canUnicast (.ackRequest request) ack replyDest := by
  unfold ReplyDestOk
  have hg : request.giaddr = 0 := rfl
  have hc : request.ciaddr = 0 := rfl
  have hb : request.broadcast = true := rfl
  simp only [ServerSend.req, hg, hc, hb, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

theorem ack_size : DatagramSizeOk ackBytes replyDest := by
  unfold DatagramSizeOk
  rw [ackBytes_length]
  decide

theorem ack_fits : ackBytes.length + replyDest.ipHeaderLength + 8 ≤
    ((request.u16Opt 57).map UInt16.toNat).getD 576 := by
  rw [request_opts.2.2.2, ackBytes_length]
  decide

theorem ack_no_config : ∀ c, isConfigParam c = true → ack.has c = false := by
  intro c hc
  by_cases h53 : c = 53
  · subst h53; exact absurd hc (by decide)
  · by_cases h54 : c = 54
    · subst h54; exact absurd hc (by decide)
    · by_cases h51 : c = 51
      · subst h51; exact absurd hc (by decide)
      · unfold Message.has ack collect
        simp [Ne.symm h53, Ne.symm h54, Ne.symm h51]

theorem ack_reply_ok : ServerReplyOk self cfg iface db0 request
    (.ackRequest request, ack, ackBytes, replyDest) := by
  -- The size bound is stated with the tuple's projections; reduce them so
  -- the bound is compared as written, not by evaluating the octets' length.
  refine ⟨⟨fun _ => none, select_none _ rfl _ request_opts.1 request_opts.2.1,
      ack_conforms, ack_send_must, ack_times,
      params_none _ _ (fun h => (by cases h)) request_opts.1 ack_no_config, ack_bytes, ack_order,
      ack_address⟩,
    ack_dest, ack_size, ?_, ⟨0xC0000201, rfl, rfl⟩,
    ⟨0xC0000201, by decide +kernel, trivial⟩⟩
  dsimp only
  exact ack_fits

/-- The server answers the client's DHCPREQUEST, which names it, with the
DHCPACK of 192.0.2.10, committing the binding (§3.1 step 4), and the step
meets every server rule. -/
theorem server_acks : ServerStepOk self cfg 0 iface db0 request
    (some (.ackRequest request, ack, ackBytes, replyDest)) db1 := by
  refine ⟨?_, fun x hx => by cases hx; exact ack_reply_ok⟩
  unfold ServerStep
  rw [show request.op = .bootRequest from rfl,
    show request.msgType = some .request by decide +kernel]
  dsimp only
  rw [show request.has 54 = true by decide +kernel,
    show request.serverId = some 0xC0000201 by decide +kernel]
  simp only [↓reduceIte]
  refine ⟨fun _ => Or.inr (Or.inr ⟨ack, rfl, ?_⟩), fun h => absurd rfl h⟩
  refine ⟨by unfold ServerConfig.onSubnet; decide +kernel, Or.inl trivial, ⟨id, fun k' _ b hb => ?_⟩,
    ⟨binding, by simp [db1], rfl, rfl, rfl, ⟨.seconds 3600,
    by decide +kernel, by simp [relTo, durLe, binding]⟩, fun c v _ h => (by simp [binding, h]),
    fun h => absurd (show request.ciaddr = 0 from rfl) h, fun h => absurd trivial h,
    fun _ h => absurd trivial h⟩, rfl, rfl, fun k' hk => ?_⟩
  · simp [ServerDb.active, db0] at hb
  · left; simp [db1, db0, hk]

/-! ## The whole exchange -/

/-- The whole exchange: the server's replies are the messages the client's
correct run receives, the client's messages are the requests the server's
correct steps answer, and the client ends BOUND with the lease of
192.0.2.10. -/
theorem dora_exchange :
    ServerStepOk self cfg 0 iface db0 discoverMessage
      (some (.offer discoverMessage, offer, offerBytes, replyDest)) db0 ∧
    ServerStepOk self cfg 0 iface db0 request
      (some (.ackRequest request, ack, ackBytes, replyDest)) db1 ∧
    ClientRunOk 1 [2, 0, 0, 0, 0, 1] none src pol id run ∧ ClientRandomMust pol id ∧
    run.map (fun r => r.out.map (·.2.1)) = [[discoverMessage], [], [request], []] ∧
    run.map (·.e) = [.boot none 0, .recv offer false 0, .select offer 0,
      .recv ack false 300] ∧
    (run.getLast?.map (·.s')).map (·.phase) = some .bound ∧
    (run.getLast?.map (·.s')).bind (·.lease) = some lease :=
  ⟨server_offers, server_acks, dora_run_ok, pol_random, rfl, rfl, rfl, rfl⟩

#print axioms server_offers
#print axioms server_acks
#print axioms dora_exchange

end Run

end Dhcp
