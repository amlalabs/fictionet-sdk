import DhcpServerRun
import DhcpDecodeExact

/-!
# Why `ServerImplOk` ranges over received requests and an inhabited state

`ServerImplOk` was first stated over every `Message` value and every state
type. Against that form (commit ee433ad383) two counterexamples were proved:
any step function over an empty state type met it, and no step function over
an inhabited state type met it for the server of `DhcpServerRun`. The second
came from this pair of requests:

* the DHCPINFORM `informMsg`, which the server can answer from any database
  with a DHCPACK that meets every rule (`inform_reply_ok`), so §4.3.5 requires
  an answer;
* the same request with reserved 'flags' bits 0x8000 (`informHigh`), which no
  reply can answer (`informHigh_no_reply`): Table 3 copies the bits into the
  reply, and no datagram reads with reserved bits at or above 2^15
  (`decode_reserved_lt`; RFC 2131 Figure 2 has 15 reserved bits).

The two differ only in bits the server must ignore (§2), so the ignore clause
forced the same answer to both. `informHigh` is never received
(`informHigh_not_received`), and the rules bind the server on what it
receives, so the clauses now range over received requests; and the state type
must be inhabited (`serverImplOk_empty_state`).
-/

namespace Dhcp

namespace Run

open Examples

/-- A DHCPINFORM from 192.0.2.10, an address configured by other means
(§3.4, Table 5: 'ciaddr' the client's network address). -/
def informMsg : Message :=
  { discoverMessage with ciaddr := 0xC000020A, broadcast := false, opts := collect [(53, [8])] }

/-- The DHCPACK to it: no lease time (§4.3.5 "MUST NOT send a lease
expiration time"), the server identifier. -/
def informAck : Message :=
  { informMsg with op := .bootReply, opts := collect [(53, [5]), (54, [192, 0, 2, 1])] }

def informAckBytes : Bytes :=
  [2, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 0, 0, 192, 0, 2, 10] ++ List.replicate 12 0 ++
    [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0 ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 255]

/-- §4.3.5: "directly to the address given in the 'ciaddr' field". -/
def informDest : Dest := ⟨some 0xC0000201, 0xC000020A, clientPort, false, none, 20⟩

set_option maxRecDepth 4096 in
theorem informAck_conforms : Conforms informAckBytes informAck := by
  refine ⟨⟨informAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

set_option maxRecDepth 4096 in
theorem informAckBytes_length : informAckBytes.length = 250 := rfl

theorem inform_opts : informMsg.opts 55 = none ∧ informMsg.opts 60 = none ∧
    informMsg.opts 61 = none ∧ informMsg.u16Opt 57 = none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem informAck_send_must : ServerSendMust self (.ackInform informMsg) informAck := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, trivial, Or.inl rfl, ?_,
    rfl, rfl, by decide +kernel, ?_, ?_, ⟨0xC0000201, by decide +kernel, rfl⟩, trivial⟩
  · show (if (false && informMsg.giaddr != 0) = true then _ else _)
    exact rfl
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change informMsg.opts 61 = some id at h
    rw [inform_opts.2.2.1] at h
    cases h

theorem informAck_times : ServerTimesMust informAck := by
  have h51 : informAck.durationOpt 51 = none := by decide +kernel
  have h58 : informAck.durationOpt 58 = none := by decide +kernel
  unfold ServerTimesMust
  simp only [h51, h58, Option.map_none]
  intro a b ha
  cases ha

theorem informAck_bytes : ServerBytesMust (.ackInform informMsg) informAckBytes := by
  refine ⟨fun rd hd h1 _ => ?_, ?_⟩
  · obtain ⟨rd', hd', hm, _⟩ := informAck_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · simp only [ServerSend.req, inform_opts.2.2.2, informAckBytes_length, ipUdpHeaders]
    decide

theorem informAck_order : ServerOrderMust (.ackInform informMsg) informAck informAckBytes := by
  intro l hl
  change informMsg.opts 55 = some l at hl
  rw [inform_opts.1] at hl
  cases hl

theorem informAck_no_config : ∀ c, isConfigParam c = true → informAck.has c = false := by
  intro c hc
  by_cases h53 : c = 53
  · subst h53; exact absurd hc (by decide)
  · by_cases h54 : c = 54
    · subst h54; exact absurd hc (by decide)
    · unfold Message.has informAck collect
      simp [Ne.symm h53, Ne.symm h54]

/-- The server of `DhcpServerRun` can answer `informMsg`, from any database:
a DHCPACK sent to 'ciaddr' meets every reply rule. -/
theorem inform_reply_ok (db : ServerDb) :
    ServerReplyOk self cfg iface db informMsg
      (.ackInform informMsg, informAck, informAckBytes, informDest) := by
  refine ⟨⟨fun _ => none, select_none _ rfl _ inform_opts.1 inform_opts.2.1, informAck_conforms,
      informAck_send_must, informAck_times,
      params_none _ _ (fun h => (by cases h)) inform_opts.1 informAck_no_config, informAck_bytes,
      informAck_order, trivial⟩, ⟨by decide, rfl, rfl, rfl⟩, ?_, ?_, ⟨0xC0000201, rfl, rfl⟩,
    ⟨0xC0000201, by decide +kernel, trivial⟩⟩
  · unfold DatagramSizeOk; rw [informAckBytes_length]; decide
  · rw [inform_opts.2.2.2, informAckBytes_length]; decide

/-- The same DHCPINFORM with reserved flag bits 0x8000, bits the server must
ignore (RFC 2131 §2). -/
def informHigh : Message := { informMsg with reservedFlags := 0x8000 }

theorem informHigh_same : cfg.effectiveRequest informHigh = cfg.effectiveRequest informMsg := rfl

/-- No reply to `informHigh` that copies its 0x8000 reserved bits meets
the wire rules: no datagram reads with reserved bits at or above 2^15. -/
theorem informHigh_copy_no_reply (db : ServerDb) (x : ServerSend × Message × Bytes × Dest)
    (_hx : x.1 = .ackInform informHigh) (hcopy : x.2.1.reservedFlags = informHigh.reservedFlags) :
    ¬ ServerReplyOk self cfg iface db informHigh x := by
  intro h
  obtain ⟨⟨_, _, ⟨rd, hd, hm, _⟩, _, _⟩, _⟩ := h
  have hlt := decode_reserved_lt hd
  rw [hm, hcopy] at hlt
  exact absurd hlt (by decide)

/-- `informHigh` is never received: no datagram reads as it
(`decode_reserved_lt`). This is why the ignore clause of `ServerImplOk`
ranges over received requests. -/
theorem informHigh_not_received : ¬ ∃ b rd, decode b = .ok rd ∧ rd.msg = informHigh := by
  rintro ⟨b, rd, hd, hm⟩
  have := decode_reserved_lt hd
  rw [hm] at this
  exact absurd this (by decide)

/-- A server with no state to be in does not meet `ServerImplOk`. -/
theorem serverImplOk_empty_state (self' : IPv4 → Prop) (cfg' : ServerConfig)
    (step : Empty → Nat → IPv4 → ServerDb → Message →
      Option (ServerSend × Message × Bytes × Dest) × ServerDb) :
    ¬ ServerImplOk self' cfg' step :=
  fun h => h.1.elim (fun st => st.elim)

#print axioms inform_reply_ok
#print axioms informHigh_copy_no_reply
#print axioms serverImplOk_empty_state
#print axioms informHigh_not_received

end Run

end Dhcp
