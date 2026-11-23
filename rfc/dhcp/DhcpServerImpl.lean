import DhcpServerImplCounter
import DhcpServerProofs

/-!
# A total server meets `ServerImplOk`

A step function for the server of `DhcpServerRun` (192.0.2.1, a one-hour
default lease, no configured parameters, no vendor or class information it
interprets) that meets every clause of `ServerImplOk`.

The server reads each request through the fields it may not ignore: it
computes `cfg.effectiveRequest req` (RFC 2131 §2: reserved 'flags' bits
"ignored by servers"; RFC 2132 §8.4, §9.13: vendor information and class
identifiers it does not interpret "MUST ignore"), decides its answer and its
new database from that alone, and then writes the answer to `req`, copying
the request's reserved bits into the reply as Table 3 requires ('flags' from
client). Its decisions:

* DHCPDISCOVER, DHCPREQUEST: an answer that meets every rule when one exists
  (an offer, an acknowledgement or a negative acknowledgement, chosen), else
  silence (§4.2);
* DHCPINFORM: a DHCPACK that meets every rule when one exists, chosen without
  looking at the binding database (§3.4 "MUST NOT check for an existing
  lease"), else silence;
* DHCPDECLINE: marks the address not available (§4.3.3);
* DHCPRELEASE: marks the binding released (§4.3.4).

The choices make it a model, not an implementation. What carries the proof
is that an answer for one request meets every rule for any other that differs
only in ignored fields, once its reserved bits are copied and its two 'flags'
octets rewritten (`replyOk_transfer`, `patch_decode`); so the answer to a
request and to its ignored-field variant mean the same reply, as the ignore
clause demands. The model answers the DHCPDISCOVER of `DhcpRun`
(`implServer_offers`).
-/

namespace Dhcp

namespace Run

/-! ## Rewriting the 'flags' octets of a datagram -/

/-- The high 'flags' octet for BROADCAST bit `bc` and reserved bits `f`
(RFC 2131 Figure 2). -/
def flagsHi (bc : Bool) (f : UInt16) : UInt8 := UInt8.ofNat ((if bc then 128 else 0) + f.toNat / 256)

/-- The low 'flags' octet for reserved bits `f`. -/
def flagsLo (f : UInt16) : UInt8 := UInt8.ofNat (f.toNat % 256)

/-- `b` with octets 10 and 11 set to `hi` and `lo`. -/
def setFlags (b : Bytes) (hi lo : UInt8) : Bytes := b.take 10 ++ [hi, lo] ++ b.drop 12

/-- The datagram `b` of message `m`, with reserved bits `f`. -/
def patchB (m : Message) (b : Bytes) (f : UInt16) : Bytes :=
  setFlags b (flagsHi m.broadcast f) (flagsLo f)

theorem setFlags_length {b : Bytes} (hl : 12 ≤ b.length) (hi lo : UInt8) :
    (setFlags b hi lo).length = b.length := by
  simp [setFlags]; omega

theorem setFlags_byte {b : Bytes} (hl : 12 ≤ b.length) (hi lo : UInt8) {i : Nat} (hi' : i < 10) :
    byteAt (setFlags b hi lo) i = byteAt b i := by
  simp only [setFlags, byteAt, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi']

theorem setFlags_drop12 {b : Bytes} (hl : 12 ≤ b.length) (hi lo : UInt8) :
    (setFlags b hi lo).drop 12 = b.drop 12 := by
  unfold setFlags
  exact List.drop_left' (by simp; omega)

theorem setFlags_byte10 {b : Bytes} (hl : 12 ≤ b.length) (hi lo : UInt8) :
    byteAt (setFlags b hi lo) 10 = hi := by
  simp only [setFlags, byteAt, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_take, show min 10 b.length = 10 by omega, Nat.sub_self]
  rfl

theorem setFlags_byte11 {b : Bytes} (hl : 12 ≤ b.length) (hi lo : UInt8) :
    byteAt (setFlags b hi lo) 11 = lo := by
  simp only [setFlags, byteAt, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_take, show min 10 b.length = 10 by omega]
  rfl

theorem flags_read (bc : Bool) (f : UInt16) (hf : f.toNat < 32768) :
    decide (128 ≤ (flagsHi bc f).toNat) = bc ∧
      UInt16.ofNat (((flagsHi bc f).toNat % 128) * 256 + (flagsLo f).toNat) = f := by
  have hd : f.toNat / 256 < 128 := by omega
  have hhi : (flagsHi bc f).toNat = (if bc then 128 else 0) + f.toNat / 256 := by
    simp only [flagsHi]
    cases bc
    · simp; omega
    · simp; omega
  have hlo : (flagsLo f).toNat = f.toNat % 256 := by simp [flagsLo]
  rw [hhi, hlo]
  constructor
  · cases bc
    · simp; omega
    · simp
  · apply UInt16.toNat.inj
    rw [UInt16.toNat_ofNat']
    cases bc <;> simp <;> omega

/-- Rewriting the 'flags' octets of a datagram that reads as `rd` to reserved
bits `f` (below 2^15) gives a datagram that reads as `rd` with reserved bits
`f`: same instances, same deviations. -/
theorem patch_decode {b : Bytes} {rd : Reading} (h : decode b = .ok rd) (f : UInt16)
    (hf : f.toNat < 32768) :
    decode (patchB rd.msg b f) = .ok { rd with msg := { rd.msg with reservedFlags := f } } := by
  have hl : 12 ≤ b.length := by have := decode_ok_facts h; unfold lenOk optionsOffset at this; omega
  have hc := decode_congr b (patchB rd.msg b f) rd h (setFlags_length hl _ _)
    (setFlags_byte hl _ _ (by decide)) (setFlags_byte hl _ _ (by decide))
    (setFlags_byte hl _ _ (by decide)) (setFlags_byte hl _ _ (by decide))
    (setFlags_byte hl _ _ (by decide)) (setFlags_byte hl _ _ (by decide))
    (by unfold word32 patchB
        rw [setFlags_byte hl _ _ (show 4 < 10 by decide), setFlags_byte hl _ _ (show 4 + 1 < 10 by decide),
          setFlags_byte hl _ _ (show 4 + 2 < 10 by decide),
          setFlags_byte hl _ _ (show 4 + 3 < 10 by decide)])
    (setFlags_drop12 hl _ _)
  rw [hc]
  unfold patchB
  rw [setFlags_byte10 hl, setFlags_byte11 hl, (flags_read _ f hf).1, (flags_read _ f hf).2]

theorem patch_length {b : Bytes} {rd : Reading} (h : decode b = .ok rd) (f : UInt16) :
    (patchB rd.msg b f).length = b.length := by
  have hl : 12 ≤ b.length := by have := decode_ok_facts h; unfold lenOk optionsOffset at this; omega
  exact setFlags_length hl _ _

theorem patch_conforms {b : Bytes} {m : Message} (h : Conforms b m) (f : UInt16)
    (hf : f.toNat < 32768) : Conforms (patchB m b f) { m with reservedFlags := f } := by
  obtain ⟨rd, hd, rfl, hdev⟩ := h
  exact ⟨_, patch_decode hd f hf, rfl, hdev⟩


/-! ## Requests that differ only in ignored fields -/

/-- `r'` differs from `r` at most in its reserved 'flags' bits and in options
43 and 60 (vendor information and class identifier), the fields
`ServerConfig.effectiveRequest` may drop. -/
def Sim (r r' : Message) : Prop :=
  r' = { r with reservedFlags := r'.reservedFlags, opts := r'.opts } ∧
    ∀ c, c ≠ 43 → c ≠ 60 → r'.opts c = r.opts c

theorem Sim.symm {r r' : Message} (h : Sim r r') : Sim r' r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun c a b => (h2 c a b).symm⟩
  cases r; cases r'
  simp only [Message.mk.injEq] at h1 ⊢
  simp_all

theorem sim_effective (cfg : ServerConfig) (r : Message) : Sim r (cfg.effectiveRequest r) := by
  refine ⟨rfl, fun c h43 h60 => ?_⟩
  simp [ServerConfig.effectiveRequest, h43, h60]

section SimFacts

variable {r r' : Message} (h : Sim r r')
include h

theorem Sim.field {α : Type} (f : Message → α)
    (hf : ∀ g o, f { r with reservedFlags := g, opts := o } = f r) : f r' = f r := by
  rw [h.1]; exact hf _ _

theorem Sim.op : r'.op = r.op := h.field _ fun _ _ => rfl
theorem Sim.htype : r'.htype = r.htype := h.field _ fun _ _ => rfl
theorem Sim.hlen : r'.hlen = r.hlen := h.field _ fun _ _ => rfl
theorem Sim.xid : r'.xid = r.xid := h.field _ fun _ _ => rfl
theorem Sim.broadcast : r'.broadcast = r.broadcast := h.field _ fun _ _ => rfl
theorem Sim.ciaddr : r'.ciaddr = r.ciaddr := h.field _ fun _ _ => rfl
theorem Sim.giaddr : r'.giaddr = r.giaddr := h.field _ fun _ _ => rfl
theorem Sim.chaddr : r'.chaddr = r.chaddr := h.field _ fun _ _ => rfl
theorem Sim.hwAddr : r'.hwAddr = r.hwAddr := h.field _ fun _ _ => rfl

theorem Sim.opts {c : UInt8} (h43 : c ≠ 43 := by decide) (h60 : c ≠ 60 := by decide) :
    r'.opts c = r.opts c := h.2 c h43 h60

theorem Sim.value {c : UInt8} (h43 : c ≠ 43 := by decide) (h60 : c ≠ 60 := by decide) :
    r'.value c = r.value c := by
  unfold Message.value; rw [h.opts h43 h60]

theorem Sim.msgType : r'.msgType = r.msgType := by unfold Message.msgType; rw [h.value]
theorem Sim.serverId : r'.serverId = r.serverId := by
  unfold Message.serverId Message.addrOpt; rw [h.value]
theorem Sim.requestedIp : r'.requestedIp = r.requestedIp := by
  unfold Message.requestedIp Message.addrOpt; rw [h.value]
theorem Sim.u16Opt57 : r'.u16Opt 57 = r.u16Opt 57 := by unfold Message.u16Opt; rw [h.value]
theorem Sim.durationOpt51 : r'.durationOpt 51 = r.durationOpt 51 := by unfold Message.durationOpt; rw [h.value]
theorem Sim.has {c : UInt8} (h43 : c ≠ 43 := by decide) (h60 : c ≠ 60 := by decide) :
    r'.has c = r.has c := by unfold Message.has; rw [h.opts h43 h60]
theorem Sim.prl : r'.prl = r.prl := by unfold Message.prl; rw [h.opts]
theorem Sim.requests : r'.requests = r.requests := by
  funext c; unfold Message.requests; rw [h.prl]
theorem Sim.key : r'.key = r.key := by
  unfold Message.key; rw [h.opts, h.htype, h.hwAddr]
theorem Sim.isInitRebootRequest : r'.isInitRebootRequest = r.isInitRebootRequest := by
  unfold Message.isInitRebootRequest; rw [h.msgType, h.has, h.has, h.ciaddr]
theorem Sim.requestAddr : r'.requestAddr = r.requestAddr := by
  unfold Message.requestAddr; rw [h.ciaddr, h.requestedIp]
theorem Sim.netOf (iface : IPv4) : netOf r' iface = netOf r iface := by
  unfold Dhcp.netOf; rw [h.msgType, h.ciaddr, h.giaddr]
theorem Sim.cfgKey (cfg : ServerConfig) (iface : IPv4) : cfg.key r' iface = cfg.key r iface := by
  unfold ServerConfig.key; rw [h.netOf iface, h.key]

end SimFacts

/-! ## Answers written to another request -/

/-- The same kind of answer, to request `r`. -/
def _root_.Dhcp.ServerSend.withReq : ServerSend → Message → ServerSend
  | .offer _, r => .offer r
  | .ackRequest _, r => .ackRequest r
  | .ackInform _, r => .ackInform r
  | .nak _, r => .nak r

@[simp] theorem withReq_req (s : ServerSend) (r : Message) : (s.withReq r).req = r := by
  cases s <;> rfl
@[simp] theorem withReq_reqType (s : ServerSend) (r : Message) : (s.withReq r).reqType = s.reqType := by
  cases s <;> rfl
@[simp] theorem withReq_type (s : ServerSend) (r : Message) : (s.withReq r).type = s.type := by
  cases s <;> rfl
/-- The option rules of Table 3 for an answer to `r`: the same, but for the
'client identifier', which the answer carries when the request does (RFC
6842 §3). -/
theorem withReq_rule (s : ServerSend) (r : Message) (h61 : r.has 61 = s.req.has 61) (c : UInt8) :
    serverOptionRule (s.withReq r) c = serverOptionRule s c := by
  cases s <;> simp only [ServerSend.withReq, ServerSend.req] at h61 ⊢ <;> unfold serverOptionRule <;>
    simp only [ServerSend.req, h61] <;> rfl
theorem withReq_withReq (s : ServerSend) (r : Message) (h : s.req = r) (r' : Message) :
    (s.withReq r').withReq r = s := by
  cases s <;> simp_all [ServerSend.withReq, ServerSend.req]

/-- An answer meeting the send rules for `r` meets them for `r'`, written to
`r'` with reserved bits `f` (either zero per §2 or copied from `r'` per Table 3). -/
theorem sendMust_transfer_to {self : IPv4 → Prop} {r r' : Message} (hs : Sim r r') {s : ServerSend}
    (hsr : s.req = r) {m : Message} {f : UInt16} (hf : f = 0 ∨ f = r'.reservedFlags)
    (h : ServerSendMust self s m) :
    ServerSendMust self (s.withReq r') { m with reservedFlags := f } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  subst hsr
  refine ⟨?_, h2, ?_, ?_, h5, ?_, h7, ?_, ?_, by rw [withReq_req]; exact hf, ?_, ?_, ?_, ?_,
    fun c => by rw [withReq_rule _ _ (by rw [hs.has])]; exact h15 c, ?_, h17, ?_⟩
  · simpa [hs.msgType] using h1
  · simpa [hs.htype] using h3
  · simpa [hs.hlen] using h4
  · simpa [hs.xid] using h6
  · cases s <;> simpa [ServerSend.withReq, ServerSend.req, hs.ciaddr] using h8
  · cases s <;> simp only [ServerSend.withReq, ServerSend.req, hs.requestAddr] at h9 ⊢ <;> exact h9
  · cases s <;> simpa [ServerSend.withReq, ServerSend.req, hs.giaddr, hs.broadcast] using h11
  · simpa [hs.giaddr] using h12
  · simpa [hs.chaddr] using h13
  · rw [withReq_type]; exact h14
  · intro id hid; rw [withReq_req, hs.opts] at hid; exact h16 id hid
  · cases s <;> exact h18

/-- An answer meeting the send rules for `r` meets them for `r'`, written to
`r'` with the reserved bits of `r'` copied (Table 3). -/
theorem sendMust_transfer {self : IPv4 → Prop} {r r' : Message} (hs : Sim r r') {s : ServerSend}
    (hsr : s.req = r) {m : Message} (h : ServerSendMust self s m) :
    ServerSendMust self (s.withReq r') { m with reservedFlags := r'.reservedFlags } :=
  sendMust_transfer_to hs hsr (Or.inr rfl) h


theorem withFlags_self (m : Message) (f : UInt16) (h : m.reservedFlags = f) :
    { m with reservedFlags := f } = m := by
  cases m; simp_all

theorem bytesMust_transfer {r r' : Message} (hs : Sim r r') {s : ServerSend} (hsr : s.req = r)
    {b : Bytes} {m : Message} (hc : Conforms b m) {f : UInt16} (hf : f.toNat < 32768)
    (h : ServerBytesMust s b) : ServerBytesMust (s.withReq r') (patchB m b f) := by
  obtain ⟨rd, hd, rfl, _⟩ := hc
  have hp := patch_decode hd f hf
  refine ⟨fun rd' hd' h1 h3 => ?_, ?_⟩
  · rw [hp] at hd'
    cases hd'
    exact h.1 rd hd h1 h3
  · have h2 := h.2
    rw [withReq_req, hs.u16Opt57, patch_length hd, ← hsr]
    exact h2

theorem inOrder_patch {b : Bytes} {rd : Reading} (hd : decode b = .ok rd) {f : UInt16}
    (hf : f.toNat < 32768) (l : List UInt8) :
    InRequestedOrder l (patchB rd.msg b f) ↔ InRequestedOrder l b := by
  have hp := patch_decode hd f hf
  constructor
  · intro h rd' hd'
    rw [hd] at hd'
    cases hd'
    have := h _ hp
    exact this
  · intro h rd' hd'
    rw [hp] at hd'
    cases hd'
    have := h _ hd
    exact this

theorem orderMust_transfer {r r' : Message} (hs : Sim r r') {s : ServerSend} (hsr : s.req = r)
    {m : Message} {b : Bytes} (hc : Conforms b m)
    (hf' : r'.reservedFlags.toNat < 32768)
    (h : ServerOrderMust s m b) :
    ServerOrderMust (s.withReq r') { m with reservedFlags := r'.reservedFlags }
      (patchB m b r'.reservedFlags) := by
  intro l hl hn ⟨b2, hc2, hb2, ho2⟩
  rw [withReq_req, hs.prl, ← hsr] at hl
  obtain ⟨rd, hd, rfl, _⟩ := hc
  have hfm : rd.msg.reservedFlags.toNat < 32768 := decode_reserved_lt hd
  refine h l hl (fun hio => hn ((inOrder_patch hd hf' (normalizePrl l)).2 hio)) ?_
  obtain ⟨rd2, hd2, hm2, hdev2⟩ := hc2
  have e : { rd.msg with reservedFlags := r'.reservedFlags } = rd2.msg := hm2.symm
  refine ⟨patchB rd2.msg b2 rd.msg.reservedFlags, ?_, ?_, ?_⟩
  · have := patch_conforms ⟨rd2, hd2, rfl, hdev2⟩ rd.msg.reservedFlags hfm
    have e2 : { rd2.msg with reservedFlags := rd.msg.reservedFlags } = rd.msg := by
      rw [← e]
    rw [e2] at this
    exact this
  · have := bytesMust_transfer hs.symm (withReq_req s r') ⟨rd2, hd2, rfl, hdev2⟩ hfm hb2
    rwa [withReq_withReq s _ hsr] at this
  · exact (inOrder_patch hd2 hfm (normalizePrl l)).2 ho2


/-- The parameter rules (§4.3.1) for an answer to `r` hold for it written to
`r'`: the alternatives they compare it with correspond one to one, by copying
reserved bits and rewriting 'flags' octets. -/
theorem paramsMust_transfer {self : IPv4 → Prop} {r r' : Message} (hs : Sim r r')
    {s : ServerSend} (hsr : s.req = r) {want : UInt8 → Option Bytes} {m : Message}
    (hm : m.reservedFlags = 0 ∨ m.reservedFlags = r.reservedFlags)
    (hfm : m.reservedFlags.toNat < 32768)
    (h : ServerParamsMust self want s m) :
    ServerParamsMust self want (s.withReq r') { m with reservedFlags := r'.reservedFlags } := by
  have h61 : r'.has 61 = r.has 61 := hs.has
  cases s with
  | nak q => trivial
  | offer q | ackRequest q | ackInform q =>
    simp only [ServerSend.req] at hsr
    subst hsr
    obtain ⟨p1, p2, p3⟩ := h
    refine ⟨fun c hc hw hcond => ?_, fun c v hc hw => p2 c v hc hw, ?_⟩
    · simp only [ServerSend.withReq, ServerSend.req, hs.requests] at hcond
      exact p1 c hc hw hcond
    · intro m4 he halt1 halt2 hopts hsel hsend htimes haddr henc
      have hsend5 := sendMust_transfer_to hs.symm (withReq_req _ r') hm hsend
      simp only [ServerSend.withReq] at hsend5
      obtain ⟨b4, hc4, hb4⟩ := henc
      have hb5 := bytesMust_transfer hs.symm (withReq_req _ r') hc4 hfm hb4
      simp only [ServerSend.withReq] at hb5
      have := p3 { m4 with reservedFlags := m.reservedFlags }
        (by cases m; cases m4; simp only [Message.mk.injEq] at he ⊢; simp_all) halt1 halt2
        (fun c h1 h2 => by
          have := hopts c h1 h2
          rwa [withReq_rule _ _ (by simpa [ServerSend.req] using h61)] at this)
        hsel hsend5 htimes haddr ⟨_, patch_conforms hc4 _ hfm, hb5⟩
      simp only [ServerSend.withReq, ServerSend.req, hs.requests] at this ⊢
      exact this


/-! ## A whole reply, written to another request -/

theorem configured_sim {r r' : Message} (hs : Sim r r') (binding : Option Binding) (net : IPv4)
    (c : UInt8) : cfg.configured binding net r' c = cfg.configured binding net r c := by
  unfold ServerConfig.configured
  rw [hs.key]
  cases r'.opts 60 <;> cases r.opts 60 <;> rfl

theorem later_sim {r r' : Message} (hs : Sim r r') (binding : Option Binding) (net : IPv4)
    (c : UInt8) : cfg.later binding net r' c = cfg.later binding net r c := by
  unfold ServerConfig.later
  rw [hs.key]
  cases r'.opts 60 <;> cases r.opts 60 <;> rfl

theorem selectOk_sim {r r' : Message} (hs : Sim r r') (binding : Option Binding) (net : IPv4)
    (want : UInt8 → Option Bytes) :
    cfg.SelectOk binding net r' want ↔ cfg.SelectOk binding net r want := by
  unfold ServerConfig.SelectOk ServerConfig.choices
  simp only [hs.requests, configured_sim hs, later_sim hs]

/-- The answer `x`, written to request `r'`: the same kind of answer, the
reserved bits of `r'` copied (Table 3), the 'flags' octets rewritten. -/
def retarget (r' : Message) (x : ServerSend × Message × Bytes × Dest) :
    ServerSend × Message × Bytes × Dest :=
  (x.1.withReq r', { x.2.1 with reservedFlags := r'.reservedFlags },
    patchB x.2.1 x.2.2.1 r'.reservedFlags, x.2.2.2)

/-- A reply that meets every rule for `r` meets every rule for `r'`, written
to `r'`, when the two differ only in fields the server ignores. -/
theorem replyOk_transfer {self : IPv4 → Prop} {iface : IPv4} {db : ServerDb} {r r' : Message}
    (hs : Sim r r') {x : ServerSend × Message × Bytes × Dest} (hx : x.1.req = r)
    (hf' : r'.reservedFlags.toNat < 32768)
    (h : ServerReplyOk self cfg iface db r x) : ServerReplyOk self cfg iface db r' (retarget r' x) := by
  obtain ⟨s, m, b, d⟩ := x
  obtain ⟨⟨want, hsel, hc, hsend, htimes, hparams, hbytes, horder, haddr⟩, hdest, hsize, hfit, hsrc,
    hsid⟩ := h
  simp only at hx
  have hm : m.reservedFlags = 0 ∨ m.reservedFlags = r.reservedFlags := by
    have := hsend.2.2.2.2.2.2.2.2.2.1
    rwa [hx] at this
  have hfm : m.reservedFlags.toNat < 32768 := by
    obtain ⟨rd, hd, rfl, _⟩ := hc
    exact decode_reserved_lt hd
  have hlen : (patchB m b r'.reservedFlags).length = b.length := by
    obtain ⟨rd, hd, rfl, _⟩ := hc
    exact patch_length hd _
  refine ⟨⟨want, ?_, patch_conforms hc _ hf', sendMust_transfer hs hx hsend, htimes,
    paramsMust_transfer hs hx hm hfm hparams, bytesMust_transfer hs hx hc hf' hbytes,
    orderMust_transfer hs hx hc hf' horder, ?_⟩, ?_, ?_, ?_, hsrc, ?_⟩
  · simp only [retarget]
    cases s <;> simp only [ServerSend.withReq, ServerSend.req] at hx hsel ⊢ <;> subst hx <;>
      rw [hs.netOf] <;> first | exact (selectOk_sim hs _ _ _).2 hsel |
        (rw [hs.cfgKey]; exact (selectOk_sim hs _ _ _).2 hsel)
  · cases s <;> exact haddr
  · simp only [retarget]
    cases s <;> simp only [ServerSend.withReq, ServerSend.req] at hx hdest ⊢ <;> subst hx <;>
      unfold ReplyDestOk at hdest ⊢ <;> simp only [ServerSend.req] at hdest ⊢ <;>
      simp only [hs.giaddr, hs.ciaddr, hs.broadcast, hs.hwAddr] <;> exact hdest
  · simp only [retarget]
    unfold DatagramSizeOk at hsize ⊢
    rw [hlen]; exact hsize
  · simp only [retarget]
    rw [hlen, hs.u16Opt57]; exact hfit
  · simp only [retarget]
    rw [hs.netOf]; exact hsid

/-- For a DHCPINFORM the reply rules do not look at the binding database
(§3.4 "MUST NOT check for an existing lease"). -/
theorem replyOk_inform_db {self : IPv4 → Prop} {iface : IPv4} {db db' : ServerDb} {r : Message}
    {x : ServerSend × Message × Bytes × Dest} (hx : x.1 = .ackInform r) :
    ServerReplyOk self cfg iface db r x ↔ ServerReplyOk self cfg iface db' r x := by
  obtain ⟨s, m, b, d⟩ := x
  simp only at hx
  subst hx
  exact Iff.rfl


theorem offerLease_sim {r r' : Message} (hs : Sim r r') {db : ServerDb} {now : Nat} {iface : IPv4}
    {m : Message} {f : UInt16} (h : OfferLeaseMust cfg db now iface r m) :
    OfferLeaseMust cfg db now iface r' { m with reservedFlags := f } := by
  unfold OfferLeaseMust at h ⊢
  rw [hs.durationOpt51, hs.cfgKey]
  exact h

theorem ackCommits_sim {r r' : Message} (hs : Sim r r') {db db' : ServerDb} {now : Nat}
    {iface : IPv4} {m : Message} {f : UInt16} (h : AckCommits cfg db db' now iface r m) :
    AckCommits cfg db db' now iface r' { m with reservedFlags := f } := by
  unfold AckCommits at h ⊢
  simp only [hs.cfgKey, hs.netOf, hs.ciaddr]
  exact h

/-- A step that answers `r` with `(s, m)` is allowed for `r'`, answering with
`(s, m)` written to `r'`, when the two differ only in ignored fields. -/
theorem step_transfer {self : IPv4 → Prop} {now : Nat} {iface : IPv4} {db db' : ServerDb}
    {r r' : Message} (hs : Sim r r') {s : ServerSend} {m : Message} (hsr : s.req = r)
    (h : ServerStep self cfg now iface db r (some (s, m)) db') :
    ServerStep self cfg now iface db r' (some (s.withReq r', { m with reservedFlags := r'.reservedFlags }))
      db' := by
  unfold ServerStep at h ⊢
  simp only [hs.op, hs.msgType, hs.cfgKey, hs.netOf, hs.has (c := 54), hs.serverId,
    hs.isInitRebootRequest, hs.requestedIp] at h ⊢
  revert h
  cases r.op with
  | bootReply => intro h; exact absurd h.1 (by simp)
  | bootRequest =>
  cases r.msgType with
  | none => intro h; exact absurd h.1 (by simp)
  | some t =>
  cases t with
  | discover =>
    rintro ⟨hsame, h0 | ⟨m0, heq, hsub, hpool, hmay, hlease⟩⟩
    · cases h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨hsame, Or.inr ⟨_, rfl, hsub, hpool, hmay, offerLease_sim hs hlease⟩⟩
  | request =>
    cases h54 : r.has 54
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rintro ⟨h1, h0 | ⟨m0, heq, hsame⟩ | ⟨m0, heq, hrec, hack⟩⟩
      · cases h0.1
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨fun a b c => absurd (h1 a b c) (by simp), Or.inr (Or.inl ⟨_, rfl, hsame⟩)⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨fun a b c => absurd (h1 a b c) (by simp), Or.inr (Or.inr ⟨_, rfl, hrec, ackCommits_sim hs hack⟩)⟩
    · simp only [↓reduceIte]
      cases r.serverId with
      | some sid =>
        rintro ⟨h1, h2⟩
        refine ⟨fun hself => ?_, fun hn => absurd (h2 hn).1 (by simp)⟩
        rcases h1 hself with ⟨h0, _⟩ | ⟨m0, heq, hsame⟩ | ⟨m0, heq, hack⟩
        · cases h0
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inr (Or.inl ⟨_, rfl, hsame⟩)
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact Or.inr (Or.inr ⟨_, rfl, ackCommits_sim hs hack⟩)
      | none =>
        rintro ⟨h0, _⟩
        cases h0
  | inform =>
    rintro ⟨hsame, ⟨h0, _⟩ | ⟨m0, heq⟩⟩
    · cases h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨hsame, Or.inr ⟨_, rfl⟩⟩
  | decline | release | offer | ack | nak => intro h; cases h.1


/-- The kind of answer an allowed step sends names the request it answers. -/
theorem step_reply_req {self : IPv4 → Prop} {now : Nat} {iface : IPv4} {db db' : ServerDb}
    {r : Message} {s : ServerSend} {m : Message}
    (h : ServerStep self cfg now iface db r (some (s, m)) db') : s.req = r := by
  unfold ServerStep at h
  simp only at h
  revert h
  cases r.op with
  | bootReply => intro h; exact absurd h.1 (by simp)
  | bootRequest =>
  cases r.msgType with
  | none => intro h; exact absurd h.1 (by simp)
  | some t =>
  have key : ∀ k : ServerSend, (∃ m0, some (s, m) = some (k, m0)) → k.req = r → s.req = r := by
    rintro k ⟨m0, heq⟩ hk
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rw [heq.1]; exact hk
  cases t with
  | discover =>
    rintro ⟨_, h0 | ⟨m0, heq, _⟩⟩
    · cases h0
    · exact key _ ⟨m0, heq⟩ rfl
  | request =>
    cases h54 : r.has 54
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rintro ⟨_, ⟨h0, _⟩ | ⟨m0, heq, _⟩ | ⟨m0, heq, _⟩⟩
      · cases h0
      · exact key _ ⟨m0, heq⟩ rfl
      · exact key _ ⟨m0, heq⟩ rfl
    · simp only [↓reduceIte]
      cases r.serverId with
      | some sid =>
        rintro ⟨h1, h2⟩
        by_cases hself : self sid
        · rcases h1 hself with ⟨h0, _⟩ | ⟨m0, heq, _⟩ | ⟨m0, heq, _⟩
          · cases h0
          · exact key _ ⟨m0, heq⟩ rfl
          · exact key _ ⟨m0, heq⟩ rfl
        · exact absurd (h2 hself).1 (by simp)
      | none =>
        rintro ⟨h0, _⟩
        cases h0
  | inform =>
    rintro ⟨_, ⟨h0, _⟩ | ⟨m0, heq⟩⟩
    · cases h0
    · exact key _ ⟨m0, heq⟩ rfl
  | decline | release | offer | ack | nak => intro h; exact absurd h.1 (by simp)

/-- A whole correct step that answers `r` gives a whole correct step that
answers `r'`, written to `r'`. -/
theorem stepOk_transfer {self : IPv4 → Prop} {now : Nat} {iface : IPv4} {db db' : ServerDb}
    {r r' : Message} (hs : Sim r r') (hf' : r'.reservedFlags.toNat < 32768)
    {x : ServerSend × Message × Bytes × Dest}
    (h : ServerStepOk self cfg now iface db r (some x) db') :
    ServerStepOk self cfg now iface db r' (some (retarget r' x)) db' := by
  have hx : x.1.req = r := step_reply_req h.1
  exact ⟨step_transfer hs hx h.1, fun y hy => by
    cases hy; exact replyOk_transfer hs hx hf' (h.2 x rfl)⟩

/-! ## The server -/

/-- An empty binding database: what a DHCPINFORM answer is decided against
(§3.4: the server "MUST NOT check for an existing lease"). -/
def emptyDb : ServerDb := ⟨fun _ => none, fun _ => False, fun _ => none, fun _ => none⟩

open Classical in
/-- The server's decision on the request as it reads it (`e`, the request
without the fields it ignores): an answer and a new database. -/
noncomputable def serverDecision (now : Nat) (iface : IPv4) (db : ServerDb) (e : Message) :
    Option (ServerSend × Message × Bytes × Dest) × ServerDb :=
  match e.op, e.msgType with
  | .bootRequest, some .discover | .bootRequest, some .request =>
    if h : ∃ p : (ServerSend × Message × Bytes × Dest) × ServerDb,
        ServerStepOk self cfg now iface db e (some p.1) p.2 then
      (some (Classical.choose h).1, (Classical.choose h).2)
    else (none, db)
  | .bootRequest, some .inform =>
    if h : ∃ x : ServerSend × Message × Bytes × Dest,
        x.1 = .ackInform e ∧ ServerReplyOk self cfg iface emptyDb e x then
      (some (Classical.choose h), db)
    else (none, db)
  | .bootRequest, some .decline => (none, declined self now db (cfg.key e iface) e)
  | .bootRequest, some .release => (none, released self db (cfg.key e iface) e)
  | _, _ => (none, db)

/-- The server: decide on the request without its ignored fields, then
write the answer to the request itself. -/
noncomputable def implServer (_ : Unit) (now : Nat) (iface : IPv4) (db : ServerDb) (req : Message) :
    Option (ServerSend × Message × Bytes × Dest) × ServerDb :=
  let out := serverDecision now iface db (cfg.effectiveRequest req)
  (out.1.map (retarget req), out.2)


/-! ## It meets `ServerImplOk` -/

theorem decline_ok {self : IPv4 → Prop} {now : Nat} {iface : IPv4} (db : ServerDb) {req : Message}
    (hop : req.op = .bootRequest) (hmt : req.msgType = some .decline) :
    ServerStepOk self cfg now iface db req none (declined self now db (cfg.key req iface) req) := by
  classical
  refine ⟨?_, fun _ hx => by cases hx⟩
  unfold ServerStep; rw [hop, hmt]
  refine ⟨rfl, ?_⟩
  cases hs : req.serverId with
  | none => unfold declined; rw [hs]; exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ?_, fun hn => by unfold declined; rw [hs]; simp [hn, ServerDb.sameLeases]⟩
    unfold declined; rw [hs]
    simp only [hself, ↓reduceIte]
    refine ⟨fun _ => trivial, fun _ => trivial, ?_, fun k' hk => by simp [hk]⟩
    cases hb : db.binding (cfg.key req iface) with
    | none => simp
    | some b =>
      dsimp only
      split
      · right; simp
      · simp

theorem release_ok {self : IPv4 → Prop} {now : Nat} {iface : IPv4} (db : ServerDb) {req : Message}
    (hop : req.op = .bootRequest) (hmt : req.msgType = some .release) :
    ServerStepOk self cfg now iface db req none (released self db (cfg.key req iface) req) := by
  classical
  refine ⟨?_, fun _ hx => by cases hx⟩
  unfold ServerStep; rw [hop, hmt]
  refine ⟨rfl, ?_⟩
  cases hs : req.serverId with
  | none => unfold released; rw [hs]; exact ⟨rfl, rfl, rfl⟩
  | some sid =>
    refine ⟨fun hself => ?_, fun hn => by unfold released; rw [hs]; simp [hn, ServerDb.sameLeases]⟩
    unfold released; rw [hs]
    simp only [hself, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, fun k' hk => by simp [hk]⟩
    cases hb : db.binding (cfg.key req iface) with
    | none => simp
    | some b =>
      dsimp only
      split
      · right; simp
      · simp

theorem other_ok {self : IPv4 → Prop} {now : Nat} {iface : IPv4} (db : ServerDb) {req : Message}
    (h : ServerStep self cfg now iface db req none db) :
    ServerStepOk self cfg now iface db req none db := ⟨h, fun _ hx => by cases hx⟩

/-- The server meets `ServerImplOk`. -/
theorem implServer_ok : ServerImplOk self cfg implServer := by
  refine ⟨⟨()⟩, ?_, ?_, ?_⟩
  · intro st now iface db req ⟨pb, rd, hd, hm⟩
    have hfr : req.reservedFlags.toNat < 32768 := hm ▸ decode_reserved_lt hd
    unfold implServer serverDecision
    dsimp only
    have hes : Sim (cfg.effectiveRequest req) req := (sim_effective cfg req).symm
    have hfe : (cfg.effectiveRequest req).reservedFlags.toNat < 32768 := by
      simp [ServerConfig.effectiveRequest]
    have hope : (cfg.effectiveRequest req).op = req.op := rfl
    have hmte : (cfg.effectiveRequest req).msgType = req.msgType := hes.msgType.symm
    generalize cfg.effectiveRequest req = e at hes hfe hope hmte
    cases hop : req.op with
    | bootReply =>
      rw [hop] at hope
      simp only [hope]
      exact other_ok db (by unfold ServerStep; rw [hop]; exact ⟨rfl, rfl, rfl, rfl⟩)
    | bootRequest =>
    rw [hop] at hope
    cases hmt : req.msgType with
    | none =>
      rw [hmt] at hmte
      simp only [hope, hmte]
      exact other_ok db (by unfold ServerStep; rw [hop, hmt]; exact ⟨rfl, rfl, rfl, rfl⟩)
    | some t =>
    rw [hmt] at hmte
    cases t with
    | discover | request =>
      simp only [hope, hmte]
      split
      · rename_i h
        exact stepOk_transfer hes hfr (Classical.choose_spec h)
      · first
          | exact discover_silence_allowed self cfg now iface db req hop hmt
          | exact request_silence_allowed self cfg now iface db req hop hmt
    | inform =>
      simp only [hope, hmte]
      split
      · rename_i h
        obtain ⟨hx1, hx2⟩ := Classical.choose_spec h
        generalize Classical.choose h = x at hx1 hx2
        have hreq : x.1.req = e := by rw [hx1]; rfl
        have hok := replyOk_transfer (db := db) hes hreq hfr ((replyOk_inform_db hx1).1 hx2)
        refine ⟨?_, fun y hy => by cases hy; exact hok⟩
        unfold ServerStep; rw [hop, hmt]
        refine ⟨⟨rfl, rfl, rfl⟩, Or.inr ⟨(retarget req x).2.1, ?_⟩⟩
        simp only [Option.map_some, retarget, hx1, ServerSend.withReq]
      · rename_i h
        refine ⟨?_, fun _ hx => by cases hx⟩
        unfold ServerStep; rw [hop, hmt]
        refine ⟨⟨rfl, rfl, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
        rintro ⟨x, hx1, hx2⟩
        apply h
        refine ⟨retarget e x, by simp only [retarget, hx1, ServerSend.withReq], ?_⟩
        have hreq : x.1.req = req := by rw [hx1]; rfl
        exact (replyOk_inform_db (by simp only [retarget, hx1, ServerSend.withReq])).1
          (replyOk_transfer hes.symm hreq hfe hx2)
    | decline =>
      simp only [hope, hmte, Option.map_none]
      have e1 : declined self now db (cfg.key e iface) e =
          declined self now db (cfg.key req iface) req := by
        unfold declined; rw [hes.serverId, hes.cfgKey, hes.requestedIp]
      rw [e1]
      exact decline_ok db hop hmt
    | release =>
      simp only [hope, hmte, Option.map_none]
      have e1 : released self db (cfg.key e iface) e = released self db (cfg.key req iface) req := by
        unfold released; rw [hes.serverId, hes.cfgKey, hes.ciaddr]
      rw [e1]
      exact release_ok db hop hmt
    | offer | ack | nak =>
      simp only [hope, hmte, Option.map_none]
      exact other_ok db (by unfold ServerStep; rw [hop, hmt]; exact ⟨rfl, rfl, rfl, rfl⟩)
  · intro st now iface db a b _ _ heq
    unfold implServer
    dsimp only
    rw [heq]
    refine ⟨?_, rfl, rfl, rfl⟩
    cases (serverDecision now iface db (cfg.effectiveRequest b)).1 with
    | none => rfl
    | some x => rfl
  · intro st now iface db db' req _ hmt
    unfold implServer serverDecision
    dsimp only
    have hmte : (cfg.effectiveRequest req).msgType = some .inform :=
      ((sim_effective cfg req).msgType).trans hmt
    generalize cfg.effectiveRequest req = e at hmte
    rw [hmte]
    cases e.op with
    | bootReply => rfl
    | bootRequest =>
      dsimp only
      split <;> rfl


open Examples in
/-- The server does the work: to the DHCPDISCOVER of `DhcpRun`, from the
empty database, it sends a DHCPOFFER. -/
theorem implServer_offers :
    ∃ m b d, (implServer () 0 iface db0 discoverMessage).1 = some (.offer discoverMessage, m, b, d) := by
  have hsim := sim_effective cfg discoverMessage
  have hex : ∃ p : (ServerSend × Message × Bytes × Dest) × ServerDb,
      ServerStepOk self cfg 0 iface db0 (cfg.effectiveRequest discoverMessage) (some p.1) p.2 :=
    ⟨(_, db0), stepOk_transfer hsim (by simp [ServerConfig.effectiveRequest])
      server_offers⟩
  have hop : (cfg.effectiveRequest discoverMessage).op = .bootRequest := rfl
  have hmt : (cfg.effectiveRequest discoverMessage).msgType = some .discover := by
    rw [hsim.msgType]; decide +kernel
  have hspec := Classical.choose_spec hex
  unfold implServer serverDecision
  dsimp only
  generalize cfg.effectiveRequest discoverMessage = e at hex hop hmt hspec
  simp only [hop, hmt]
  split
  swap
  · rename_i hn; exact absurd hex hn
  generalize Classical.choose hex = p at hspec
  obtain ⟨⟨s, m, b, d⟩, db'⟩ := p
  have hstep := hspec.1
  unfold ServerStep at hstep
  simp only [hop, hmt] at hstep
  rcases hstep.2 with h0 | ⟨m0, heq, _⟩
  · cases h0
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨_, _, _, rfl⟩

#print axioms patch_decode
#print axioms implServer_offers
#print axioms implServer_ok
#print axioms stepOk_transfer
#print axioms step_transfer
#print axioms replyOk_transfer
#print axioms paramsMust_transfer
#print axioms orderMust_transfer
#print axioms sendMust_transfer

end Run

end Dhcp
