import DhcpEngine.Lemmas.Server.Encode
import DhcpEngine.Lemmas.Server.Step

/-! # Reading a reply the server built

The facts every reply contract reads off `replyMsg`, the message the fixed
fields and the draft's options describe: its option lookups (`optsOf`), its
message type and server identifier, its header fields against the request
(`ReqOf`), and its destination (`reply::destination` against
`ReplyDestOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerStep

namespace DhcpServerReplyMsg

/-! ## Octets and words -/

theorem word32_wordBytes (x : UInt32) : Dhcp.word32 (DhcpHostDefaults.wordBytes x) 0 = x := by
  apply UInt32.toNat.inj
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have e : ∀ y : UInt8, (show Wire.Byte from ⟨y.toBitVec⟩).val = y.toNat := fun _ => rfl
  have e2 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by simp
  simp only [Dhcp.word32, Dhcp.be32, Dhcp.byteAt, DhcpHostDefaults.wordBytes, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Wire.beNat,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, e, e2, UInt32.toNat_ofNat']
  omega

theorem ip_toNat (x : U32) : (ip x).toNat = x.val := DhcpEngineValues.u32_ofNat_toNat x

theorem ip_inj {x y : U32} (h : ip x = ip y) : x = y := by
  have := congrArg UInt32.toNat h
  rw [ip_toNat, ip_toNat] at this
  exact UScalar.eq_of_val_eq this

theorem ip_eq_zero (x : U32) : ip x = 0 ↔ x = 0#u32 := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have := congrArg UInt32.toNat h
    rw [ip_toNat] at this
    simpa using this
  · rintro rfl; rfl

theorem oct_inj {x y : U8} (h : oct x = oct y) : x = y := by
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat h
  exact this

theorem octs_inj {l l' : List U8} (h : octs l = octs l') : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [octs]
  | cons x xs ih =>
    cases l' with
    | nil => simp [octs] at h
    | cons y ys =>
      simp only [octs, List.map_cons, List.cons.injEq] at h
      rw [oct_inj h.1, ih h.2]

/-! ## Option lookups -/

theorem optsOf_nil (c : UInt8) : optsOf [] c = none := rfl

theorem optsOf_cons (p : U8 × List U8) (l : List (U8 × List U8)) (c : UInt8) :
    optsOf (p :: l) c = if oct p.1 = c then some (octs p.2) else optsOf l c := by
  simp only [optsOf, List.find?_cons]
  by_cases h : oct p.1 = c
  · simp [h]
  · have hb : (oct p.1 == c) = false := by simpa using h
    simp [hb, h]

theorem optsOf_append (l l' : List (U8 × List U8)) (c : UInt8) :
    optsOf (l ++ l') c = (optsOf l c).or (optsOf l' c) := by
  induction l with
  | nil => simp [optsOf_nil]
  | cons p l ih =>
    rw [List.cons_append, optsOf_cons, optsOf_cons, ih]
    split <;> simp

theorem optsOf_none (l : List (U8 × List U8)) (c : UInt8) (h : ∀ p ∈ l, oct p.1 ≠ c) :
    optsOf l c = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [optsOf_cons, ite_eq_right (h p List.mem_cons_self)]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem optsOf_isSome (l : List (U8 × List U8)) (c : UInt8) :
    (optsOf l c).isSome = true ↔ ∃ p ∈ l, oct p.1 = c := by
  induction l with
  | nil => simp [optsOf_nil]
  | cons p l ih =>
    rw [optsOf_cons]
    by_cases h : oct p.1 = c
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      exact ⟨p, List.mem_cons_self, h⟩
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨q, hq, hqc⟩; exact ⟨q, Or.inr hq, hqc⟩
      · rintro ⟨q, hq | hq, hqc⟩
        · subst hq; exact absurd hqc h
        · exact ⟨q, hq, hqc⟩

/-- The option a code appears once in the pairs with. -/
theorem optsOf_unique (l : List (U8 × List U8)) (code : U8) (v : List U8)
    (hmem : (code, v) ∈ l) (hnd : (l.map Prod.fst).Nodup) :
    optsOf l (oct code) = some (octs v) := by
  induction l with
  | nil => cases hmem
  | cons p l ih =>
    rw [optsOf_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · subst h; simp
    · have hne : oct p.1 ≠ oct code := by
        intro he
        exact hnd.1 ⟨(code, v), h, (oct_inj he).symm⟩
      rw [ite_eq_right hne]
      exact ih h hnd.2

/-! ## The reply's message type and server identifier -/

theorem kind53 : Dhcp.kindOf 53 = some .messageType := rfl
theorem kind54 : Dhcp.kindOf 54 = some .addr := rfl

theorem msgType_of (msg : Dhcp.Message) (t : U8) (mt : Dhcp.MessageType)
    (h : msg.opts 53 = some [oct t]) (ht : Dhcp.MessageType.ofCode t.val = some mt) :
    msg.msgType = some mt := by
  have ht' : (oct t).toNat = t.val := rfl
  simp only [Dhcp.Message.msgType, Dhcp.Message.value, h, kind53, Dhcp.Kind.decode,
    Dhcp.Kind.lengthOk, Dhcp.byteAt]
  simp [ht', ht]

theorem serverId_of (msg : Dhcp.Message) (w : List U8) (own : U32)
    (h : msg.opts 54 = some (octs w)) (hw : octs w = DhcpHostDefaults.wordBytes (ip own)) :
    msg.serverId = some (ip own) := by
  simp only [Dhcp.Message.serverId, Dhcp.Message.addrOpt, Dhcp.Message.value, h, kind54, hw,
    Dhcp.Kind.decode]
  have hl : (DhcpHostDefaults.wordBytes (ip own)).length = 4 := rfl
  simp [Dhcp.Kind.lengthOk, hl, word32_wordBytes]

/-! ## Option rules (RFC 2131 Table 3) -/

/-- The codes whose rule is MUST. -/
theorem rule_must (s : Dhcp.ServerSend) (c : UInt8) (h : Dhcp.serverOptionRule s c = .must) :
    c.toNat = 51 ∨ c.toNat = 53 ∨ c.toNat = 54 ∨ (c.toNat = 61 ∧ s.req.has 61 = true) := by
  cases s <;> unfold Dhcp.serverOptionRule at h <;> simp only [Dhcp.ServerSend.req] at h <;>
    split at h <;> simp_all [Dhcp.ServerSend.req] <;> (by_contra hc; simp [hc] at h)

/-- Every rule holds of a message whose options are `codes`, when every
MUST code is among them and none of them is MUST NOT. -/
theorem mustHold_all (s : Dhcp.ServerSend) (mm : Dhcp.Message) (codes : List UInt8)
    (hhas : ∀ c, mm.has c = true ↔ c ∈ codes)
    (hmust : ∀ c, Dhcp.serverOptionRule s c = .must → c ∈ codes)
    (hnot : ∀ c ∈ codes, Dhcp.serverOptionRule s c ≠ .mustNot) :
    ∀ c, (Dhcp.serverOptionRule s c).mustHold (mm.has c) := by
  intro c
  match hr : Dhcp.serverOptionRule s c with
  | .must => exact (hhas c).mpr (hmust c hr)
  | .mustNot =>
    change mm.has c = false
    cases hh : mm.has c
    · rfl
    · exact absurd hr (hnot c ((hhas c).mp hh))
  | .may => trivial
  | .should => trivial
  | .shouldNot => trivial

theorem has_iff (mm : Dhcp.Message) (l : List (U8 × List U8)) (h : mm.opts = optsOf l) (c : UInt8) :
    mm.has c = true ↔ c ∈ l.map (fun p => oct p.1) := by
  simp only [Dhcp.Message.has, h, optsOf_isSome, List.mem_map]

/-! ## Header fields (RFC 2131 Table 3) -/

/-- Header facts of a reply message built from `fixed` against the request `m`. -/
structure HeaderFacts (c : server.config.Config) (answer : server.reply.Answer)
    (y : U32) (fx : dhcp.Fixed) (m : Dhcp.Message) (sn fl : Slice U8)
    (l : List (U8 × List U8)) : Prop where
  op : (replyMsg fx sn fl l).op = .bootReply
  htype : (replyMsg fx sn fl l).htype = m.htype
  hlen : (replyMsg fx sn fl l).hlen = m.hlen
  hops : (replyMsg fx sn fl l).hops = 0
  xid : (replyMsg fx sn fl l).xid = m.xid
  secs : (replyMsg fx sn fl l).secs = 0
  giaddr : (replyMsg fx sn fl l).giaddr = m.giaddr
  chaddr : (replyMsg fx sn fl l).chaddr = m.chaddr
  reserved_flags : (replyMsg fx sn fl l).reservedFlags = 0
  yiaddr : (replyMsg fx sn fl l).yiaddr = ip y
  ciaddr : (replyMsg fx sn fl l).ciaddr = (if isAck answer = true then m.ciaddr else 0)
  siaddr : (replyMsg fx sn fl l).siaddr =
      (if isNak answer = true then 0 else ip c.rules.boot_server)
  broadcast : (replyMsg fx sn fl l).broadcast =
    decide ((isNak answer = true ∧ m.giaddr ≠ 0) ∨ m.broadcast = true)

/-- The header of a reply `fixed` made, against the request it answers. -/
theorem header_facts (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y : U32) (fx : dhcp.Fixed) (m : Dhcp.Message)
    {j : List U8} (hreq : ReqOf r m j) (sn fl : Slice U8) (l : List (U8 × List U8))
    (hfx : FixedFields c r answer y fx) :
    HeaderFacts c answer y fx m sn fl l := by
  have hgz : (m.giaddr ≠ 0) ↔ r.header.giaddr ≠ 0#u32 := by
    rw [hreq.giaddr, ne_eq, ip_eq_zero]
  refine {
    op := by simp [replyMsg, DhcpEncode.targetMessage, hfx.op]
    htype := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.htype, hreq.htype]; rfl
    hlen := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.hlen, hreq.hlen]; rfl
    hops := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.hops]; rfl
    xid := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.xid, hreq.xid]
    secs := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.secs]; rfl
    giaddr := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.giaddr, hreq.giaddr]; rfl
    chaddr := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.chaddr, hreq.chaddr]; rfl
    reserved_flags := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.flags]; split <;> rfl
    yiaddr := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.yiaddr]; rfl
    ciaddr := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.ciaddr, hreq.ciaddr]; split <;>
        rfl
    siaddr := by simp only [replyMsg, DhcpEncode.targetMessage, hfx.siaddr]; split <;> rfl
    broadcast := ?_
  }
  simp only [replyMsg, DhcpEncode.targetMessage, hfx.flags, hreq.broadcast, hgz]
  by_cases h1 : (isNak answer = true ∧ r.header.giaddr ≠ 0#u32) ∨ 32768 ≤ r.header.flags.val
  · rw [ite_eq_left h1]
    rcases h1 with h1 | h1 <;> simp [h1]
  · rw [ite_eq_right h1]
    simp only [not_or, not_and, not_not] at h1
    have h0 : ¬ (32768 ≤ (0 : Nat)) := by omega
    simp only [h0, decide_false, h1.2]
    rw [eq_comm, decide_eq_false_iff_not]
    intro hc
    simp_all

/-! ## Route, size, source and server identifier -/

/-- What every reply from pool `pl` (the pool of the client's network) to
`m` meets besides its message: the datagram size, the 576-octet or option 57
bound, the source address and a reachable server identifier. -/
theorem common_facts (c : server.config.Config) (pl : server.config.PoolRow)
    (hmem : pl ∈ c.pools.val) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (hpoolOf : poolAt c.pools.val (Dhcp.netOf m rx) = some pl)
    (hmax : ∀ n, m.u16Opt 57 = some n → 576 ≤ n.toNat)
    (dst : server.Dest) (hsrc : dst.source = DhcpAddress.addr pl.server_address) (b : Dhcp.Bytes)
    (hb : b.length ≤ 548) (mm : Dhcp.Message) (hsid : mm.serverId = some (ip pl.server_address)) :
    Dhcp.DatagramSizeOk b (destOf dst) ∧
    b.length + (destOf dst).ipHeaderLength + 8 ≤ ((m.u16Opt 57).map UInt16.toNat).getD 576 ∧
    (∃ a, (destOf dst).srcIp = some a ∧ selfOf c a) ∧
    (∃ a, mm.serverId = some a ∧
      (specCfg c).reachable ((specCfg c).subnetOf (Dhcp.netOf m rx)) a) := by
  have hih : (destOf dst).ipHeaderLength = 20 := rfl
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ⟨ip pl.server_address, ?_, pl, ⟨hmem, rfl⟩⟩,
    ⟨ip pl.server_address, hsid, pl, ⟨hmem, ?_, rfl⟩⟩⟩
  · rw [hih]
    cases h57 : m.u16Opt 57 with
    | none => simp; omega
    | some n => have := hmax n h57; simp; omega
  · simp [destOf, hsrc]
  · simp [specCfg, subnetOf, hpoolOf]

/-- The request's parameter request list is the one `encode` orders by. -/
theorem prl_of {r : server.request.Request} {m : Dhcp.Message} {j : List U8} (hreq : ReqOf r m j) :
    m.prl = prlOf r j := by
  simp only [Dhcp.Message.prl, hreq.prl, octetsOf, prlOf]

/-! ## Reading the encoding -/

theorem msgOf_of_conforms (b : Dhcp.Bytes) (msg : Dhcp.Message) (h : Dhcp.Conforms b msg) :
    msgOf b = msg := by
  obtain ⟨rd, hrd, hmsg, -⟩ := h
  simp [msgOf, hrd, hmsg]

end DhcpServerReplyMsg
