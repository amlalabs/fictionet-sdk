import DhcpEngine.Lemmas.Server.Reply.Octets

/-! # `nak`: a DHCPNAK (RFC 2131 Table 3, sections 4.1 and 4.3.2)

`nak_contract` proves `DhcpServerStep.NakContract`: a DHCPNAK `nak` sends
to a DHCPREQUEST carries the message type, the server identifier, the
client identifier when the request has one and the message "NAK"; no
address, no lease and no parameters; it is broadcast, or sent to the relay
with the BROADCAST bit set; and it meets `ServerReplyOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerStep DhcpServerReplyMsg

namespace DhcpServerNak


variable {M B O D J : Type}

/-- The options of a DHCPNAK. -/
def nakItems (r : server.request.Request) (j : List U8) (w : List U8) : List (U8 × List U8) :=
  [(53#u8, [6#u8]), (54#u8, w)] ++ closingItems r j .Nak

theorem nakItems_nodup (r : server.request.Request) (j : List U8) (w : List U8) :
    ((nakItems r j w).map Prod.fst).Nodup := by
  unfold nakItems closingItems
  split <;> simp only [List.map_cons, List.map_nil, List.cons_append,
    List.nil_append] <;> decide

theorem nakItems_codes (r : server.request.Request) (j : List U8) (w : List U8) (c : UInt8) :
    c ∈ (nakItems r j w).map (fun p => oct p.1) ↔
      c = 53 ∨ c = 54 ∨ (c = 61 ∧ r.client_id.present = true) ∨ c = 56 := by
  unfold nakItems closingItems
  cases r.client_id.present <;>
    simp [msgText, oct53, oct54, oct56, oct61, or_comm]

/-- `nak` meets `NakContract`. -/
theorem nak_contract (inst : server.Memory M B O D J) :
    DhcpServerStep.NakContract inst := by
  intro s p k r j m rx db out o out' hj hp htype h
  have hpool := hp.pool
  have hreq := hp.req
  unfold server.acknowledge.Server.nak at h
  rw [DhcpEncode.slice_idx _ _ hpool, bind_ok] at h
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  rw [hd0, bind_ok] at h
  obtain ⟨b1, d1, hc1, ⟨hok1, hi1, -⟩⟩ :=
    controls_spec d0 .Nak (s.config.pools.val[p.val]'hpool).server_address hok0
  rw [hc1, bind_ok₂] at h
  cases b1
  · left; simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  simp only [↓reduceIte] at h
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  rw [hj, bind_ok] at h
  obtain ⟨b2, d2, hc2, ⟨hok2, hi2, -⟩⟩ := closing_spec d1 r j .Nak hok1 hreq.clientIdIn
  rw [hc2, bind_ok₂] at h
  cases b2
  · left; simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  simp only [↓reduceIte] at h
  have hi2 := hi2 rfl
  have hitems : itemsOf d2 = nakItems r j.val w := by
    rw [hi2, hi1, hi0]; rfl
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec s.config r .Nak 0#u32
  rw [hfx, bind_ok] at h
  obtain ⟨⟨eo, d3, out1⟩, henc, h⟩ := DhcpEncode.bind_eq_ok h
  cases eo with
  | none =>
    left
    change ok (server.Outcome.Silent, out1) = ok (o, out') at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | some len =>
  right
  set pl := s.config.pools.val[p.val]'hpool with hpl
  have hmem : pl ∈ s.config.pools.val := List.getElem_mem hpool
  have hpoolOf : poolAt s.config.pools.val (Dhcp.netOf m rx) = some pl := by
    rw [hp.poolOf, List.getElem?_eq_getElem hpool]
  -- the destination
  let dst : server.Dest :=
    if r.header.giaddr != 0#u32 then
      { source := pl.server_address, destination := r.header.giaddr, port := 67#u16,
        link := server.Link.Resolve }
    else
      { source := pl.server_address, destination := server.reply.BROADCAST, port := 68#u16,
        link := server.Link.Broadcast }
  have hdst : server.reply.destination s.config r .Nak 0#u32 pl.server_address = ok dst := by
    simp only [server.reply.destination, dst, bind_ok, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  change Std.bind (server.reply.destination s.config r .Nak 0#u32 pl.server_address)
    (fun dest => ok (server.Outcome.Reply len dest, out1)) = ok (o, out') at h
  rw [hdst, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨len, dst, rfl, ?_⟩
  -- the encoding
  have hnd : ((itemsOf d2).map Prod.fst).Nodup := by rw [hitems]; exact nakItems_nodup r j.val w
  have henc_spec :=
    encode_spec s.config r j .Nak fx d2 out len d3 out1 hok2 hnd hp.room hreq.prlIn hfxs.overload henc
  have hn548 := henc_spec.len_le_548
  have hnle := henc_spec.len_le_out
  have hconf := henc_spec.conforms
  have hbo := henc_spec.bytes_order
  set b := octs (out1.val.take len.val) with hb
  set mm := replyMsg fx (snameOf s.config .Nak) (fileOf s.config .Nak) (itemsOf d2) with hmm
  have hmsg : msgOf b = mm := msgOf_of_conforms b mm hconf
  have hopts : mm.opts = optsOf (nakItems r j.val w) := by rw [hmm, ← hitems]; rfl
  have hbl : b.length = len.val := by simp [hb, octs]; omega
  have hlist : nakItems r j.val w = [(53#u8, [6#u8]), (54#u8, w)] ++ closingItems r j.val .Nak := rfl
  have h53 : mm.opts 53 = some [oct 6#u8] := by
    rw [hopts, ← oct53]
    exact optsOf_unique _ 53#u8 [6#u8] (by simp [nakItems]) (nakItems_nodup r j.val w)
  have h54 : mm.opts 54 = some (octs w) := by
    rw [hopts, ← oct54]
    exact optsOf_unique _ 54#u8 w (by simp [nakItems]) (nakItems_nodup r j.val w)
  have hmt : mm.msgType = some .nak := msgType_of mm 6#u8 .nak h53 rfl
  have hsid : mm.serverId = some (ip pl.server_address) := serverId_of mm w _ h54 hw
  have hnone : ∀ c : UInt8, c ≠ 53 → c ≠ 54 → c ≠ 56 → c ≠ 61 → mm.opts c = none := by
    intro c h1 h2 h3 h4
    rw [hopts]
    apply optsOf_none
    intro q hq
    have := (nakItems_codes r j.val w (oct q.1)).mp (List.mem_map_of_mem hq)
    intro he; rw [he] at this
    rcases this with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h4 h.1
    · exact h3 h
  have hdur : ∀ c : UInt8, mm.opts c = none → mm.durationOpt c = none := by
    intro c hc; simp [Dhcp.Message.durationOpt, Dhcp.Message.value, hc]
  have hhf :=
    header_facts s.config r .Nak 0#u32 fx m hreq (snameOf s.config .Nak) (fileOf s.config .Nak)
      (itemsOf d2) hfxs
  have hop := hhf.op
  have hht := hhf.htype
  have hhl := hhf.hlen
  have hho := hhf.hops
  have hxid := hhf.xid
  have hse := hhf.secs
  have hgi := hhf.giaddr
  have hch := hhf.chaddr
  have hres := hhf.reserved_flags
  have hyi := hhf.yiaddr
  have hci := hhf.ciaddr
  have hsi := hhf.siaddr
  have hbr := hhf.broadcast
  obtain ⟨hdsize, hsize, hsrc, hreach⟩ :=
    common_facts s.config pl hmem m rx hpoolOf hreq.maxSize dst
      (by simp only [dst]; split <;> rfl) b (by omega) mm hsid
  change mm.ciaddr = _ at hci
  change mm.yiaddr = _ at hyi
  change mm.siaddr = _ at hsi
  change mm.broadcast = _ at hbr
  simp only [isAck, isNak, Bool.false_eq_true, ↓reduceIte, true_and] at hci hsi hbr
  have hyi' : mm.yiaddr = 0 := by rw [hyi]; rfl
  refine ⟨⟨hnle, by rw [hmsg, hmt]; rfl, ?_⟩, ?h56⟩
  case h56 =>
    have h56 : mm.opts 56 = some (octs (msgText .Nak)) := by
      rw [hopts, ← oct56]
      exact optsOf_unique _ 56#u8 _ (by simp [nakItems, closingItems]) (nakItems_nodup r j.val w)
    rw [hmsg]
    simp [Dhcp.Message.has, h56]
  unfold Dhcp.ServerReplyOk
  dsimp only
  rw [hmsg]
  have hgz : (m.giaddr ≠ 0) ↔ r.header.giaddr ≠ 0#u32 := by
    rw [hreq.giaddr, ne_eq, ip_eq_zero]
  refine ⟨⟨fun c => if m.requests c then
      ((specCfg s.config).configured (db.binding ((specCfg s.config).key m rx)) (Dhcp.netOf m rx) m c <|>
        (specCfg s.config).hostReq (Dhcp.netOf m rx) c)
      else (specCfg s.config).later (db.binding ((specCfg s.config).key m rx)) (Dhcp.netOf m rx) m c,
    fun c => by unfold Dhcp.ServerConfig.choices; split <;> simp_all, ?_⟩, ?_, hdsize, ⟨hsize, hsrc, hreach⟩⟩
  · refine ⟨hconf, ?_, ?_, ⟨trivial, (hbo (.nak m) (prl_of hreq) hreq.maxSize).1,
      (hbo (.nak m) (prl_of hreq) hreq.maxSize).2, trivial⟩⟩
    · -- ServerSendMust
      refine ⟨htype, hop, hht, ⟨hhl, hho, hxid, ⟨hse, hci, ⟨hyi', hsi⟩, ⟨Or.inl hres, ?_, hgi, ⟨hch, hmt, ?_, ⟨?_, ⟨_, hsid, pl, ⟨hmem, rfl⟩⟩,
        trivial⟩⟩⟩⟩⟩⟩
      · simp only [Dhcp.ServerSend.req]
        by_cases hg : m.giaddr = 0
        · simp [hg, hbr]
        · simp [hg, hbr]
      · apply mustHold_all _ mm ((nakItems r j.val w).map (fun p => oct p.1)) (has_iff mm _ hopts)
        · intro c hc
          rw [nakItems_codes]
          rcases rule_must _ c hc with h | h | h | ⟨h, h61⟩
          · rw [ofNat_toNat c 51 h (by omega)] at hc
            exact absurd hc (by simp [Dhcp.serverOptionRule])
          · exact Or.inl (ofNat_toNat c 53 h (by omega))
          · exact Or.inr (Or.inl (ofNat_toNat c 54 h (by omega)))
          · refine Or.inr (Or.inr (Or.inl ⟨ofNat_toNat c 61 h (by omega), ?_⟩))
            simp only [Dhcp.ServerSend.req, Dhcp.Message.has, hreq.clientId, octetsOf] at h61
            split at h61
            · assumption
            · simp at h61
        · intro c hc
          rw [nakItems_codes] at hc
          rcases hc with rfl | rfl | ⟨rfl, hpr⟩ | rfl
          · simp [Dhcp.serverOptionRule]
          · simp [Dhcp.serverOptionRule]
          · have h61 : m.has 61 = true := by
              simp [Dhcp.Message.has, hreq.clientId, octetsOf, hpr]
            simp [Dhcp.serverOptionRule, Dhcp.ServerSend.req, h61]
          · simp [Dhcp.serverOptionRule]
      · intro id hid
        simp only [Dhcp.ServerSend.req] at hid
        rw [hreq.clientId] at hid
        unfold octetsOf at hid
        split at hid
        · rw [Option.some.injEq] at hid
          rw [← hid, hopts, ← oct61]
          apply optsOf_unique _ _ _ _ (nakItems_nodup r j.val w)
          simp [nakItems, closingItems, *]
        · cases hid
    · -- ServerTimesMust
      unfold Dhcp.ServerTimesMust
      rw [hdur 51 (hnone 51 (by decide) (by decide) (by decide) (by decide)),
        hdur 58 (hnone 58 (by decide) (by decide) (by decide) (by decide))]
      dsimp only
      intro a b ha
      simp at ha
  · -- ReplyDestOk
    unfold Dhcp.ReplyDestOk
    dsimp only [Dhcp.ServerSend.req]
    split
    · rename_i hn
      have hg : r.header.giaddr ≠ 0#u32 := hgz.mp hn
      simp only [dst, destOf]
      have : (r.header.giaddr != 0#u32) = true := by simpa using hg
      simp only [this, ↓reduceIte, hreq.giaddr]
      exact ⟨trivial, rfl, trivial⟩
    · rename_i hn
      have hg : r.header.giaddr = 0#u32 := by
        by_contra h; exact hn (hgz.mpr h)
      simp only [dst, hg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, destOf]
      refine ⟨by simp [server.reply.BROADCAST, ip, Dhcp.limitedBroadcast], rfl, ?_⟩
      split
      · trivial
      · exact Or.inl trivial

end DhcpServerNak
