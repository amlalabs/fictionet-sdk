import DhcpEngine.Lemmas.Server.Reply.Octets
import DhcpEngine.Effect.Server.Reply.Destination
import DhcpEngine.Effect.Server.Acknowledge.Nak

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


variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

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
theorem nak_contract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) :
    DhcpServerStep.NakContract inst := by
  intro config s p k r j m rx db out o out' hj hp htype h
  have hpool := hp.pool
  have hreq := hp.req
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  generalize hres : (o, out') = res at h
  cases (DhcpServerAck.nak_effect inst s config r p out _).1 h with
  | uncontrolled => left; obtain ⟨rfl, -⟩ := Prod.mk.inj hres.symm; rfl
  | unclosed => left; obtain ⟨rfl, -⟩ := Prod.mk.inj hres.symm; rfl
  | unencoded => left; obtain ⟨rfl, -⟩ := Prod.mk.inj hres.symm; rfl
  | @sent _ d d1 d2 d3 _ fx out1 len dest hpl hd hc1 hj' hc2 hfx henc hdest =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres.symm
  right
  rw [DhcpEncode.slice_idx _ _ hpool] at hpl
  cases DhcpServerEffect.ok_inj hpl
  rw [hd0] at hd
  cases DhcpServerEffect.ok_inj hd
  rw [hj] at hj'
  cases DhcpServerEffect.ok_inj hj'
  obtain ⟨b1, d1', hc1', ⟨hok1, hi1, -⟩⟩ :=
    controls_spec d0 .Nak (config.pools.val[p.val]'hpool).server_address hok0
  rw [hc1] at hc1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hc1')
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  obtain ⟨b2, d2', hc2', ⟨hok2, hi2, -⟩⟩ := closing_spec d1 r j .Nak hok1 hreq.clientIdIn
  rw [hc2] at hc2'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hc2')
  have hi2 := hi2 rfl
  have hitems : itemsOf d2 = nakItems r j.val w := by
    rw [hi2, hi1, hi0]; rfl
  obtain ⟨fx', hfx', hfxs⟩ := fixed_spec config r .Nak 0#u32
  rw [hfx] at hfx'
  cases DhcpServerEffect.ok_inj hfx'
  set pl := config.pools.val[p.val]'hpool with hpl
  have hmem : pl ∈ config.pools.val := List.getElem_mem hpool
  have hpoolOf : poolAt config.pools.val (Dhcp.netOf m rx) = some pl := by
    rw [hp.poolOf, List.getElem?_eq_getElem hpool]
  -- the destination
  obtain ⟨dst, hdst, hdi⟩ := DhcpServerRoute.nak_is config r pl.server_address
  rw [hdest] at hdst
  cases DhcpServerEffect.ok_inj hdst
  refine ⟨len, dest, rfl, ?_⟩
  -- the encoding
  have hnd : ((itemsOf d2).map Prod.fst).Nodup := by rw [hitems]; exact nakItems_nodup r j.val w
  have henc_spec :=
    encode_spec config r j .Nak fx d2 out len d3 out1 hp.sound hok2 hnd hp.room hreq.prlIn
      hfxs.overload henc
  have hn548 := henc_spec.len_le_548
  have hnle := henc_spec.len_le_out
  have hconf := henc_spec.conforms
  have hbo := henc_spec.bytes_order
  set b := octs (out1.val.take len.val) with hb
  set mm := replyMsg fx (snameOf config .Nak) (fileOf config .Nak) (itemsOf d2) with hmm
  have hmsg : msgOf b = mm := msgOf_of_conforms b mm hconf
  have hopts : mm.opts = optsOf (nakItems r j.val w) := by rw [hmm, ← hitems]; rfl
  have hbl : b.length = len.val := by simp [hb, octs]; omega
  have hlist : nakItems r j.val w = [(53#u8, [6#u8]), (54#u8, w)] ++ closingItems r j.val .Nak :=
      rfl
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
    header_facts config r .Nak 0#u32 fx m hreq (snameOf config .Nak) (fileOf config .Nak)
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
    common_facts config pl hmem m rx hpoolOf hreq.maxSize dest
      hdi.source b (by omega) mm hsid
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
      ((specCfg config).configured (db.binding ((specCfg config).key m rx)) (Dhcp.netOf m rx) m c
          <|>
        (specCfg config).hostReq (Dhcp.netOf m rx) c)
      else (specCfg config).later (db.binding ((specCfg config).key m rx)) (Dhcp.netOf m rx) m c,
    fun c => by unfold Dhcp.ServerConfig.choices; split <;> simp_all, ?_⟩, ?_, hdsize,
        ⟨hsize, hsrc, hreach⟩⟩
  · refine ⟨hconf, ?_, ?_, ⟨trivial, (hbo (.nak m) (prl_of hreq) hreq.maxSize).1,
      (hbo (.nak m) (prl_of hreq) hreq.maxSize).2, trivial⟩⟩
    · -- ServerSendMust
      refine ⟨htype, hop, hht, ⟨hhl, hho, hxid,
          ⟨hse, hci, ⟨hyi', hsi⟩, ⟨Or.inl hres, ?_, hgi,
              ⟨hch, hmt, ?_, ⟨?_, ⟨_, hsid, pl, ⟨hmem, rfl⟩⟩,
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
      have hrel := hdi.relay hg
      simp only [destOf, hrel.destination, hrel.port, hrel.link, hreq.giaddr]
      rw [DhcpAddress.num_addr]
      exact ⟨rfl, rfl, trivial⟩
    · rename_i hn
      have hg : r.header.giaddr = 0#u32 := by
        by_contra h; exact hn (hgz.mpr h)
      have hloc := hdi.direct hg
      simp only [destOf, hloc.destination, hloc.port, hloc.link]
      refine ⟨ip_limited, rfl, ?_⟩
      split
      · trivial
      · exact Or.inl trivial

end DhcpServerNak
