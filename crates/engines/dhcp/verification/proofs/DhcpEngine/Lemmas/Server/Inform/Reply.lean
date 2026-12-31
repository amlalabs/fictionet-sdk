import DhcpEngine.Lemmas.Server.Inform.Facts
import DhcpEngine.Lemmas.Server.Reply.Octets
import DhcpEngine.Effect.Server.Reply.Destination
import DhcpEngine.Effect.Server.Top.ParamsEmpty

/-! # `parameters_only`: the DHCPACK to a DHCPINFORM (RFC 2131 sections 3.4, 4.3.5)

`inform_reply_some`: a reply `parameters_only` returns meets
`ServerReplyOk` with no binding: it carries the message type, the server
identifier, the client identifier when the request has one, the message
"OK", and for every other code exactly the value the RFC 2131 section
4.3.1 rules choose (`wantOf`), so it carries every selected value and
nothing the rules do not select; it goes to the client's 'ciaddr'. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode DhcpServerParams DhcpServerInformFacts DhcpServerStep
  DhcpServerNak

namespace DhcpServerInformReply

/-- The control options of a DHCPACK to a DHCPINFORM. -/
def ctrlItems (r : server.request.Request) (j : List U8) (w : List U8) : List (U8 × List U8) :=
  [(53#u8, [5#u8]), (54#u8, w)] ++ closingItems r j .Inform

theorem ctrl_codes (r : server.request.Request) (j : List U8) (w : List U8) (x : U8 × List U8)
    (hx : x ∈ ctrlItems r j w) :
    x.1 = 53#u8 ∨ x.1 = 54#u8 ∨ (x.1 = 61#u8 ∧ r.client_id.present = true) ∨ x.1 = 56#u8 := by
  unfold ctrlItems closingItems at hx
  cases hp : r.client_id.present
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · simp only [hp, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp

theorem empty_count : server.Params.EMPTY.count.val = 0 :=
  DhcpServerEffect.Params_EMPTY_count

/-- The selection a DHCPACK to a DHCPINFORM is made from: no binding. -/
theorem sel_of_premises {c p k r j m rx out} (h : ReplyPremises c p k r j m rx out) :
    Sel c p k r j server.Params.EMPTY m (Dhcp.netOf m rx) none where
  cfg := h.sound
  pool := h.pool
  net := by
    show subnetOf c.pools.val (Dhcp.netOf m rx) = _
    simp [subnetOf, h.poolOf, List.getElem?_eq_getElem h.pool]
  key := h.key
  keyLen := h.keyLen
  req := h.req
  requests := h.requests
  bind := fun code => by simp [paramsOf, empty_count]
  count := by rw [empty_count]; omega
  stored := fun e he => by rw [empty_count] at he; simp at he

/-- Every option a selection carries is one of the parameters. -/
theorem params_opts_all (ctx : server.select.Context) (t : UInt8) :
    optsOf (paramList ctx 1) t =
      if selected (DhcpRead.toW t) then
        (pickBytes ctx.config ctx.binding (pickOf ctx (DhcpRead.toW t))).map octs
      else none := by
  by_cases hr : 1 ≤ (DhcpRead.toW t).val ∧ (DhcpRead.toW t).val < 255
  · exact paramList_opts ctx (DhcpRead.toW t) hr.1 hr.2
  · have hs : selected (DhcpRead.toW t) = false := by
      by_contra hs
      have := selected_range _ (by simpa using hs)
      have hb : (DhcpRead.toW t).val < 256 := by have := (DhcpRead.toW t).hBounds; simpa using this
      omega
    rw [hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply optsOf_none
    intro x hx hxt
    have hm := paramList_mem ctx _ 1 rfl x hx
    apply hr
    have : x.1 = DhcpRead.toW t := by rw [← hxt]; rfl
    rw [← this]; omega

theorem carried_le (want : UInt8 → Option Dhcp.Bytes) (mm m' : Dhcp.Message) (cs : List UInt8)
    (h : ∀ c, (want c).isSome = true → mm.opts c = want c) :
    Dhcp.carried want m' cs ≤ Dhcp.carried want mm cs := by
  unfold Dhcp.carried
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    by_cases h1 : ((want c).isSome && m'.opts c == want c) = true
    · have hw : (want c).isSome = true := by simp only [Bool.and_eq_true] at h1; exact h1.1
      have h2 : ((want c).isSome && mm.opts c == want c) = true := by
        rw [h c hw]; simp [hw]
      simp only [h1, h2, ↓reduceIte, List.length_cons]
      omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem not_ctrl_none (r : server.request.Request) (j : List U8) (w : List U8) (t : UInt8)
    (h53 : t ≠ 53) (h54 : t ≠ 54) (h56 : t ≠ 56) (h61 : t ≠ 61) :
    optsOf (ctrlItems r j w) t = none := by
  apply optsOf_none
  intro x hx hxt
  rcases ctrl_codes r j w x hx with h | h | ⟨h, _⟩ | h <;> rw [h] at hxt
  · exact h53 hxt.symm
  · exact h54 hxt.symm
  · exact h61 hxt.symm
  · exact h56 hxt.symm

theorem ctrl_nodup (r : server.request.Request) (j : List U8) (w : List U8) :
    ((ctrlItems r j w).map Prod.fst).Nodup := by
  unfold ctrlItems closingItems
  split <;> simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] <;> decide

/-- A reply `parameters_only` returns meets `ServerReplyOk`. -/
theorem inform_reply_some (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (j : Slice U8) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (db : Dhcp.ServerDb) (out : Slice U8) (len : Usize) (dest : server.Dest) (out' : Slice U8)
    (hp : ReplyPremises c p k r j m rx out) (htype : m.msgType = some .inform) (hci : m.ciaddr ≠ 0)
    (h : server.receive.parameters_only c r j p k server.Params.EMPTY out =
      ok (some (len, dest), out')) :
    InformReplyFacts c rx db m len dest out' := by
  have hpool := hp.pool
  have hreq := hp.req
  have hsel := sel_of_premises hp
  have hcfg := hsel.cfg
  unfold server.receive.parameters_only at h
  rw [DhcpEncode.slice_idx _ _ hpool, bind_ok] at h
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  rw [hd0, bind_ok] at h
  obtain ⟨b1, d1, hc1, ⟨hok1, hi1, -⟩⟩ :=
    controls_spec d0 .Inform (c.pools.val[p.val]'hpool).server_address hok0
  rw [hc1, bind_ok₂] at h
  cases b1
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  obtain ⟨b2, d2, hc2, ⟨hok2, hi2, -⟩⟩ := closing_spec d1 r j .Inform hok1 hreq.clientIdIn
  rw [hc2, bind_ok₂] at h
  cases b2
  · simp at h
  simp only [↓reduceIte] at h
  have hi2 := hi2 rfl
  -- the selection context the code builds
  generalize hP : server.select.parameters d2 _ = P at h
  obtain ⟨ctx, hP, hcx⟩ : ∃ ctx : server.select.Context,
      server.select.parameters d2 ctx = P ∧ CtxIs ctx c p k r j server.Params.EMPTY :=
    ⟨_, hP, CtxIs.self _⟩
  subst hP
  have hselc := hcx.sel hsel
  obtain ⟨b3, d3, hc3, ⟨hok3, hi3, -⟩⟩ := parameters_spec hselc d2 hok2
  rw [hc3, bind_ok₂] at h
  cases b3
  · simp at h
  simp only [↓reduceIte] at h
  have hi3 := hi3 rfl
  have hitems : itemsOf d3 = ctrlItems r j.val w ++ paramList ctx 1 := by
    rw [hi3, hi2, hi1, hi0]; rfl
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec c r .Inform 0#u32
  rw [hfx, bind_ok] at h
  obtain ⟨⟨eo, d4, out1⟩, henc, h⟩ := DhcpEncode.bind_eq_ok h
  set pl := c.pools.val[p.val]'hpool with hpl
  cases eo with
  | none =>
    change ok (none, out1) = ok (some (len, dest), out') at h
    simp at h
  | some n =>
  obtain ⟨dst, hdst, hdi⟩ := DhcpServerRoute.inform_is c r 0#u32 pl.server_address
  change Std.bind (server.reply.destination c r .Inform 0#u32 pl.server_address)
    (fun d => ok (some (n, d), out1)) = ok (some (len, dest), out') at h
  rw [hdst, bind_ok, Result.ok.injEq, Prod.mk.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hmem : pl ∈ c.pools.val := List.getElem_mem hpool
  have hpoolOf : poolAt c.pools.val (Dhcp.netOf m rx) = some pl := by
    rw [hp.poolOf, List.getElem?_eq_getElem hpool]
  -- the encoding
  have hnd : ((itemsOf d3).map Prod.fst).Nodup := by
    rw [hitems, List.map_append, List.nodup_append]
    refine ⟨ctrl_nodup r j.val w, paramList_nodup ctx _ 1 rfl, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
    have hr := selected_range _ (paramList_mem ctx _ 1 rfl y hy).2.2.1
    rw [hyx] at hr
    rcases ctrl_codes r j.val w x hx with h | h | ⟨h, _⟩ | h <;> rw [h] at hr <;>
      simp at hr
  have henc_spec :=
    encode_spec c r j .Inform fx d3 out n d4 out1 hp.sound hok3 hnd hp.room hreq.prlIn
      hfxs.overload henc
  have hn548 := henc_spec.len_le_548
  have hnle := henc_spec.len_le_out
  have hconf := henc_spec.conforms
  have hbo := henc_spec.bytes_order
  set b := octs (out1.val.take n.val) with hb
  set mm := replyMsg fx (snameOf c .Inform) (fileOf c .Inform) (itemsOf d3) with hmm
  have hmsg : msgOf b = mm := msgOf_of_conforms b mm hconf
  have hopts : mm.opts = optsOf (ctrlItems r j.val w ++ paramList ctx 1) := by
    rw [hmm, ← hitems]
    rfl
  have hall : ((ctrlItems r j.val w ++ paramList ctx 1).map Prod.fst).Nodup := by
    rw [← hitems]
    exact hnd
  have hbl : b.length = n.val := by simp [hb, octs]; omega
  set want := wantOf c none (Dhcp.netOf m rx) m with hwant
  have h53 : mm.opts 53 = some [oct 5#u8] := by
    rw [hopts, ← oct53]
    exact optsOf_unique _ 53#u8 [5#u8] (by simp [ctrlItems]) hall
  have h54 : mm.opts 54 = some (octs w) := by
    rw [hopts, ← oct54]
    exact optsOf_unique _ 54#u8 w (by simp [ctrlItems]) hall
  have hmt : mm.msgType = some .ack := msgType_of mm 5#u8 .ack h53 rfl
  have hsid : mm.serverId = some (ip pl.server_address) := serverId_of mm w _ h54 hw
  -- every other code carries the chosen value
  have hrest : ∀ t : UInt8, t ≠ 53 → t ≠ 54 → t ≠ 56 → t ≠ 61 → mm.opts t = want t := by
    intro t h1 h2 h3 h4
    rw [hopts, optsOf_append, not_ctrl_none r j.val w t h1 h2 h3 h4, Option.none_or,
      params_opts_all]
    by_cases hs : selected (DhcpRead.toW t) = true
    · rw [ite_eq_left hs]
      obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hselc (DhcpRead.toW t)
      rw [pickOf_eq _ _ pk hpk, hpb, hcx.config]
      try rfl
    · rw [ite_eq_right hs]
      cases hwt : want t with
      | none => rfl
      | some v =>
        exact absurd (want_some_selected c hcfg _ m t (by rw [← hwant, hwt]; rfl)) hs
  have hwant_sel : ∀ t : UInt8, (want t).isSome = true → selected (DhcpRead.toW t) = true :=
    fun t ht => want_some_selected c hcfg _ m t ht
  have hsel_range : ∀ t : UInt8, selected (DhcpRead.toW t) = true →
      t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 61 ∧ t ≠ 51 ∧ t ≠ 58 ∧ t ≠ 59 := by
    intro t ht
    have := selected_range _ ht
    have hv : (DhcpRead.toW t).val = t.toNat := rfl
    rw [hv] at this
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;> intro he <;> subst he <;> simp at this
  have hcarried : ∀ t, (want t).isSome = true → mm.opts t = want t := by
    intro t ht
    obtain ⟨h1, h2, h3, ⟨h4, -⟩⟩ := hsel_range t (hwant_sel t ht)
    exact hrest t h1 h2 h3 h4
  have hwant_none : ∀ t : UInt8, selected (DhcpRead.toW t) = false → mm.opts t = none →
      want t = none := by
    intro t hs _
    cases hwt : want t with
    | none => rfl
    | some v => exact absurd (hwant_sel t (by rw [hwt]; rfl)) (by simp [hs])
  have hnot_sel : ∀ t : UInt8, (t = 51 ∨ t = 58 ∨ t = 59) → mm.opts t = none := by
    intro t ht
    have hs : selected (DhcpRead.toW t) = false := by
      by_contra hs
      have := hsel_range t (by simpa using hs)
      rcases ht with rfl | rfl | rfl <;> simp_all
    have hne : t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 61 := by
      rcases ht with rfl | rfl | rfl <;> decide
    obtain ⟨h53, h54, h56, h61⟩ := hne
    rw [hrest t h53 h54 h56 h61]
    cases hwt : want t with
    | none => rfl
    | some v => exact absurd (hwant_sel t (by rw [hwt]; rfl)) (by simp [hs])
  have hdur : ∀ t : UInt8, mm.opts t = none → mm.durationOpt t = none := by
    intro t ht; simp [Dhcp.Message.durationOpt, Dhcp.Message.value, ht]
  have hhf :=
    header_facts c r .Inform 0#u32 fx m hreq (snameOf c .Inform) (fileOf c .Inform)
      (itemsOf d3) hfxs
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
  have hci' := hhf.ciaddr
  have hbr := hhf.broadcast
  change mm.ciaddr = _ at hci'
  change mm.broadcast = _ at hbr
  simp only [isAck, isNak, Bool.false_eq_true, ↓reduceIte, false_and, false_or] at hci' hbr
  obtain ⟨hdsize, hsize, hsrc, hreach⟩ :=
    common_facts c pl hmem m rx hpoolOf hreq.maxSize dst hdi.source b (by omega) mm hsid
  refine {
    facts := ⟨hnle, by rw [hmsg, hmt]; rfl, ?_⟩
    has_56 := ?h56
    no_58 := ?h58
    no_59 := ?h59
    yiaddr_zero := ?hyi
  }
  case h56 =>
    have h56 : mm.opts 56 = some (octs (msgText .Inform)) := by
      rw [hopts, ← oct56]
      exact optsOf_unique _ 56#u8 _ (by simp [ctrlItems, closingItems]) hall
    rw [hmsg]
    simp [Dhcp.Message.has, h56]
  case h58 =>
    rw [hmsg]
    simp [Dhcp.Message.has, hnot_sel 58 (Or.inr (Or.inl rfl))]
  case h59 =>
    rw [hmsg]
    simp [Dhcp.Message.has, hnot_sel 59 (Or.inr (Or.inr rfl))]
  case hyi =>
    change mm.yiaddr = _ at hyi
    rw [hmsg, hyi]
    rfl
  unfold Dhcp.ServerReplyOk
  dsimp only
  rw [hmsg]
  refine ⟨⟨want, fun t => wantOf_choices c none _ m t, ?_⟩, ?_, hdsize, ⟨hsize, hsrc, hreach⟩⟩
  · refine ⟨hconf, ?_, ?_, ⟨?_, (hbo (.ackInform m) (prl_of hreq) hreq.maxSize).1,
      (hbo (.ackInform m) (prl_of hreq) hreq.maxSize).2, trivial⟩⟩
    · -- ServerSendMust
      refine ⟨htype, hop, hht, ⟨hhl, hho, hxid,
          ⟨hse, Or.inr hci', trivial, ⟨Or.inl hres, ?_, hgi, ⟨hch,
        hmt, ?_, ⟨?_, ⟨_, hsid, pl, ⟨hmem, rfl⟩⟩, trivial⟩⟩⟩⟩⟩⟩
      · simp only [Dhcp.ServerSend.req, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hbr]; simp
      · apply mustHold_all _ mm ((ctrlItems r j.val w ++ paramList ctx 1).map (fun q => oct q.1))
          (has_iff mm _ hopts)
        · intro t ht
          have hin : ∀ x, x ∈ ctrlItems r j.val w → oct x.1 = t →
              t ∈ (ctrlItems r j.val w ++ paramList ctx 1).map (fun q => oct q.1) := by
            intro x hx hxt
            exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, hxt⟩
          rcases rule_must _ t ht with h | h | h | ⟨h, h61⟩
          · rw [ofNat_toNat t 51 h (by omega)] at ht
            exact absurd ht (by simp [Dhcp.serverOptionRule])
          · exact hin (53#u8, [5#u8]) (by simp [ctrlItems])
              (by rw [ofNat_toNat t 53 h (by omega)]; rfl)
          · exact hin (54#u8, w) (by simp [ctrlItems])
              (by rw [ofNat_toNat t 54 h (by omega)]; rfl)
          · simp only [Dhcp.ServerSend.req, Dhcp.Message.has, hreq.clientId, octetsOf] at h61
            split at h61
            · rename_i hpr
              exact hin (61#u8, DhcpServerStep.valueOf j.val r.client_id)
                (by simp [ctrlItems, closingItems, hpr])
                (by rw [ofNat_toNat t 61 h (by omega)]; rfl)
            · simp at h61
        · intro t ht
          rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
          rcases List.mem_append.mp hx with hx | hx
          · rcases ctrl_codes r j.val w x hx with h | h | ⟨h, hpr⟩ | h <;> rw [h]
            · rw [oct53]; simp [Dhcp.serverOptionRule]
            · rw [oct54]; simp [Dhcp.serverOptionRule]
            · have h61 : m.has 61 = true := by
                simp [Dhcp.Message.has, hreq.clientId, octetsOf, hpr]
              rw [oct61]; simp [Dhcp.serverOptionRule, Dhcp.ServerSend.req, h61]
            · rw [oct56]; simp [Dhcp.serverOptionRule]
          · have hs := (paramList_mem ctx _ 1 rfl x hx).2.2.1
            have := selected_range _ hs
            rw [rule_config _ (fun q => by simp) (oct x.1) this.2.2]
            simp
      · intro id hid
        simp only [Dhcp.ServerSend.req] at hid
        rw [hreq.clientId] at hid
        unfold octetsOf at hid
        split at hid
        · rename_i hpr
          rw [Option.some.injEq] at hid
          rw [← hid, hopts, ← oct61]
          exact optsOf_unique _ 61#u8 _ (by simp [ctrlItems, closingItems, hpr]) hall
        · cases hid
    · -- ServerTimesMust
      unfold Dhcp.ServerTimesMust
      rw [hdur 51 (hnot_sel 51 (Or.inl rfl)), hdur 58 (hnot_sel 58 (Or.inr (Or.inl rfl)))]
      dsimp only
      intro a b ha
      simp at ha
    · -- ServerParamsMust
      refine ⟨?_, ?_, ?_⟩
      · intro t hct hwn _
        have hne : t ≠ 53 ∧ t ≠ 54 ∧ t ≠ 56 ∧ t ≠ 61 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> subst he <;> simp [Dhcp.isConfigParam] at hct
        obtain ⟨h53, h54, h56, h61⟩ := hne
        simp [Dhcp.Message.has, hrest t h53 h54 h56 h61, hwn]
      · intro t v _ hwv
        left
        rw [hcarried t (by rw [hwv]; rfl), hwv]
      · intro m' _ _ _ _ _ _ _ _ _
        exact ⟨carried_le want mm m' _ hcarried, fun _ => carried_le want mm m' _ hcarried⟩
  · -- ReplyDestOk
    unfold Dhcp.ReplyDestOk
    dsimp only [Dhcp.ServerSend.req]
    refine ⟨hci, ?_, (by simp only [destOf, hdi.port]; try rfl), (by simp only [destOf, hdi.link])⟩
    simp [destOf, hdi.destination, hreq.ciaddr]

end DhcpServerInformReply
