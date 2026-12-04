import DhcpEngine.Lemmas.Server.Encode.Ok
import DhcpEngine.Lemmas.Server.Want
import DhcpEngine.Lemmas.Server.Fit
import DhcpEngine.Lemmas.Server.Inform.Reply

/-! # `parameters_only` answers every DHCPINFORM it can (RFC 2131 section 3.4)

`inform_reply_none`: `parameters_only` is silent only when the request's
client identifier is one no reply may carry (RFC 2132 section 9.14). On a
sound configuration every other DHCPACK to a DHCPINFORM fits the draft and
the 548 octets (`budget::sizes_fit`), every value meets RFC 2132
(`option_valid`), and every broadcast address is legal beside every mask
(`budget::fits`), so the encoder accepts it.

`inform_reply_contract : DhcpServerStep.InformReplyContract`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerChoice DhcpServerEncode DhcpServerParams DhcpServerHostReq DhcpServerBudget
  DhcpServerBcast DhcpServerFit DhcpServerInformFacts DhcpServerWant DhcpServerEncodeOk
  DhcpServerInformReply DhcpServerStep DhcpServerNak

namespace DhcpServerInformNone

theorem oct_lit28 : oct 28#u8 = 28 := rfl

theorem inform_opts {c p k r j m net} (hsel : Sel c p k r j server.Params.EMPTY m net none)
    (w : List U8) (t : UInt8) (h1 : t ≠ 53) (h2 : t ≠ 54) (h3 : t ≠ 56) (h4 : t ≠ 61) :
    optsOf (ctrlItems r j.val w ++
      paramList { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } 1) t =
      wantOf c none net m t := by
  rw [optsOf_append, not_ctrl_none r j.val w t h1 h2 h3 h4, Option.none_or, params_opts_all]
  by_cases hs : selected (DhcpRead.toW t) = true
  · rw [ite_t _ _ hs]
    obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel (DhcpRead.toW t)
    rw [pickOf_eq _ _ pk hpk]
    exact hpb
  · rw [ite_f _ _ hs]
    cases hwt : wantOf c none net m t with
    | none => rfl
    | some v =>
      exact absurd (want_some_selected c hsel.cfg _ m t (by rw [hwt]; rfl)) hs

theorem ctrl_bounds (r : server.request.Request) (j : List U8) (w : List U8) (hw : w.length = 4) :
    (ctrlItems r j w).length ≤ 4 ∧ usedOf (ctrlItems r j w) ≤ 7 + r.client_id.length.val := by
  unfold ctrlItems closingItems
  have hl : (DhcpServerStep.valueOf j r.client_id).length ≤ r.client_id.length.val :=
    DhcpServerStep.valueOf_length_le j r.client_id
  split
  · simp [usedOf, msgText, hw] at hl ⊢; omega
  · simp [usedOf, msgText, hw]

/-- `parameters_only` is silent only on a client identifier RFC 2132
refuses. -/
theorem inform_reply_none (c : server.config.Config) (p : Usize) (k : server.Key)
    (r : server.request.Request) (j : Slice U8) (m : Dhcp.Message) (rx : Dhcp.IPv4)
    (out out' : Slice U8) (hp : ReplyPremises c p k r j m rx out)
    (h : server.receive.parameters_only c r j p k server.Params.EMPTY out = ok (none, out')) :
    ∃ id, m.opts 61 = some id ∧ (Dhcp.Kind.decode .clientId id).isNone := by
  by_contra hne
  have hreq := hp.req
  have hpool := hp.pool
  have hsel := sel_of_premises hp
  have hcfg := hsel.cfg
  have hcid : r.client_id.present = true →
      (Dhcp.Kind.decode .clientId (octs (DhcpServerStep.valueOf j.val r.client_id))).isSome
        = true := by
    intro hpr
    by_contra hn
    apply hne
    refine ⟨_, ?_, by simpa using hn⟩
    rw [hreq.clientId]; simp [octetsOf, hpr]
  unfold server.receive.parameters_only at h
  rw [DhcpEncode.slice_idx _ _ hpool, bind_ok] at h
  set pl := c.pools.val[p.val]'hpool with hpl
  obtain ⟨d0, hd0, hok0, hi0⟩ := new_spec
  rw [hd0, bind_ok] at h
  have hc0 : d0.count.val = 0 := by rw [← itemsOf_length d0 hok0, hi0]; rfl
  have hu0 : d0.used.val = 0 := by rw [hok0.used, hi0]; rfl
  obtain ⟨b1, d1, hc1, ⟨hok1, hi1, hcomp1⟩⟩ := controls_spec d0 .Inform pl.server_address hok0
  obtain ⟨hb1, hcnt1, hu1⟩ := hcomp1 (by omega) (by omega)
  subst hb1
  rw [hc1, bind_ok₂] at h
  simp only [↓reduceIte] at h
  obtain ⟨w, hw, hi1⟩ := hi1 rfl
  have hwl : w.length = 4 := by
    have := congrArg List.length hw
    simp [octs, DhcpHostDefaults.wordBytes] at this; exact this
  obtain ⟨b2, d2, hc2, ⟨hok2, hi2, hcomp2⟩⟩ := closing_spec d1 r j .Inform hok1 hreq.clientIdIn
  have hb2 := hcomp2 (by omega) (by have := hp.idLe; omega)
  subst hb2
  rw [hc2, bind_ok₂] at h
  simp only [↓reduceIte] at h
  have hi2 := hi2 rfl
  have hitems2 : itemsOf d2 = ctrlItems r j.val w := by rw [hi2, hi1, hi0]; rfl
  set ctx : server.select.Context :=
    { config := c, pool := p, key := k, request := r, joined := j, binding := server.Params.EMPTY } with hctx
  obtain ⟨hcl, hcu⟩ := ctrl_bounds r j.val w hwl
  have hpc := paramList_cost hsel _ 1 rfl
  rw [← hctx] at hpc
  have hsz := sizes_spec c hcfg (by
    have h := hcfg.fits
    unfold server.budget.fits at h
    obtain ⟨b, hb, h⟩ := DhcpEncode.bind_eq_ok h
    cases b
    · simp at h
    · exact hb)
  have hidl : r.client_id.length.val ≤ c.client_id_bytes_max.val := hp.idLen
  have hcnt2 : d2.count.val = (ctrlItems r j.val w).length := by rw [← itemsOf_length d2 hok2, hitems2]
  have hused2 : d2.used.val = usedOf (ctrlItems r j.val w) := by rw [hok2.used, hitems2]
  obtain ⟨b3, d3, hc3, ⟨hok3, hi3, hcomp3⟩⟩ := parameters_spec hsel d2 hok2
  rw [← hctx] at hi3 hcomp3
  have hb3 := hcomp3 (by omega) (by omega)
  subst hb3
  rw [hc3, bind_ok₂] at h
  simp only [↓reduceIte] at h
  have hitems : itemsOf d3 = ctrlItems r j.val w ++ paramList ctx 1 := by
    rw [hi3 rfl, hitems2]
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec c r .Inform 0#u32
  rw [hfx, bind_ok] at h
  have hall : ((ctrlItems r j.val w ++ paramList ctx 1).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨ctrl_nodup r j.val w, paramList_nodup ctx _ 1 rfl, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hb
    have hr := selected_range _ (paramList_mem ctx _ 1 rfl y hy).2.2.1
    rw [hyx] at hr
    rcases ctrl_codes r j.val w x hx with h | h | ⟨h, _⟩ | h <;> rw [h] at hr <;>
      simp at hr
  have hnd : ((itemsOf d3).map Prod.fst).Nodup := by rw [hitems]; exact hall
  -- the values of the parameters
  have hparam : ∀ x ∈ paramList ctx 1,
      wantOf c none (Dhcp.netOf m rx) m (oct x.1) = some (octs x.2) ∧ selected x.1 = true := by
    intro x hx
    have hm := paramList_mem ctx _ 1 rfl x hx
    obtain ⟨pk, hpk, -, hpb⟩ := choice_spec hsel x.1
    rw [pickOf_eq _ _ pk hpk] at hm
    change Option.map octs (pickBytes c server.Params.EMPTY pk) = _ at hpb
    obtain ⟨_, _, hms, hmp⟩ := hm
    rw [hmp, Option.map_some] at hpb
    exact ⟨hpb.symm, hms⟩
  have hitemsok : ItemsOk fx (itemsOf d3) := by
    rw [hitems]
    refine { codes := ?_, kinds := ?_, type := ?_, bcast := ?_, cost := ?_ }
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have hcode := ctrl_codes r j.val w q hq
        have hlen : q.2.length ≤ 255 := by
          unfold ctrlItems closingItems at hq
          have := hp.idLe
          split at hq <;> simp [msgText] at hq <;>
            rcases hq with rfl | rfl | rfl | rfl <;> simp [hwl]
          all_goals exact le_trans (DhcpServerStep.valueOf_length_le _ _) this
        rcases hcode with hc | hc | ⟨hc, _⟩ | hc <;> rw [hc] <;> exact ⟨by decide, by decide, by decide, hlen⟩
      · obtain ⟨hw', hs⟩ := hparam q hq
        have hr := selected_range _ hs
        have hl := want_len c hcfg _ m q.1 (octs q.2) hw'
        have hcl' := costOf_le c hcfg q.1
        have hlo : (octs q.2).length = q.2.length := by simp [octs]
        refine ⟨fun he => by rw [he] at hr; simp at hr, fun he => by rw [he] at hr; simp at hr,
          fun he => by rw [he] at hr; simp at hr, by omega⟩
    · intro q hq kd hk
      rcases List.mem_append.mp hq with hq | hq
      · unfold ctrlItems closingItems at hq
        split at hq
        · rename_i hpr
          simp [msgText] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [show Dhcp.kindOf (oct 53#u8) = some .messageType from rfl, Option.some.injEq] at hk
            subst hk; rfl
          · rw [show Dhcp.kindOf (oct 54#u8) = some .addr from rfl, Option.some.injEq] at hk
            subst hk
            simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hw, DhcpHostDefaults.wordBytes]
          · rw [show Dhcp.kindOf (oct 61#u8) = some .clientId from rfl, Option.some.injEq] at hk
            subst hk; exact hcid hpr
          · rw [show Dhcp.kindOf (oct 56#u8) = some (.text true) from rfl, Option.some.injEq] at hk
            subst hk; decide
        · simp [msgText] at hq
          rcases hq with rfl | rfl | rfl
          · rw [show Dhcp.kindOf (oct 53#u8) = some .messageType from rfl, Option.some.injEq] at hk
            subst hk; rfl
          · rw [show Dhcp.kindOf (oct 54#u8) = some .addr from rfl, Option.some.injEq] at hk
            subst hk
            simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hw, DhcpHostDefaults.wordBytes]
          · rw [show Dhcp.kindOf (oct 56#u8) = some (.text true) from rfl, Option.some.injEq] at hk
            subst hk; decide
      · obtain ⟨hw', -⟩ := hparam q hq
        exact want_kind c hcfg _ _ _ (want_from c _ m _ _ hw') kd hk
    · refine ⟨5#u8, .ack, by simp [ctrlItems], ⟨rfl, ?_⟩⟩
      rw [hfxs.op]
      simp [Dhcp.MessageType.fromClient]
    · intro v hv
      have h28 : optsOf (ctrlItems r j.val w ++ paramList ctx 1) 28 = some (octs v) := by
        rw [← oct_lit28]
        exact optsOf_unique _ 28#u8 v hv hall
      rw [inform_opts hsel w 28 (by decide) (by decide) (by decide) (by decide)] at h28
      rw [inform_opts hsel w 1 (by decide) (by decide) (by decide) (by decide)]
      exact want_bcast c hcfg p hpool _ hsel.net m (octs v) h28
    · rw [usedOf_append, List.length_append]
      omega
  have hfix : ∀ w' : Slice U8, w'.val.length = 548 →
      DhcpEncode.FixedInputsOk fx (snameOf c .Inform) (fileOf c .Inform) w' := by
    intro w' hw'
    refine {
      room := by omega, op := Or.inr (by rw [hfxs.op]; rfl), hlen := by rw [hfxs.hlen]; exact hreq.hlenLe,
      sname := fun _ => ⟨hcfg.sname.1, ?_⟩, file := fun _ => ⟨hcfg.file.1, ?_⟩ }
    · intro h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact hcfg.sname.2 x hx (DhcpServerReplyMsg.oct_inj hx0)
    · intro h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact hcfg.file.2 x hx (DhcpServerReplyMsg.oct_inj hx0)
  obtain ⟨n, d4, out1, henc⟩ := encode_ok c r j .Inform fx d3 out hok3 hnd hp.room hreq.prlIn
    hfxs.overload hfix hitemsok
  rw [henc, bind_ok] at h
  change Std.bind (server.reply.destination c r .Inform 0#u32 pl.server_address)
    (fun d => ok (some (n, d), out1)) = ok (none, out') at h
  let dst : server.Dest :=
    { source := pl.server_address, destination := r.header.ciaddr, port := 68#u16,
      link := server.Link.Resolve }
  have hdst : server.reply.destination c r .Inform 0#u32 pl.server_address = ok dst := by
    simp only [server.reply.destination, bind_ok, ↓reduceIte, server.reply.to_client, dst]
  rw [hdst, bind_ok] at h
  simp at h

/-- `InformReplyContract` holds. -/
theorem inform_reply_contract : DhcpServerStep.InformReplyContract := by
  intro c p k r j m rx db out res out' hp htype hci h
  cases res with
  | none => exact inform_reply_none c p k r j m rx out out' hp h
  | some x =>
    obtain ⟨len, dest⟩ := x
    exact inform_reply_some c p k r j m rx db out len dest out' hp htype hci h

end DhcpServerInformNone
