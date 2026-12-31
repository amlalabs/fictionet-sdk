import DhcpEngine.Lemmas.Server.Encode.Ok
import DhcpEngine.Lemmas.Server.Total.Grant
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Dhcp.Limits
import DhcpEngine.Effect.Dhcp.Overload
import DhcpEngine.Effect.Dhcp.EncodeMessage

/-! # A reply buffer keeps its length

`grant_len`: `grant` (`crates/engines/dhcp/src/server/receive.rs`) hands back a
buffer of the length it was given, whether it builds a reply or not. A
DHCPREQUEST whose DHCPACK cannot be built falls through to a DHCPNAK
(`Server::request`), which needs the buffer the failed attempt returns to
have its room. The parts: `encode_message_len` (the codec's
`encode_message`, the same on an `Err`) and `encode_len` (`reply::encode`). -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep DhcpServerDraft DhcpServerChoice DhcpServerReplyCfg
  DhcpServerTimerPick DhcpServerTimes DhcpServerEncode DhcpServerEncodeOk DhcpServerTotalGrant
open DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpServerOutLen

/-- `encode_message` keeps the length of its output buffer, with an encoding
or an error. -/
theorem encode_message_len (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hov : fixed.overload = .None) (_hvl : values.val.length ≤ 65507)
    (_hout : out.val.length ≤ 65507)
    (r : core.result.Result Usize dhcp.EncodeError) (out' : Slice U8)
    (h : dhcp.encode_message fixed sname file options values out = ok (r, out')) :
    out'.val.length = out.val.length := by
  obtain ⟨r0, out1, hwf, ⟨hl1, -⟩⟩ := write_fixed_spec fixed sname file out
  have hsame : ∀ {e out1'}, dhcp.write_fixed fixed sname file out = ok (e, out1') →
      out1'.val.length = out.val.length := fun h' => by
    rw [hwf] at h'; obtain ⟨-, rfl⟩ := Prod.mk.inj (DhcpEffect.ok_inj h'); exact hl1
  have hf : DhcpEffect.usesFile fixed.overload = false := by rw [hov]; rfl
  have hs : DhcpEffect.usesSname fixed.overload = false := by rw [hov]; rfl
  have hnone : ∀ {bf bs}, dhcp.Overload.file fixed.overload = ok bf →
      dhcp.Overload.sname fixed.overload = ok bs → DhcpEffect.areaCap bf 127 +
        DhcpEffect.areaCap bs 63 = 0 := fun hbf hbs => by
    rw [DhcpEffect.overload_file_eq, hf] at hbf
    rw [DhcpEffect.overload_sname_eq, hs] at hbs
    cases DhcpEffect.ok_inj hbf; cases DhcpEffect.ok_inj hbs; rfl
  cases (DhcpEffect.encode_message_effect _ _ _ _ _ _ _ _).mp h with
  | fixedErr hwf' => exact hsame hwf'
  | optionsErr hwf' _ => exact hsame hwf'
  | noWindow hwf' _ _ => exact hsame hwf'
  | @direct out1 cost len out2 n o' hwf' hvo hwin _ hfit hed hpad =>
    have hl1' := hsame hwf'
    obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values cost hvo
    cases hpad with
    | pad hlt _ _ => simp at hlt
    | long _ =>
      have hroom : 240 + (options.val.map (fun e => minTlvCost e.len.val)).sum + 1 ≤
          out1.val.length := by
        have h240 := DhcpEffect.min_message_val
        have hw : DhcpEffect.encodeWindow out1 ≤ out1.val.length := Nat.min_le_left _ _
        unfold DhcpEffect.optionRoom at hfit
        rw [← htcv]
        omega
      obtain ⟨dlen, out3, hdirect, ⟨-, hl2, -⟩⟩ :=
        emit_direct_spec fixed.overload options values out1 hval.bounds hroom
      rw [hdirect] at hed
      obtain ⟨-, rfl⟩ := Prod.mk.inj (DhcpEffect.ok_inj hed)
      rw [hl2, hl1']
  | tight hwf' _ _ _ _ _ => exact hsame hwf'
  | short hwf' _ _ _ _ _ _ _ _ => exact hsame hwf'
  | unpacked _ _ _ _ hover _ hbf hbs hfits => have := hnone hbf hbs; omega
  | allocErr _ _ _ _ hover _ hbf hbs hfits => have := hnone hbf hbs; omega
  | allocated _ _ _ _ hover _ hbf hbs hfits => have := hnone hbf hbs; omega

/-- `reply::encode` keeps the length of the reply buffer, with a reply or
without. -/
theorem encode_len (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hc : DhcpServerReplyCfg.CfgOk c) (hd : DraftOk d) (hout : 548 ≤ out.val.length)
    (_hprl : r.prl.start.val + r.prl.length.val ≤ j.val.length)
    (hov : fx.overload = .None) (o : Option Usize) (d' : server.select.Draft) (out' : Slice U8)
    (h : server.reply.encode c r j answer fx d out = ok (o, d', out')) :
    out'.val.length = out.val.length := by
  obtain ⟨ps, s1, e', v', w, w2, enc, -, -, -, -, -, hv't, hwt, henc, -, -, hset⟩ :=
    (encode_effect c r j answer fx d out hc hd hout _ _ _).1 h
  have hvl := values_length d
  have hv'l : v'.val.length ≤ 548 := by rw [hv't, List.length_take]; omega
  have hwl : w.val.length = 548 := by rw [hwt, List.length_take]; omega
  have hl2 := encode_message_len _ _ _ e' v' w hov (by omega) (by omega) enc w2 henc
  have h548 : w2.val.length = 548 := by rw [hl2, hwl]
  have happ : out'.val = w2.val ++ out.val.drop 548 := by
    rw [hset, DhcpEncode.setSlice_eq_append _ _ _ (by rw [h548]; omega)]
    simp [h548]
  rw [happ, List.length_append, h548, List.length_drop]
  omega

/-- `grant` keeps the length of the reply buffer, with a reply or without. -/
theorem grant_len {ctx m out}
    (h : Prem ctx.config ctx.pool ctx.key ctx.request ctx.joined m out)
    (hcount : ctx.binding.count.val ≤ 154)
    (hstored : ∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val, e.start.val + e.length.val
        ≤ 308)
    (answer : server.reply.Answer) (address : U32) (lease : Duration)
    (hl0 : lease ≠ .Seconds 0#u32) (x)
    (hx : server.receive.grant ctx answer address lease out = ok x) :
    x.2.val.length = out.val.length := by
  have hsel := sel_of h ctx.binding hcount hstored
  have hpool := h.pool
  have hpo := (h.sound.pool hpool)
  have hp1 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).renewal_time :=
      by
    intro d hd
    cases d with
    | Seconds n => exact hpo.renewal n hd
    | Infinity => trivial
  have hp2 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).rebinding_time :=
      by
    intro d hd
    cases d with
    | Seconds n => exact hpo.rebinding n hd
    | Infinity => trivial
  unfold server.receive.grant at hx
  obtain ⟨d0, hd0, hok0, -⟩ := new_spec
  rw [hd0, bind_ok] at hx
  generalize hG : server.receive.grant_options d0 ctx answer _ = G at hx
  obtain ⟨gr, hG, hgl⟩ : ∃ gr : server.receive.Grant,
      server.receive.grant_options d0 ctx answer gr = G ∧ gr.lease = lease := ⟨_, hG, rfl⟩
  subst hG
  obtain ⟨bg, d4, hgo, ⟨hd4, -⟩⟩ := DhcpServerGrantItems.grant_options_spec hsel d0 hok0 answer
    gr (by rw [hgl]; exact hl0) hp1 hp2
  rw [DhcpServerEffect.bind_pair _ bg d4 _ hgo] at hx
  cases bg
  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx
    subst hx
    rfl
  simp only [↓reduceIte] at hx
  obtain ⟨P0, hP0⟩ := recorded_total d4 hd4
  rw [hP0, bind_ok] at hx
  cases P0 with
  | none =>
    simp only [ok.injEq] at hx
    subst hx
    rfl
  | some P =>
  try dsimp only at hx
  obtain ⟨fx, hfx, hfxs⟩ := fixed_spec ctx.config ctx.request answer address
  rw [hfx, bind_ok] at hx
  obtain ⟨⟨o1, d5, out1⟩, henc⟩ := encode_total ctx.config ctx.request ctx.joined answer fx d4 out
      h.sound hd4 h.room h.req.prlIn hfxs.overload
  have hl := encode_len ctx.config ctx.request ctx.joined answer fx d4 out h.sound hd4 h.room
      h.req.prlIn hfxs.overload o1 d5 out1 henc
  simp only [henc, bind_ok, uncurry_apply_pair] at hx
  cases o1 with
  | none =>
    simp only [ok.injEq] at hx
    subst hx
    exact hl
  | some n =>
    simp only [DhcpEncode.slice_idx _ _ hpool, bind_ok] at hx
    obtain ⟨dst, hdst⟩ := destination_total ctx.config ctx.request answer address
      (ctx.config.pools.val[ctx.pool.val]'hpool).server_address h.req.hlenLe
    simp only [hdst, bind_ok, ok.injEq] at hx
    subst hx
    exact hl

end DhcpServerOutLen
