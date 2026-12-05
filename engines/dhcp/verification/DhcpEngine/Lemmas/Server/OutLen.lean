import DhcpEngine.Lemmas.Server.Encode.Ok
import DhcpEngine.Lemmas.Server.Total.Grant
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Dhcp.Limits
import DhcpEngine.Effect.Dhcp.Overload

/-! # A reply buffer keeps its length

`grant_len`: `grant` (`engines/dhcp/src/server/receive.rs`) hands back a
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
    (hov : fixed.overload = .None) (hvl : values.val.length ≤ 65507)
    (hout : out.val.length ≤ 65507)
    (r : core.result.Result Usize dhcp.EncodeError) (out' : Slice U8)
    (h : dhcp.encode_message fixed sname file options values out = ok (r, out')) :
    out'.val.length = out.val.length := by
  unfold dhcp.encode_message dhcp.encode_message_padded at h
  obtain ⟨r0, out1, hwf, ⟨hl1, -⟩⟩ := write_fixed_spec fixed sname file out
  rw [hwf, DhcpEncodeTotal.bind_ok₂] at h
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hl1
  | Ok u =>
    simp only [Library.result_branch_ok, bind_ok] at h
    obtain ⟨tc, htc⟩ := DhcpEncodeTotal.validate_options_total fixed options values hvl
    rw [htc, bind_ok] at h
    cases tc with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hl1
    | Ok tc =>
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc htc
      simp only [Library.result_branch_ok, bind_ok] at h
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpEffect.max_message_val
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpEffect.min_message_val
      have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
        change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
      simp only [hlim_not_gt, ↓reduceIte, bind_ok] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact hl1
      rename_i hroom
      have hroom' : 240 < out1.val.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom
        have := hroom.1
        change ¬ (out1.val.length ≤ dhcp.MIN_MESSAGE.val) at this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1)
        (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
      have hi1v' : i1.val = out1.val.length - 240 := by
        have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
        (by scalar_tac))
      have hocv' : opt_cap.val = out1.val.length - 241 := by simp at hocv; omega
      rw [hi1, bind_ok, hoc, bind_ok] at h
      split at h
      · rename_i hdir
        have hdir' : tc.val ≤ opt_cap.val := (UScalar.le_equiv _ _).1 hdir
        obtain ⟨dlen, out2, hdirect, ⟨hdlenv, hl2, -⟩⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hdirect, DhcpEncodeTotal.bind_ok₂] at h
        have hng : ¬ (0#usize > dlen) := by
          intro h; have := (UScalar.lt_equiv _ _).1 h; simp at this
        simp only [hng, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        rw [← h.2, hl2, hl1]
      · rename_i hdir
        have hdir' : opt_cap.val < tc.val := DhcpEncodeTotal.nle hdir
        rw [hov] at h
        simp only [DhcpEffect.overload_file_eq, DhcpEffect.overload_sname_eq, DhcpEffect.usesFile,
          DhcpEffect.usesSname, Bool.false_eq_true, ↓reduceIte,
          bind_ok] at h
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc)
          (y := opt_cap) (by omega))
        obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize)
          (y := 0#usize) (by scalar_tac))
        rw [hneed, bind_ok, hz, bind_ok] at h
        have hgt : need > z := by
          change z.val < need.val; simp at hneedv hzv; omega
        simp only [hgt, ↓reduceIte] at h
        split at h <;>
        · simp only [ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact hl1

/-- `reply::encode` keeps the length of the reply buffer, with a reply or
without. -/
theorem encode_len (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hd : DraftOk d) (hout : 548 ≤ out.val.length)
    (hprl : r.prl.start.val + r.prl.length.val ≤ j.val.length)
    (hov : fx.overload = .None) (o : Option Usize) (d' : server.select.Draft) (out' : Slice U8)
    (h : server.reply.encode c r j answer fx d out = ok (o, d', out')) :
    out'.val.length = out.val.length := by
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hcnt := hd.count
  have hroom := hd.room
  have hel := entries_length d
  have hvl := values_length d
  unfold server.reply.encode at h
  obtain ⟨ps, hps, -⟩ := value_spec r.prl j hprl
  rw [hps, bind_ok] at h
  obtain ⟨⟨s1, back⟩, hs1, hs1v⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice d.entries { «end» := d.count }
      (by change d.count.val ≤ (160#usize).val; simp; omega))
  obtain ⟨-, -, hback⟩ := hs1v
  rw [hs1, bind_ok₂] at h
  obtain ⟨s2, hs2, -⟩ := DhcpEncodeTotal.order_reply_options_total ps s1
  rw [hs2, bind_ok] at h
  have hbackv : (back s2).val = d.entries.val.setSlice! 0 s2.val := hback s2
  simp only [Array.index_SliceIndexRangeToUsizeSlice] at h
  obtain ⟨e', he', -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.count }
      (back s2).to_slice (by
        change d.count.val ≤ (back s2).to_slice.val.length
        simp [Array.to_slice, hbackv]; omega))
  rw [he', bind_ok] at h
  obtain ⟨v', hv', hv'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.used }
      d.values.to_slice (by change d.used.val ≤ d.values.to_slice.val.length; simp; omega))
  rw [hv', bind_ok] at h
  have hv'l : v'.val.length ≤ 548 := by
    rw [hv'v.1]; simp [Array.to_slice, List.slice]
  simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] at h
  obtain ⟨⟨w, back1⟩, hw, hwv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := server.budget.REPLY_BYTES_MAX } out
      (by change server.budget.REPLY_BYTES_MAX.val ≤ out.val.length; omega))
  obtain ⟨hwval, -, hback1⟩ := hwv
  rw [hw, bind_ok₂] at h
  have hwl : w.val.length = 548 := by
    rw [hwval]; simp [List.slice, hR]; omega
  have key : ∀ w2 : Slice U8, w2.val.length = 548 → out'.val = (back1 w2).val →
      out'.val.length = out.val.length := by
    intro w2 h548 hout'
    have hset : out'.val = out.val.setSlice! 0 w2.val := by rw [hout']; exact hback1 w2
    have happ : out'.val = w2.val ++ out.val.drop 548 := by
      rw [hset, DhcpEncode.setSlice_eq_append _ _ _ (by rw [h548]; omega)]
      simp [h548]
    rw [happ, List.length_append, h548, List.length_drop]
    omega
  cases answer <;>
  · simp only [snameOf, fileOf, lift, bind_ok, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨⟨w1, e1⟩, hin, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨⟨e2, w2⟩, henc, hin⟩ := DhcpEncode.bind_eq_ok hin
    change ok (w2, e2) = ok (w1, e1) at hin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hin
    obtain ⟨rfl, rfl⟩ := hin
    have hl2 := encode_message_len _ _ _ e' v' w hov (by omega) (by omega) e2 w2 henc
    cases e2 with
    | Ok n' =>
      change ok (some n', _, back1 w2) = ok (o, d', out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, hout'⟩ := h
      exact key w2 (by rw [hl2, hwl]) (by rw [hout'])
    | Err _ =>
      change ok (none, _, back1 w2) = ok (o, d', out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, hout'⟩ := h
      exact key w2 (by rw [hl2, hwl]) (by rw [hout'])

/-- `grant` keeps the length of the reply buffer, with a reply or without. -/
theorem grant_len {ctx m out}
    (h : Prem ctx.config ctx.pool ctx.key ctx.request ctx.joined m out)
    (hcount : ctx.binding.count.val ≤ 154)
    (hstored : ∀ e ∈ ctx.binding.entries.val.take ctx.binding.count.val, e.start.val + e.length.val ≤ 308)
    (answer : server.reply.Answer) (address : U32) (lease : Duration)
    (hl0 : lease ≠ .Seconds 0#u32) (x)
    (hx : server.receive.grant ctx answer address lease out = ok x) :
    x.2.val.length = out.val.length := by
  have hsel := sel_of h ctx.binding hcount hstored
  have hpool := h.pool
  have hpo := (DhcpServerSound.sound_pools ctx.config h.sound).1 ctx.pool.val hpool
  have hp1 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).renewal_time := by
    intro d hd
    cases d with
    | Seconds n => exact hpo.renewal n hd
    | Infinity => trivial
  have hp2 : DhcpServerComputed.WireOpt (ctx.config.pools.val[ctx.pool.val]'hpool).rebinding_time := by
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
  rw [bind_pair _ bg d4 _ hgo] at hx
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
  obtain ⟨⟨o1, d5, out1⟩, henc⟩ := encode_total ctx.config ctx.request ctx.joined answer fx d4 out hd4 h.room h.req.prlIn hfxs.overload
  have hl := encode_len ctx.config ctx.request ctx.joined answer fx d4 out hd4 h.room h.req.prlIn hfxs.overload o1 d5 out1 henc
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
