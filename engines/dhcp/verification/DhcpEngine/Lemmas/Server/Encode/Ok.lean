import DhcpEngine.Lemmas.Server.Encode
import DhcpEngine.Lemmas.Server.Picks
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Dhcp.Limits

/-! # When `reply::encode` succeeds

`encode_message_ok`: `encode_message` succeeds on a 548-octet window when
the fixed fields and the options are ones it accepts (`FixedInputsOk`,
`OptionsValid`) and the options fit the 307 octets of the options field.
`optionsValid_of_items` reads `OptionsValid` off a draft's (code, value)
pairs, in any order of its entries. `encode_ok`: `reply::encode` then
returns an encoding. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg DhcpServerPicks DhcpServerReplyMsg
  DhcpServerEncode

namespace DhcpServerEncodeOk

theorem encode_message_ok (fx : dhcp.Fixed) (sn fl : Slice U8) (opts : Slice dhcp.OptionEntry)
    (vals w : Slice U8) (hw : w.val.length = 548) (hfix : DhcpEncode.FixedInputsOk fx sn fl w)
    (hval : DhcpEncode.OptionsValid fx opts vals)
    (hcost : (opts.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum ≤ 307) :
    ∃ n w2, dhcp.encode_message fx sn fl opts vals w = ok (.Ok n, w2) := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, ⟨hl1, hwf_post⟩⟩ := DhcpEncode.write_fixed_spec fx sn fl w
  cases r0 with
  | Err e => exact absurd hfix hwf_post
  | Ok u =>
    rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
    obtain ⟨tc, hvo, htcv⟩ := DhcpEncode.validate_options_complete fx opts vals hval
    rw [hvo, bind_ok, Library.result_branch_ok, bind_ok]
    have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpEffect.max_message_val
    have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpEffect.min_message_val
    have hlim_not_gt : ¬ (Slice.len out1 > dhcp.MAX_MESSAGE) := by
      change ¬ (dhcp.MAX_MESSAGE.val < out1.val.length); omega
    have hnot_noroom : ((Slice.len out1 <= dhcp.MIN_MESSAGE) || (0#usize > Slice.len out1)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h1 | h2
      · have : out1.val.length ≤ 240 := by
          have := h1; change out1.val.length ≤ dhcp.MIN_MESSAGE.val at this; omega
        omega
      · have : out1.val.length < 0 := h2; omega
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1)
      (y := dhcp.MIN_MESSAGE) (by change dhcp.MIN_MESSAGE.val ≤ out1.val.length; omega))
    have hi1v' : i1.val = 308 := by
      have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
    obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
      (by scalar_tac))
    have hocv' : opt_cap.val = 307 := by simpa [hi1v'] using hocv.1
    dsimp only
    simp only [hlim_not_gt, ↓reduceIte, bind_ok, hnot_noroom, Bool.false_eq_true, hi1, hoc]
    have hdir : tc <= opt_cap := by change tc.val ≤ opt_cap.val; omega
    simp only [hdir, ↓reduceIte]
    obtain ⟨dlen, out2, hdirect, ⟨hdlenv, hl2, _, ⟨_, _, _⟩⟩⟩ :=
      DhcpEncode.emit_direct_spec fx.overload opts vals out1 hval.bounds (by omega)
    rw [hdirect, bind_ok₂]
    have hnot_pad : ¬ (0#usize > dlen) := by change ¬ (dlen.val < 0); omega
    simp only [hnot_pad, ↓reduceIte]
    exact ⟨dlen, out2, rfl⟩

theorem find?_perm {α : Type} (l l' : List α) (pr : α → Bool) (hp : l.Perm l')
    (huniq : ∀ x ∈ l, ∀ y ∈ l, pr x = true → pr y = true → x = y) :
    l.find? pr = l'.find? pr := by
  cases hf : l.find? pr with
  | none =>
    symm
    rw [List.find?_eq_none] at hf ⊢
    intro x hx
    exact hf x (hp.symm.subset hx)
  | some x =>
    have hxm := List.mem_of_find?_eq_some hf
    have hxk := List.find?_some hf
    cases hf' : l'.find? pr with
    | none =>
      rw [List.find?_eq_none] at hf'
      exact absurd hxk (hf' x (hp.subset hxm))
    | some y =>
      have hym := hp.symm.subset (List.mem_of_find?_eq_some hf')
      rw [huniq x hxm y hym hxk (List.find?_some hf')]

/-- What `encode_message` asks of the options a draft holds, as pairs. -/
structure ItemsOk (fx : dhcp.Fixed) (l : List (U8 × List U8)) : Prop where
  codes : ∀ p ∈ l, p.1 ≠ 0#u8 ∧ p.1 ≠ 255#u8 ∧ p.1 ≠ 52#u8 ∧ p.2.length ≤ 255
  kinds : ∀ p ∈ l, ∀ k, Dhcp.kindOf (oct p.1) = some k → (k.decode (octs p.2)).isSome = true
  type : ∃ t mt, (53#u8, [t]) ∈ l ∧ Dhcp.MessageType.ofCode t.val = some mt ∧
    ((fx.header.op = 1#u8) = (mt.fromClient = true))
  bcast : ∀ v, (28#u8, v) ∈ l →
    Dhcp.legalBroadcast ((optsOf l 1).map (fun x => Dhcp.word32 x 0)) (Dhcp.word32 (octs v) 0) = true
  cost : usedOf l + 2 * l.length ≤ 307

theorem slice_take' {α : Type} (l : List α) (u p q : Nat) (h : q ≤ u) :
    (l.take u).slice p q = l.slice p q := by
  simp only [List.slice, List.drop_take, List.take_take]
  congr 1
  omega

theorem minTlvCost_small (n : Nat) (h : n ≤ 255) : DhcpEncode.minTlvCost n = n + 2 := by
  unfold DhcpEncode.minTlvCost
  split
  · omega
  · have : (n - 1) / 255 = 0 := by apply Nat.div_eq_of_lt; omega
    rw [this]

theorem optionsValid_of_items (fx : dhcp.Fixed) (hov : fx.overload = .None)
    (d : server.select.Draft) (hd : DraftOk d) (hnd : ((itemsOf d).map Prod.fst).Nodup)
    (hok : ItemsOk fx (itemsOf d)) (e' : Slice dhcp.OptionEntry)
    (hp : e'.val.Perm (d.entries.val.take d.count.val)) (v' : Slice U8)
    (hv : v'.val = d.values.val.take d.used.val) :
    DhcpEncode.OptionsValid fx e' v' ∧
      (e'.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum ≤ 307 := by
  set L := d.entries.val.take d.count.val with hL
  let f : dhcp.OptionEntry → U8 × List U8 :=
    fun e => (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val))
  have hitems : itemsOf d = L.map f := rfl
  have hvl : v'.val.length = d.used.val := by
    rw [hv]; simp; have := hd.room; have := values_length d; omega
  have hmemL : ∀ e ∈ e'.val, e ∈ L := fun e he => hp.subset he
  have hfmem : ∀ e ∈ L, f e ∈ itemsOf d := fun e he => by
    rw [hitems]; exact List.mem_map_of_mem he
  have hbytes : ∀ e ∈ L, DhcpOptionKind.entryBytes e v' = octs (f e).2 := by
    intro e he
    simp only [DhcpOptionKind.entryBytes, hv, slice_take' _ _ _ _ (hd.bounds e he), octs, f]
    rfl
  have hlen : ∀ e ∈ L, (f e).2.length = e.len.val := by
    intro e he
    have := hd.bounds e he
    have := hd.room
    have := values_length d
    simp only [f, List.slice, List.length_take, List.length_drop]
    omega
  have hcodes : (L.map (·.code)).Nodup := by
    have : (itemsOf d).map Prod.fst = L.map (·.code) := by rw [hitems, List.map_map]; rfl
    rw [← this]; exact hnd
  have hnd' : (e'.val.map (·.code)).Nodup := (hp.map _).nodup_iff.mpr hcodes
  have hsum : (e'.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum ≤ 307 := by
    rw [(hp.map _).sum_eq]
    have hc := hok.cost
    have key : ∀ l : List dhcp.OptionEntry, (∀ e ∈ l, e ∈ L) →
        (l.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum =
          usedOf (l.map f) + 2 * (l.map f).length := by
      intro l hl
      induction l with
      | nil => simp [usedOf]
      | cons e l ih =>
        have heL := hl e List.mem_cons_self
        obtain ⟨_, _, _, h255⟩ := hok.codes (f e) (hfmem e heL)
        rw [hlen e heL] at h255
        simp only [List.map_cons, List.sum_cons, usedOf_cons, List.length_cons,
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), minTlvCost_small _ h255, hlen e heL]
        omega
    rw [key L (fun e he => he), ← hitems]
    exact hc
  refine ⟨{
    codes_ne := ?_, nodup := hnd', bounds := ?_, kind_ok := ?_,
    has_53 := ?_, ov_52 := ?_, bcast_ok := ?_, cost_le := by omega }, hsum⟩
  · intro i hi
    have he := hmemL _ (List.getElem_mem hi)
    have := hok.codes _ (hfmem _ he)
    exact ⟨this.1, this.2.1⟩
  · intro i hi
    have he := hmemL _ (List.getElem_mem hi)
    have := hd.bounds _ he
    omega
  · intro i hi k hk
    have he := hmemL _ (List.getElem_mem hi)
    rw [hbytes _ he]
    exact hok.kinds _ (hfmem _ he) k hk
  · obtain ⟨t, mt, hmem, ⟨hof, hfc⟩⟩ := hok.type
    rw [hitems] at hmem
    obtain ⟨e, heL, hef⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.symm.subset heL)
    have hc : e'.val[i].code = 53#u8 := by
      have := congrArg Prod.fst hef; exact this
    refine ⟨i, hi, mt, ⟨hc, ?_, ?_⟩⟩
    · rw [hbytes _ heL, hef]
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, octs, List.map_cons, List.map_nil,
        List.length_singleton, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Dhcp.byteAt, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [show (oct t).toNat = t.val from rfl, hof]
      rfl
    · exact hfc
  · refine ⟨fun _ i hi => ?_, fun h => absurd hov h⟩
    have he := hmemL _ (List.getElem_mem hi)
    exact (hok.codes _ (hfmem _ he)).2.2.1
  · intro i hi h28
    have he := hmemL _ (List.getElem_mem hi)
    have hfe : f e'.val[i] = (28#u8, (f e'.val[i]).2) := by simp [f, h28]
    have hb := hok.bcast _ (by rw [← hfe]; exact hfmem _ he)
    rw [hbytes _ he]
    have hmask : (e'.val.find? (fun e => e.code == 1#u8)).map
        (fun e => Dhcp.word32 (DhcpOptionKind.entryBytes e v') 0) =
        (optsOf (itemsOf d) 1).map (fun x => Dhcp.word32 x 0) := by
      rw [← find?_perm L e'.val (fun e => e.code == 1#u8) hp.symm (fun x hx y hy h1 h2 => by
        rw [beq_iff_eq] at h1 h2
        exact List.inj_on_of_nodup_map hcodes hx hy (h1.trans h2.symm))]
      unfold optsOf
      rw [hitems, List.find?_map]
      have hpred : ((fun p : U8 × List U8 => oct p.1 == (1 : UInt8)) ∘ f) =
          (fun e : dhcp.OptionEntry => e.code == 1#u8) := by
        funext e; simp only [Function.comp, f]; exact oct_beq e.code 1#u8
      rw [hpred]
      cases hfind : L.find? (fun e => e.code == 1#u8) with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.some.injEq]
        rw [hbytes e (List.mem_of_find?_eq_some hfind)]
    rw [hmask]
    exact hb

/-- `reply::encode` succeeds on a draft `encode_message` accepts. -/
theorem encode_ok (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hd : DraftOk d) (hnd : ((itemsOf d).map Prod.fst).Nodup)
    (hout : 548 ≤ out.val.length) (hprl : r.prl.start.val + r.prl.length.val ≤ j.val.length)
    (hov : fx.overload = .None)
    (hfix : ∀ w : Slice U8, w.val.length = 548 →
      DhcpEncode.FixedInputsOk fx (snameOf c answer) (fileOf c answer) w)
    (hok : ItemsOk fx (itemsOf d)) :
    ∃ n d' out', server.reply.encode c r j answer fx d out = ok (some n, d', out') := by
  obtain ⟨ps, hps, -⟩ := value_spec r.prl j hprl
  obtain ⟨s1, v', w, hs1t, hv't, hwt⟩ := run_slices d out hd hout
  have hnd1 : (s1.val.map (·.code)).Nodup := by
    rw [hs1t]
    have : (itemsOf d).map Prod.fst = (d.entries.val.take d.count.val).map (·.code) := by
      simp [itemsOf, List.map_map]; rfl
    rw [← this]; exact hnd
  obtain ⟨s2, hs2, hperm, -⟩ := DhcpOrder.order_reply_options_spec ps s1 hnd1
  have hwl : w.val.length = 548 := by rw [hwt, List.length_take]; omega
  have hp' : s2.val.Perm (d.entries.val.take d.count.val) := by
    rw [← hs1t]; exact hperm
  obtain ⟨hval, hcost⟩ := optionsValid_of_items fx hov d hd hnd hok s2 hp' v' hv't
  obtain ⟨n, w2, henc⟩ := encode_message_ok fx (snameOf c answer) (fileOf c answer) s2 v' w hwl
    (hfix w hwl) hval hcost
  obtain ⟨d', out', he, -⟩ := encode_of c r j answer fx d out hd hout ps s1 s2 v' w w2 (.Ok n)
    hps hs1t hs2 hv't hwt henc
  exact ⟨n, d', out', he⟩

end DhcpServerEncodeOk
