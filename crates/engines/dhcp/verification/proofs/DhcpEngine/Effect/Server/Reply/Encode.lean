import DhcpEngine.Lemmas.Server.Select.Items
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Lemmas.Server.CfgOk
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEncodeTotal

/-! # `reply::encode`, the one place proofs read it

`encode config request joined answer fixed draft out`: the draft's first
`count` entries in the order `order_reply_options` gives for the request's
parameter request list (`Octets::value`), written back into the draft, then
`encode_message` of them with the first `used` value octets into the first
548 octets of `out`; 'sname' and 'file' are empty in a DHCPNAK. The answer
is the encoded length, or none when `encode_message` refuses.
`encode_effect`: for a draft every server draft is (`DraftOk`) and a buffer
of at least 548 octets, `encode` answers exactly as an `EncodeRun` says.

Form: one outcome for a `DraftOk` draft. `EncodeRun` states it and
`encode_effect` is the iff; `encode_of` builds a run, from the slices it
reads (`RunSlices`, given by `run_slices`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerDraft DhcpServerEffect
open DhcpServerReplyCfg (CfgOk spanList)

set_option autoImplicit false

namespace DhcpServerEncode

/-- The octets a span of the values names. -/
def textOf (c : server.config.Config) (sp : server.config.Span) : Slice U8 :=
  Slice.from (spanList c.values.val sp) (by
    have := c.values.property
    simp only [spanList, List.length_take, List.length_drop]
    omega)

/-- `octets` reads them. -/
private theorem octets_text {c : server.config.Config} {sp : server.config.Span}
    (h : DhcpServerReplyCfg.SpanIn c.values sp) :
    server.config.octets c.values sp = ok (textOf c sp) := by
  obtain ⟨s, hs, hv⟩ := octets_eq c.values sp h
  rw [hs, (Slice.eq_iff s (textOf c sp)).2 (hv.trans (Slice.from_val _ _).symm)]

/-- 'sname' of a reply: empty in a DHCPNAK (RFC 2131 Table 3). -/
def snameOf (c : server.config.Config) : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Aeneas.Std.Array.empty U8)
  | _ => textOf c c.rules.server_name

/-- 'file' of a reply: empty in a DHCPNAK (RFC 2131 Table 3). -/
def fileOf (c : server.config.Config) : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Aeneas.Std.Array.empty U8)
  | _ => textOf c c.rules.boot_file

/-- What `encode` answers for `encode_message`'s answer: the length, or none. -/
def encodedLen : core.result.Result Usize dhcp.EncodeError → Option Usize
  | .Ok n => some n
  | .Err _ => none

/-- A run of `encode`: the parameter request list's octets, the ordered
entries (written back into the draft), the value octets, the 548-octet
window of `out`, and `encode_message`'s answer and window, written back
into `out`. -/
inductive EncodeRun (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8) :
    Option Usize → server.select.Draft → Slice U8 → Prop
  | run (o : Option Usize) (d' : server.select.Draft) (out' : Slice U8)
      (ps : Slice U8) (s1 s2 : Slice dhcp.OptionEntry) (v w w2 : Slice U8)
      (enc : core.result.Result Usize dhcp.EncodeError)
      (entries : Array dhcp.OptionEntry 160#usize)
      (value : server.request.Octets.value r.prl j = ok ps)
      (taken : s1.val = d.entries.val.take d.count.val)
      (order : dhcp.order_reply_options ps s1 = ok s2)
      (placed : entries.val = d.entries.val.setSlice! 0 s2.val)
      (values : v.val = d.values.val.take d.used.val)
      (window : w.val = out.val.take 548)
      (encode : dhcp.encode_message fx (snameOf c answer) (fileOf c answer) s2 v w = ok (enc, w2))
      (answered : o = encodedLen enc)
      (kept : d' = { d with entries := entries })
      (written : out'.val = out.val.setSlice! 0 w2.val) :
      EncodeRun c r j answer fx d out o d' out'

/-- The steps of `encode` before `encode_message`, as `EncodeRun` names
them: the slices it reads and writes back. -/
private theorem encode_head (c : server.config.Config) (r : server.request.Request)
    (j : Slice U8) (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft)
    (out : Slice U8) (hc : CfgOk c) (hd : DraftOk d) (hout : 548 ≤ out.val.length) (ps : Slice U8)
    (hps : server.request.Octets.value r.prl j = ok ps) :
    ∃ s1 s2 v w, ∃ back : Slice dhcp.OptionEntry → Array dhcp.OptionEntry 160#usize,
    ∃ back1 : Slice U8 → Slice U8,
      s1.val = d.entries.val.take d.count.val ∧
      dhcp.order_reply_options ps s1 = ok s2 ∧
      (back s2).val = d.entries.val.setSlice! 0 s2.val ∧
      v.val = d.values.val.take d.used.val ∧
      w.val = out.val.take 548 ∧
      (∀ w2 : Slice U8, (back1 w2).val = out.val.setSlice! 0 w2.val) ∧
      ∀ res, server.reply.encode c r j answer fx d out = ok res ↔
        ∃ enc w2, dhcp.encode_message fx (snameOf c answer) (fileOf c answer) s2 v w = ok (enc, w2)
            ∧
          res = (encodedLen enc, { d with entries := back s2 }, back1 w2) := by
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hcnt := hd.count
  have hroom := hd.room
  have hel := entries_length d
  have hvl := values_length d
  unfold server.reply.encode
  rw [hps, bind_ok]
  obtain ⟨⟨s1, back⟩, hs1, hs1v⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice d.entries { «end» := d.count }
      (by change d.count.val ≤ (160#usize).val; simp; omega))
  obtain ⟨hs1val, -, hback⟩ := hs1v
  rw [hs1, bind_ok₂]
  have hs1t : s1.val = d.entries.val.take d.count.val := by rw [hs1val]; simp [List.slice]
  obtain ⟨s2, hs2, hs2l⟩ := DhcpEncodeTotal.order_reply_options_total ps s1
  rw [hs2, bind_ok]
  have hs2l' : s2.val.length = d.count.val := by rw [hs2l, hs1t]; simp; omega
  have hbackv : (back s2).val = d.entries.val.setSlice! 0 s2.val := hback s2
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨e', he', he'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.count }
      (back s2).to_slice (by
        change d.count.val ≤ (back s2).to_slice.val.length
        simp [Array.to_slice, hbackv]; omega))
  rw [he', bind_ok]
  have he'eq : e' = s2 := by
    apply (Slice.eq_iff _ _).mpr
    have hts : (back s2).to_slice.val = (back s2).val := by simp [Array.to_slice]
    rw [he'v.1, hts, hbackv]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    rw [DhcpEncode.setSlice_eq_append _ _ _ (by simp; omega)]
    simp [hs2l']
  subst he'eq
  obtain ⟨v', hv', hv'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.used }
      d.values.to_slice (by change d.used.val ≤ d.values.to_slice.val.length; simp; omega))
  rw [hv', bind_ok]
  have hv't : v'.val = d.values.val.take d.used.val := by
    rw [hv'v.1]; simp [Array.to_slice, List.slice]
  simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨⟨w, back1⟩, hw, hwv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := server.budget.REPLY_BYTES_MAX } out
      (by change server.budget.REPLY_BYTES_MAX.val ≤ out.val.length; omega))
  obtain ⟨hwval, -, hback1⟩ := hwv
  rw [hw, bind_ok₂]
  have hwt : w.val = out.val.take 548 := by
    rw [hwval]; simp [List.slice, hR]
  refine ⟨s1, e', v', w, back, back1, hs1t, hs2, hbackv, hv't, hwt, hback1, fun res => ?_⟩
  cases answer <;>
  · simp only [snameOf, fileOf, octets_text hc.rules.sname.inside, octets_text hc.rules.file.inside,
      lift, bind_ok, ↓reduceIte, Bool.false_eq_true]
    constructor
    · intro h
      obtain ⟨⟨w1, e1⟩, hin, h⟩ := DhcpEncode.bind_eq_ok h
      obtain ⟨⟨e2, w2⟩, henc, hin⟩ := DhcpEncode.bind_eq_ok hin
      change ok (w2, e2) = ok (w1, e1) at hin
      simp only [Result.ok.injEq, Prod.mk.injEq] at hin
      obtain ⟨rfl, rfl⟩ := hin
      refine ⟨e2, w2, henc, ?_⟩
      cases e2 <;> exact (ok_inj h).symm
    · rintro ⟨enc, w2, henc, rfl⟩
      rw [henc, bind_ok₂, bind_ok₂]
      cases enc <;> rfl

/-- The slices a run of `encode` reads: the draft's first `count` entries,
its first `used` value octets, and the first 548 octets of `out`. -/
structure RunSlices (d : server.select.Draft) (out : Slice U8) where
  entries : Slice dhcp.OptionEntry
  values : Slice U8
  window : Slice U8
  entries_val : entries.val = d.entries.val.take d.count.val
  values_val : values.val = d.values.val.take d.used.val
  window_val : window.val = out.val.take 548

/-- The slices a run of `encode` reads exist for a `DraftOk` draft and a
buffer of at least 548 octets. -/
theorem run_slices (d : server.select.Draft) (out : Slice U8) (hd : DraftOk d)
    (hout : 548 ≤ out.val.length) : Nonempty (RunSlices d out) := by
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hcnt := hd.count
  have hroom := hd.room
  have hel := entries_length d
  have hvl := values_length d
  obtain ⟨⟨s1, _⟩, _, hs1v⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice d.entries { «end» := d.count }
      (by change d.count.val ≤ (160#usize).val; simp; omega))
  obtain ⟨v, _, hvv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.used }
      d.values.to_slice (by change d.used.val ≤ d.values.to_slice.val.length; simp; omega))
  obtain ⟨⟨w, _⟩, _, hwv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := server.budget.REPLY_BYTES_MAX } out
      (by change server.budget.REPLY_BYTES_MAX.val ≤ out.val.length; omega))
  exact ⟨{
    entries := s1, values := v, window := w
    entries_val := by rw [hs1v.1]; simp [List.slice]
    values_val := by rw [hvv.1]; simp [Array.to_slice, List.slice]
    window_val := by rw [hwv.1]; simp [List.slice, hR] }⟩

/-- Builds a run of `encode` from its parts: the answer, and `out` with
`encode_message`'s window written back. -/
theorem encode_of (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hc : CfgOk c) (hd : DraftOk d) (hout : 548 ≤ out.val.length)
    (ps : Slice U8) (s1 s2 : Slice dhcp.OptionEntry) (v w w2 : Slice U8)
    (enc : core.result.Result Usize dhcp.EncodeError)
    (hps : server.request.Octets.value r.prl j = ok ps)
    (ht : s1.val = d.entries.val.take d.count.val)
    (hord : dhcp.order_reply_options ps s1 = ok s2)
    (hv : v.val = d.values.val.take d.used.val)
    (hw : w.val = out.val.take 548)
    (henc : dhcp.encode_message fx (snameOf c answer) (fileOf c answer) s2 v w = ok (enc, w2)) :
    ∃ d' out', server.reply.encode c r j answer fx d out = ok (encodedLen enc, d', out') ∧
      out'.val = out.val.setSlice! 0 w2.val := by
  obtain ⟨s1', s2', v', w', back, back1, ht', hord', -, hv', hw', hwr', he⟩ :=
    encode_head c r j answer fx d out hc hd hout ps hps
  have e1 : s1 = s1' := (Slice.eq_iff _ _).mpr (ht.trans ht'.symm)
  rw [e1] at hord
  have e2 : s2' = s2 := ok_inj (hord'.symm.trans hord)
  have e3 : v' = v := (Slice.eq_iff _ _).mpr (hv'.trans hv.symm)
  have e4 : w' = w := (Slice.eq_iff _ _).mpr (hw'.trans hw.symm)
  exact ⟨_, back1 w2, (he _).2 ⟨enc, w2, by rw [e2, e3, e4]; exact henc, rfl⟩, hwr' w2⟩

/-- The effect lemma of `reply::encode`. -/
theorem encode_effect (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (hc : CfgOk c) (hd : DraftOk d) (hout : 548 ≤ out.val.length)
    (o : Option Usize) (d' : server.select.Draft) (out' : Slice U8) :
    server.reply.encode c r j answer fx d out = ok (o, d', out') ↔
      EncodeRun c r j answer fx d out o d' out' := by
  constructor
  · intro h
    obtain ⟨ps, hps⟩ : ∃ ps, server.request.Octets.value r.prl j = ok ps := by
      unfold server.reply.encode at h
      obtain ⟨ps, hps, -⟩ := bind_ok_iff.1 h
      exact ⟨ps, hps⟩
    obtain ⟨s1, s2, v, w, back, back1, ht, hord, hpl, hv, hw, hwr, he⟩ :=
      encode_head c r j answer fx d out hc hd hout ps hps
    obtain ⟨enc, w2, henc, hres⟩ := (he _).1 h
    simp only [Prod.mk.injEq] at hres
    obtain ⟨h1, h2, h3⟩ := hres
    exact .run o d' out' ps s1 s2 v w w2 enc (back s2) hps ht hord hpl hv hw henc h1 h2
      (by rw [h3]; exact hwr w2)
  · rintro ⟨ps, s1, s2, v, w, w2, enc, entries, hps, ht, hord, hpl, hv, hw, henc,
      hans, hkept, hwr⟩
    obtain ⟨s1', s2', v', w', back, back1, ht', hord', hpl', hv', hw', hwr', he⟩ :=
      encode_head c r j answer fx d out hc hd hout ps hps
    have e1 : s1 = s1' := (Slice.eq_iff _ _).mpr (ht.trans ht'.symm)
    rw [e1] at hord
    have e2 : s2' = s2 := ok_inj (hord'.symm.trans hord)
    have e3 : v' = v := (Slice.eq_iff _ _).mpr (hv'.trans hv.symm)
    have e4 : w' = w := (Slice.eq_iff _ _).mpr (hw'.trans hw.symm)
    have e5 : back s2' = entries := (Array.eq_iff _ _).mpr (hpl'.trans (by rw [e2, hpl]))
    refine (he _).2 ⟨enc, w2, by rw [e2, e3, e4]; exact henc, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨hans, by rw [hkept, e5], (Slice.eq_iff _ _).mpr (hwr.trans (hwr' w2).symm)⟩

end DhcpServerEncode
