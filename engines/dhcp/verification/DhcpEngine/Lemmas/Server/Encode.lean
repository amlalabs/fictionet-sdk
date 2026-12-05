import DhcpEngine.Lemmas.Server.Draft
import DhcpOrder
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Reply.Answer
import DhcpEngine.Effect.Server.Reply.Flags
import DhcpEngine.Effect.Server.Reply.Ciaddr
import DhcpEngine.Effect.Server.Reply.Siaddr
import DhcpEngine.Effect.Server.Reply.Fixed
import DhcpEngine.Effect.Server.Request.Broadcast

/-! # A reply's encoding (`engines/dhcp/src/server/reply.rs`)

`reply::encode` orders a draft's options (`order_reply_options`) and encodes
the message into the first 548 octets of the reply buffer
(`encode_message`). `encode_spec`: an encoding it returns is a `Conforms`
encoding of `replyMsg`, the message the fixed fields and the draft's options
describe, and meets `ServerBytesMust` and `ServerOrderMust` for any reply to
a request with the same parameter request list and a maximum message size
of at least 576 octets. `DhcpOrder.reply_encode_sound` needs a request with
a parameter request list; one without has the empty list's order, and its
size limit is the 576 octets of a request with no option 57.

`fixed_spec` is the fixed part of the reply (RFC 2131 Table 3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft

namespace DhcpServerEncode

/-- The value of option `c` in the (code, value) pairs `l`: the first pair
of the code. -/
def optsOf (l : List (U8 × List U8)) (c : UInt8) : Option Dhcp.Bytes :=
  (l.find? (fun p => oct p.1 == c)).map (fun p => octs p.2)

/-- No option entries. -/
def noEntries : Slice dhcp.OptionEntry := Array.to_slice (Aeneas.Std.Array.empty dhcp.OptionEntry)

/-- No octets. -/
def noOctets : Slice U8 := Array.to_slice (Aeneas.Std.Array.empty U8)

/-- The message the fixed fields `fx`, 'sname', 'file' and the options `l`
describe (`DhcpEncode.targetMessage` with the options read as pairs). -/
def replyMsg (fx : dhcp.Fixed) (sname file : Slice U8) (l : List (U8 × List U8)) :
    Dhcp.Message :=
  { DhcpEncode.targetMessage fx sname file noEntries noOctets with opts := optsOf l }

/-- 'sname' of a reply: empty in a DHCPNAK (RFC 2131 Table 3). -/
def snameOf (c : server.config.Config) : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Aeneas.Std.Array.empty U8)
  | _ => c.server_name

/-- 'file' of a reply: empty in a DHCPNAK (RFC 2131 Table 3). -/
def fileOf (c : server.config.Config) : server.reply.Answer → Slice U8
  | .Nak => Array.to_slice (Aeneas.Std.Array.empty U8)
  | _ => c.boot_file

/-- The parameter request list as the spec reads it (`Message.prl`). -/
def prlOf (r : server.request.Request) (j : List U8) : Option Dhcp.Bytes :=
  if r.prl.present then some (octs (DhcpServerStep.valueOf j r.prl)) else none

private theorem slice_take {α : Type} (l : List α) (u p q : Nat) (h : q ≤ u) :
    (l.take u).slice p q = l.slice p q := by
  simp only [List.slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- The message an encoding of a draft means. -/
theorem target_eq (fx : dhcp.Fixed) (sname file : Slice U8) (d : server.select.Draft)
    (hd : DraftOk d) (opts : Slice dhcp.OptionEntry) (vals : Slice U8)
    (hopts : opts.val = d.entries.val.take d.count.val)
    (hvals : vals.val = d.values.val.take d.used.val) :
    DhcpEncode.targetMessage fx sname file opts vals = replyMsg fx sname file (itemsOf d) := by
  have ho : (DhcpEncode.targetMessage fx sname file opts vals).opts = optsOf (itemsOf d) := by
    funext c
    simp only [DhcpEncode.targetMessage, optsOf, itemsOf, List.find?_map, hopts]
    cases hf : (d.entries.val.take d.count.val).find? (fun e => DhcpRead.ofW e.code == c) with
    | none =>
      have hf' : (d.entries.val.take d.count.val).find?
          ((fun p : U8 × List U8 => oct p.1 == c) ∘
            (fun e => (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)))) = none := by
        rw [← hf]; rfl
      rw [hf']; rfl
    | some e =>
      have hf' : (d.entries.val.take d.count.val).find?
          ((fun p : U8 × List U8 => oct p.1 == c) ∘
            (fun e => (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)))) = some e := by
        rw [← hf]; rfl
      rw [hf']
      have hmem := List.mem_of_find?_eq_some hf
      have hb := hd.bounds e hmem
      simp only [Option.map_some, DhcpOptionKind.entryBytes, hvals, slice_take _ _ _ _ hb, octs]
      rfl
  unfold replyMsg
  rw [← ho]
  rfl

/-- Fixed-header fields produced by `reply::fixed` (RFC 2131 Table 3). -/
structure FixedFields (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y : U32) (fx : dhcp.Fixed) : Prop where
  overload : fx.overload = .None
  chaddr : fx.chaddr = r.chaddr
  op : fx.header.op = 2#u8
  htype : fx.header.htype = r.header.htype
  hlen : fx.header.hlen = r.header.hlen
  hops : fx.header.hops = 0#u8
  xid : fx.header.xid = r.header.xid
  secs : fx.header.secs = 0#u16
  flags : fx.header.flags.val =
    (if (isNak answer = true ∧ r.header.giaddr ≠ 0#u32) ∨ 32768 ≤ r.header.flags.val
      then 32768 else 0)
  ciaddr : fx.header.ciaddr = (if isAck answer = true then r.header.ciaddr else 0#u32)
  yiaddr : fx.header.yiaddr = y
  siaddr : fx.header.siaddr = (if isNak answer = true then 0#u32 else c.boot_server)
  giaddr : fx.header.giaddr = r.header.giaddr

/-- `reply::fixed`: the fixed fields of a reply (RFC 2131 Table 3). -/
theorem fixed_spec (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y : U32) :
    ∃ fx, server.reply.fixed c r answer y = ok fx ∧ FixedFields c r answer y fx := by
  obtain ⟨fx, hfx, hh, hc, ho⟩ := DhcpServerReply.fixed_eq c r answer y _ _ _
    (DhcpServerReply.flags_eq r answer _ (DhcpServerReply.broadcast_eq r))
    (DhcpServerReply.ciaddr_eq r answer) (DhcpServerReply.siaddr_eq c answer)
  refine ⟨fx, hfx, ?_⟩
  have hb : (r.header.flags >= 32768#u16) ↔ 32768 ≤ r.header.flags.val := Iff.rfl
  cases answer <;>
  · by_cases hf : 32768 ≤ r.header.flags.val <;>
    by_cases hg : r.header.giaddr = 0#u32 <;>
    · constructor <;> simp [hh, hc, ho, hf, hg, hb, isNak, isAck]

/-- A request with the parameter request list `p` and no other option. -/
def withPrl (p : Dhcp.Bytes) : Dhcp.Message :=
  { Dhcp.Examples.discoverMessage with opts := fun c => if c = 55 then some p else none }

/-- The facts of one encoding, from `DhcpOrder.reply_encode_sound`. -/
theorem encode_facts (r : server.request.Request) (j : List U8) (fx : dhcp.Fixed) (sn fl : Slice U8)
    (d : server.select.Draft) (hd : DraftOk d)
    (ps : Slice U8) (hps : ps.val = DhcpServerStep.valueOf j r.prl)
    (s1 e' : Slice dhcp.OptionEntry) (hs1 : s1.val = d.entries.val.take d.count.val)
    (hord : dhcp.order_reply_options ps s1 = ok e')
    (v' : Slice U8) (hv' : v'.val = d.values.val.take d.used.val)
    (w w2 out' : Slice U8) (hw : w.val.length = 548) (n : Usize) (hov : fx.overload = .None)
    (henc : dhcp.encode_message fx sn fl e' v' w = ok (.Ok n, w2))
    (hout' : out'.val.take n.val = w2.val.take n.val) (hn' : w2.val.length ≤ out'.val.length) :
    let b := octs (out'.val.take n.val)
    let m := replyMsg fx sn fl (itemsOf d)
    n.val ≤ 548 ∧ n.val ≤ out'.val.length ∧ Dhcp.Conforms b m ∧
    ∀ s : Dhcp.ServerSend, s.req.prl = prlOf r j →
      (∀ k, s.req.u16Opt 57 = some k → 576 ≤ k.toNat) →
      Dhcp.ServerBytesMust s b ∧ Dhcp.ServerOrderMust s m b := by
  intro b m
  let s' : Dhcp.ServerSend := .nak (withPrl (DhcpDecode.wire ps))
  have h57 : s'.req.u16Opt 57 = none := by
    simp [s', withPrl, Dhcp.ServerSend.req, Dhcp.Message.u16Opt, Dhcp.Message.value]
  have hsize : match s'.req.u16Opt 57 with
      | some k => min w.val.length 65507 + Dhcp.ipUdpHeaders ≤ k.toNat
      | none => min w.val.length 65507 + Dhcp.ipUdpHeaders ≤ 576 := by
    rw [h57]; simp [Dhcp.ipUdpHeaders, hw]
  have hprl' : s'.req.prl = some (DhcpDecode.wire ps) := by
    simp [s', withPrl, Dhcp.ServerSend.req, Dhcp.Message.prl]
  obtain ⟨hconf, hinreq, hbytes, ⟨-, -⟩⟩ :=
    DhcpOrder.reply_encode_sound s' fx sn fl ps s1 e' v' w w2 n hov hord henc hprl' hsize
  obtain ⟨hl, -, hlim, -⟩ := DhcpEncode.encode_message_sound fx sn fl e' v' w w2 n henc
  have hb : b = (w2.val.take n.val).map DhcpRead.ofW := by
    simp only [b, hout']; rfl
  have hm : DhcpEncode.targetMessage fx sn fl s1 v' = m := target_eq fx sn fl d hd s1 v' hs1 hv'
  have hn : n.val ≤ 548 := by rw [hw] at hlim; omega
  refine ⟨hn, by omega, ?_, ?_⟩
  · rw [hb, ← hm]; exact hconf
  · intro s hs hk
    obtain ⟨hb1, hb2⟩ := hbytes
    rw [h57] at hb2
    refine ⟨⟨fun rd hrd => hb1 rd (by rw [hb] at hrd; exact hrd), ?_⟩, ?_⟩
    · rw [hb]
      cases hs57 : s.req.u16Opt 57 with
      | none => exact hb2
      | some k => have := hk k hs57; simp only at hb2 ⊢; omega
    · intro l hl hnot
      rw [hs] at hl
      unfold prlOf at hl
      split at hl
      · rw [Option.some.injEq] at hl
        subst hl
        have hw' : DhcpDecode.wire ps = octs (DhcpServerStep.valueOf j r.prl) := by
          rw [← hps]; rfl
        rw [hw'] at hinreq
        exact absurd (by rw [hb]; exact hinreq) hnot
      · cases hl

/-- Postconditions of `reply::encode`: length bounds, wire conformance, and
RFC byte/order requirements. -/
structure EncodeSpec (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft)
    (out : Slice U8) (n : Usize) (out' : Slice U8) : Prop where
  len_le_548 : n.val ≤ 548
  len_le_out : n.val ≤ out'.val.length
  conforms : Dhcp.Conforms (octs (out'.val.take n.val))
    (replyMsg fx (snameOf c answer) (fileOf c answer) (itemsOf d))
  bytes_order : ∀ s : Dhcp.ServerSend, s.req.prl = prlOf r j.val →
    (∀ k, s.req.u16Opt 57 = some k → 576 ≤ k.toNat) →
    Dhcp.ServerBytesMust s (octs (out'.val.take n.val)) ∧
    Dhcp.ServerOrderMust s (replyMsg fx (snameOf c answer) (fileOf c answer) (itemsOf d))
      (octs (out'.val.take n.val))
  out_len : out'.val.length = out.val.length

/-- `reply::encode`: a reply it encodes is a `Conforms` encoding of the
draft's message, within 548 octets, and meets the byte and order MUSTs. -/
theorem encode_spec (c : server.config.Config) (r : server.request.Request) (j : Slice U8)
    (answer : server.reply.Answer) (fx : dhcp.Fixed) (d : server.select.Draft) (out : Slice U8)
    (n : Usize) (d' : server.select.Draft) (out' : Slice U8)
    (hd : DraftOk d) (hnd : ((itemsOf d).map Prod.fst).Nodup)
    (hout : 548 ≤ out.val.length) (hprl : r.prl.start.val + r.prl.length.val ≤ j.val.length)
    (hov : fx.overload = .None)
    (h : server.reply.encode c r j answer fx d out = ok (some n, d', out')) :
    EncodeSpec c r j answer fx d out n out' := by
  have hR : server.budget.REPLY_BYTES_MAX.val = 548 := DhcpServerEffect.REPLY_BYTES_MAX_val
  have hcnt := hd.count
  have hroom := hd.room
  have hel := entries_length d
  have hvl := values_length d
  unfold server.reply.encode at h
  obtain ⟨ps, hps, hpsv⟩ := value_spec r.prl j hprl
  rw [hps, bind_ok] at h
  obtain ⟨⟨s1, back⟩, hs1, hs1v⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice d.entries { «end» := d.count }
      (by change d.count.val ≤ (160#usize).val; simp; omega))
  obtain ⟨hs1val, -, hback⟩ := hs1v
  rw [hs1, bind_ok₂] at h
  have hs1t : s1.val = d.entries.val.take d.count.val := by rw [hs1val]; simp [List.slice]
  have hnd1 : (s1.val.map (·.code)).Nodup := by
    rw [hs1t]
    have : (itemsOf d).map Prod.fst = (d.entries.val.take d.count.val).map (·.code) := by
      simp [itemsOf, List.map_map]; rfl
    rw [← this]; exact hnd
  obtain ⟨s2, hs2, hperm, ⟨-, -⟩⟩ := DhcpOrder.order_reply_options_spec ps s1 hnd1
  rw [hs2, bind_ok] at h
  have hs2l : s2.val.length = d.count.val := by
    rw [hperm.length_eq, hs1t]; simp; omega
  have hbackv : (back s2).val = d.entries.val.setSlice! 0 s2.val := hback s2
  simp only [Array.index_SliceIndexRangeToUsizeSlice] at h
  obtain ⟨e', he', he'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.count }
      (back s2).to_slice (by
        change d.count.val ≤ (back s2).to_slice.val.length
        simp [Array.to_slice, hbackv]; omega))
  rw [he', bind_ok] at h
  have he'eq : e' = s2 := by
    apply (Slice.eq_iff _ _).mpr
    have hts : (back s2).to_slice.val = (back s2).val := by simp [Array.to_slice]
    rw [he'v.1, hts, hbackv]
    simp only [List.slice, List.drop_zero, Nat.sub_zero]
    rw [DhcpEncode.setSlice_eq_append _ _ _ (by simp; omega)]
    simp [hs2l]
  obtain ⟨v', hv', hv'v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := d.used }
      d.values.to_slice (by change d.used.val ≤ d.values.to_slice.val.length; simp; omega))
  rw [hv', bind_ok] at h
  have hv't : v'.val = d.values.val.take d.used.val := by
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
  have hord : dhcp.order_reply_options ps s1 = ok e' := by rw [he'eq]; exact hs2
  have key : ∀ sn fl w2, dhcp.encode_message fx sn fl e' v' w = ok (.Ok n, w2) →
      out' = back1 w2 →
      sn = snameOf c answer → fl = fileOf c answer →
      EncodeSpec c r j answer fx d out n out' := by
    intro sn fl w2 henc hout' hsn hfl
    subst hsn hfl
    obtain ⟨hl2, -⟩ := DhcpEncode.encode_message_sound fx _ _ e' v' w w2 n henc
    have h548 : w2.val.length = 548 := by rw [hl2, hwl]
    have hset : out'.val = out.val.setSlice! 0 w2.val := by rw [hout']; exact hback1 w2
    have happ : out'.val = w2.val ++ out.val.drop 548 := by
      rw [hset, DhcpEncode.setSlice_eq_append _ _ _ (by rw [h548]; omega)]
      simp [h548]
    obtain ⟨hf1, hf2, hf3, hf4⟩ := encode_facts r j.val fx _ _ d hd ps hpsv s1 e' hs1t hord v' hv't w w2 out' hwl n
      hov henc
      (by rw [happ, List.take_append_of_le_length (by
            obtain ⟨-, -, hlim, -⟩ := DhcpEncode.encode_message_sound fx _ _ e' v' w w2 n henc
            rw [h548]; rw [hwl] at hlim; omega)])
      (by rw [happ]; simp)
    exact {
      len_le_548 := hf1
      len_le_out := hf2
      conforms := hf3
      bytes_order := hf4
      out_len := by rw [happ, List.length_append, h548, List.length_drop]; omega
    }
  cases answer <;>
  · simp only [lift, bind_ok, ↓reduceIte, Bool.false_eq_true] at h ⊢
    obtain ⟨⟨w1, e1⟩, hin, h⟩ := DhcpEncode.bind_eq_ok h
    obtain ⟨⟨e2, w2⟩, henc, hin⟩ := DhcpEncode.bind_eq_ok hin
    change ok (w2, e2) = ok (w1, e1) at hin
    simp only [Result.ok.injEq, Prod.mk.injEq] at hin
    obtain ⟨rfl, rfl⟩ := hin
    cases e2 with
    | Ok n' =>
      change ok (some n', _, back1 w2) = ok (some n, d', out') at h
      simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -, hout'⟩ := h
      exact key _ _ w2 henc hout'.symm rfl rfl
    | Err _ =>
      change ok (none, _, back1 w2) = ok (some n, d', out') at h
      simp at h

end DhcpServerEncode
