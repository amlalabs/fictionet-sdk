import DhcpRfc

/-! # Inputs for the DHCP acceptance file

The DHCPDISCOVER of the spec's examples (`Dhcp.Examples.discover`: an
Ethernet client, BROADCAST set, option 53 of value 1 and 'end'), as a slice,
with what the spec reads in it. The acceptance file feeds it to broken
stand-ins of the translated functions, which answer it wrongly. Nothing
but `ProtoDhcpAcceptance.lean` imports this file: its facts are computed by the
kernel. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

namespace DhcpRfcCheck

/-- A slice of the given bytes. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- The DHCPDISCOVER as translated octets. -/
def discoverWire : Slice U8 :=
  sl (Dhcp.Examples.discover.map fun x => ⟨x.toBitVec⟩) (by simp only [List.length_map]; decide +kernel)

theorem discover_bytes :
    discoverWire.val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) = Dhcp.Examples.discover := by
  simp only [discoverWire, sl_val, List.map_map]
  conv_rhs => rw [← List.map_id Dhcp.Examples.discover]
  apply List.map_congr_left
  intro x _
  rfl

theorem discover_length : Dhcp.Examples.discover.length ≤ Usize.max := by
  have : Dhcp.Examples.discover.length = 244 := by decide +kernel
  rw [this]
  scalar_tac

theorem discover_lenOk : Dhcp.lenOk Dhcp.Examples.discover := by
  have : Dhcp.Examples.discover.length = 244 := by decide +kernel
  unfold Dhcp.lenOk
  rw [this]
  decide

/-- A decoder that rejects the DHCPDISCOVER as too short breaks the decoder
contract: it is long enough. -/
theorem tooShort_wrong (dec : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message)
    (h : dec Dhcp.Examples.discover = .error (.reject .tooShort)) : ¬ Dhcp.DecoderCorrect dec := by
  intro hc
  have hv := hc Dhcp.Examples.discover
  rw [h] at hv
  exact hv.2 discover_lenOk

/-- What the spec reads in the DHCPDISCOVER: no deviation, option 53 of
value 1, the BROADCAST bit set. -/
theorem discover_reading :
    (Dhcp.decode Dhcp.Examples.discover).map
      (fun r => (r.deviations, r.msg.opts 53, r.msg.broadcast)) = .ok ([], some [1], true) := by
  decide +kernel

theorem discover_read : ∃ rd, Dhcp.decode Dhcp.Examples.discover = .ok rd ∧
    rd.deviations = [] ∧ rd.msg.opts 53 = some [1] ∧ rd.msg.broadcast = true := by
  have e := discover_reading
  cases hd : Dhcp.decode Dhcp.Examples.discover with
  | error r => rw [hd] at e; cases e
  | ok rd =>
    rw [hd] at e
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at e
    exact ⟨rd, rfl, e.1, e.2.1, e.2.2⟩

/-- Every reading of the DHCPDISCOVER is that one. -/
theorem discover_facts {rd : Dhcp.Reading} (h : Dhcp.decode Dhcp.Examples.discover = .ok rd) :
    rd.deviations = [] ∧ rd.msg.opts 53 = some [1] ∧ rd.msg.broadcast = true := by
  obtain ⟨rd', hd, facts⟩ := discover_read
  rw [hd, Except.ok.injEq] at h
  subst h
  exact facts

theorem discover_conforms : ∃ m, Dhcp.Conforms Dhcp.Examples.discover m := by
  obtain ⟨rd, hd, hdev, -⟩ := discover_read
  exact ⟨rd.msg, rd, hd, rfl, hdev⟩

/-- The translated `decode` accepts the DHCPDISCOVER. -/
theorem discover_decoded : ∃ m, dhcp.decode discoverWire = ok (.Ok m) := by
  obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc discoverWire
  cases r with
  | Ok m => exact ⟨m, hr⟩
  | Err e =>
    rw [discover_bytes] at hv
    obtain ⟨rd, hd, -⟩ := discover_read
    rw [hd] at hv
    cases hv

/-- An index of no instances. -/
def emptyIndex : dhcp.Index :=
  ⟨Array.repeat 256#usize 0#u8, Array.repeat 256#usize 0#u16, Array.repeat 256#usize 0#u8⟩

/-- A slice of option entries. -/
def slOpt (l : List dhcp.OptionEntry) (h : l.length ≤ 4294967295 := by decide) :
    Slice dhcp.OptionEntry :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem slOpt_val (l : List dhcp.OptionEntry) (h : l.length ≤ 4294967295) :
    (slOpt l h).val = l :=
  Slice.from_val _ _

/-- A valid BOOTREPLY header (Ethernet, 6-byte chaddr). -/
def replyHeader : dhcp.Header :=
  ⟨2#u8, 1#u8, 6#u8, 0#u8, 0#u32, 0#u16, 0#u16, 0#u32, 0#u32, 0#u32, 0#u32⟩

/-- Fixed fields for a non-overloaded BOOTREPLY. -/
def replyFixed : dhcp.Fixed :=
  ⟨replyHeader, Array.repeat 16#usize 0#u8, .None⟩

/-- A 300-octet output buffer (fits inside the 576-octet default datagram limit). -/
def out300 : Slice U8 :=
  Slice.from (List.replicate 300 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem out300_len : out300.val.length = 300 := by
  simp only [out300, Slice.from_val, List.length_replicate]

/-- Values for option 53 (DHCPOFFER), option 3 (router 10.0.0.1), and
option 1 (subnet mask 255.255.255.0). -/
def replyVals : Slice U8 :=
  sl [2#u8, 10#u8, 0#u8, 0#u8, 1#u8, 255#u8, 255#u8, 255#u8, 0#u8]

/-- Options placed with router (3) before subnet mask (1), violating RFC 2132 §3.3
unless reordered by `order_reply_options`. -/
def replyOpts : Slice dhcp.OptionEntry :=
  slOpt [⟨53#u8, 0#usize, 1#usize⟩, ⟨3#u8, 1#usize, 4#usize⟩, ⟨1#u8, 5#usize, 4#usize⟩]

/-- A client request carrying an empty Parameter Request List and no option 57. -/
def replyReqMsg : Dhcp.Message where
  op := .bootRequest
  htype := 1
  hlen := 6
  hops := 0
  xid := 0
  secs := 0
  broadcast := false
  reservedFlags := 0
  ciaddr := 0
  yiaddr := 0
  siaddr := 0
  giaddr := 0
  chaddr := List.replicate 16 0
  sname := .text []
  file := .text []
  opts := fun c => if c == 55 then some [] else none

/-- A DHCPOFFER server send context for `replyReqMsg`. -/
def replySend : Dhcp.ServerSend := .offer replyReqMsg

theorem replySend_prl :
    replySend.req.prl = some ((sl []).val.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8))) := rfl

theorem replySend_size :
    match replySend.req.u16Opt 57 with
    | some n => min out300.val.length 65507 + Dhcp.ipUdpHeaders ≤ n.toNat
    | none => min out300.val.length 65507 + Dhcp.ipUdpHeaders ≤ 576 := by
  have hu : replySend.req.u16Opt 57 = none := by decide
  rw [hu, out300_len]
  decide

theorem decode_nil_ne_ok (rd : Dhcp.Reading) : Dhcp.decode [] ≠ .ok rd := by
  have h : Dhcp.decode [] = .error .tooShort := rfl
  rw [h]
  intro h1
  cases h1

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [bind_ok]

/-- Direct-path encoder completeness for any buffer up to 65507 octets where the
options fit in the options field without overload. -/
theorem encode_direct_ok (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (hout_le : out.val.length ≤ 65507)
    (hfix : DhcpEncode.FixedInputsOk fixed sname file out)
    (hval : DhcpEncode.OptionsValid fixed options values)
    (hfit : 240 + (options.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum + 1 ≤
      out.val.length) :
    ∃ len out', dhcp.encode_message fixed sname file options values out = ok (.Ok len, out') := by
  unfold dhcp.encode_message dhcp.encode_message_padded
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := DhcpEncode.write_fixed_spec fixed sname file out
  cases r0 with
  | Err e => exact absurd hfix hwf_post
  | Ok u =>
    rw [hwf, bind_ok₂, Library.result_branch_ok, bind_ok]
    obtain ⟨tc, hvo, htcv⟩ := DhcpEncode.validate_options_complete fixed options values hval
    rw [hvo, bind_ok, Library.result_branch_ok, bind_ok]
    have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
    have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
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
    have hi1v' : i1.val = out1.val.length - 240 := by
      have h1 := hi1v.1; change i1.val = out1.val.length - dhcp.MIN_MESSAGE.val at h1; omega
    obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize)
      (by scalar_tac))
    have hocv' : opt_cap.val = out1.val.length - 241 := by
      have h1 := hocv.1; change opt_cap.val = i1.val - 1 at h1; omega
    have hdir : tc <= opt_cap := by
      change tc.val ≤ opt_cap.val; omega
    dsimp only
    simp only [hlim_not_gt, ↓reduceIte, bind_ok, hnot_noroom, Bool.false_eq_true,
      hi1, hoc, hdir]
    obtain ⟨dlen, out2, hdirect, -, -, -, -, -, -⟩ :=
      DhcpEncode.emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
    rw [hdirect, bind_ok₂]
    have hnot_pad : ¬ (0#usize > dlen) := by change ¬ (dlen.val < 0); omega
    simp only [hnot_pad, ↓reduceIte]
    exact ⟨dlen, out2, rfl⟩

theorem replyFixed_ok : DhcpEncode.FixedInputsOk replyFixed (sl []) (sl []) out300 where
  room := by rw [out300_len]; omega
  op := Or.inr rfl
  hlen := by decide
  sname := fun _ => ⟨by simp, by simp [DhcpDecode.wire]⟩
  file := fun _ => ⟨by simp, by simp [DhcpDecode.wire]⟩

private theorem replyOpts_getElem (i : Nat) (hi : i < replyOpts.val.length) :
    replyOpts.val[i]'hi = ⟨53#u8, 0#usize, 1#usize⟩ ∨
    replyOpts.val[i]'hi = ⟨3#u8, 1#usize, 4#usize⟩ ∨
    replyOpts.val[i]'hi = ⟨1#u8, 5#usize, 4#usize⟩ := by
  have hlt : i < 3 := by simpa [replyOpts] using hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem replyOpts_valid : DhcpEncode.OptionsValid replyFixed replyOpts replyVals where
  codes_ne := by
    intro i hi
    rcases replyOpts_getElem i hi with h | h | h <;> rw [h] <;> decide
  nodup := by decide
  bounds := by
    intro i hi
    rcases replyOpts_getElem i hi with h | h | h <;> rw [h] <;> decide
  kind_ok := by
    intro i hi k hk
    rcases replyOpts_getElem i hi with h | h | h
    · rw [h] at hk ⊢
      have hko : Dhcp.kindOf (DhcpRead.ofW (53#u8)) = some .messageType := by decide
      rw [hko, Option.some.injEq] at hk; subst hk; decide +kernel
    · rw [h] at hk ⊢
      have hko : Dhcp.kindOf (DhcpRead.ofW (3#u8)) = some (.addrs 4) := by decide
      rw [hko, Option.some.injEq] at hk; subst hk; decide +kernel
    · rw [h] at hk ⊢
      have hko : Dhcp.kindOf (DhcpRead.ofW (1#u8)) = some .subnetMask := by decide
      rw [hko, Option.some.injEq] at hk; subst hk; decide +kernel
  has_53 := ⟨0, by decide, .offer, rfl, by decide +kernel,
    by simp [replyFixed, replyHeader, Dhcp.MessageType.fromClient]⟩
  ov_52 := ⟨fun _ i hi => by
    rcases replyOpts_getElem i hi with h | h | h <;> rw [h] <;> decide,
    fun h => absurd rfl h⟩
  bcast_ok := by
    intro i hi hc28
    rcases replyOpts_getElem i hi with h | h | h <;> rw [h] at hc28 <;>
      exact absurd hc28 (by decide)
  cost_le := by decide +kernel

theorem replyOpts_perm_valid (opts' : Slice dhcp.OptionEntry)
    (hperm : opts'.val.Perm replyOpts.val) :
    DhcpEncode.OptionsValid replyFixed opts' replyVals ∧
      (opts'.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum = 15 := by
  have hmem_idx : ∀ i (hi : i < opts'.val.length),
      ∃ j, ∃ hj : j < replyOpts.val.length, opts'.val[i]'hi = replyOpts.val[j]'hj := by
    intro i hi
    have hmem : opts'.val[i]'hi ∈ replyOpts.val := hperm.subset (List.getElem_mem hi)
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    exact ⟨j, hj, heq.symm⟩
  have hsum : (opts'.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum = 15 := by
    rw [(hperm.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum_eq]
    decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsum⟩
  · intro i hi
    obtain ⟨j, hj, heq⟩ := hmem_idx i hi
    rw [heq]; exact replyOpts_valid.codes_ne j hj
  · exact (hperm.map (·.code)).nodup_iff.mpr replyOpts_valid.nodup
  · intro i hi
    obtain ⟨j, hj, heq⟩ := hmem_idx i hi
    rw [heq]; exact replyOpts_valid.bounds j hj
  · intro i hi k hk
    obtain ⟨j, hj, heq⟩ := hmem_idx i hi
    rw [heq] at hk ⊢; exact replyOpts_valid.kind_ok j hj k hk
  · have h53_mem : replyOpts.val[0]'(by decide) ∈ opts'.val :=
      hperm.symm.subset (List.getElem_mem (by decide))
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h53_mem
    refine ⟨i, hi, .offer, ?_, ?_, by simp [replyFixed, replyHeader, Dhcp.MessageType.fromClient]⟩
    · rw [heq]; rfl
    · rw [heq]; decide +kernel
  · refine ⟨fun _ i hi => ?_, fun h => absurd rfl h⟩
    obtain ⟨j, hj, heq⟩ := hmem_idx i hi
    rw [heq]; exact replyOpts_valid.ov_52.1 rfl j hj
  · intro i hi hc28
    obtain ⟨j, hj, heq⟩ := hmem_idx i hi
    rw [heq] at hc28
    rcases replyOpts_getElem j hj with h | h | h <;> rw [h] at hc28 <;>
      exact absurd hc28 (by decide)
  · omega

theorem reply_direct_witness :
    ∃ len out', dhcp.encode_message replyFixed (sl []) (sl []) replyOpts replyVals out300 =
      ok (.Ok len, out') :=
  encode_direct_ok replyFixed (sl []) (sl []) replyOpts replyVals out300
    (by rw [out300_len]; omega) replyFixed_ok replyOpts_valid
    (by
      have hsum : (replyOpts.val.map (fun e => DhcpEncode.minTlvCost e.len.val)).sum = 15 := by
        decide +kernel
      rw [out300_len, hsum]; omega)

theorem reply_order_witness :
    ∃ opts' len out',
      dhcp.order_reply_options (sl []) replyOpts = ok opts' ∧
      dhcp.encode_message replyFixed (sl []) (sl []) opts' replyVals out300 = ok (.Ok len, out') := by
  obtain ⟨opts', hord, hperm, -, -⟩ :=
    DhcpOrder.order_reply_options_spec (sl []) replyOpts replyOpts_valid.nodup
  obtain ⟨hval', hsum'⟩ := replyOpts_perm_valid opts' hperm
  obtain ⟨len, out', henc⟩ := encode_direct_ok replyFixed (sl []) (sl []) opts' replyVals out300
    (by rw [out300_len]; omega) replyFixed_ok hval' (by rw [out300_len, hsum']; omega)
  exact ⟨opts', len, out', hord, henc⟩

/-- Encoding `replyOpts` directly (without reordering) places router (3) before
subnet mask (1), violating `Dhcp.ServerBytesMust`. -/
theorem reply_unordered_bad (len : Usize) (out' : Slice U8)
    (henc : dhcp.encode_message replyFixed (sl []) (sl []) replyOpts replyVals out300 =
      ok (.Ok len, out')) :
    ¬ Dhcp.ServerBytesMust replySend
        ((out'.val.take len.val).map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8))) := by
  obtain ⟨-, -, -, -, -, -, -, -, hdir⟩ :=
    DhcpEncode.encode_message_sound replyFixed (sl []) (sl []) replyOpts replyVals out300 out' len henc
  obtain ⟨rd, hrd, hmsg, hinsts, -, -, -⟩ := hdir rfl
  intro hsbm
  have h1 : rd.msg.has 1 = true := by
    rw [hmsg]; decide +kernel
  have h3 : rd.msg.has 3 = true := by
    rw [hmsg]; decide +kernel
  have hlt := hsbm.1 rd hrd h1 h3
  have hinsts_eq : DhcpEncode.directInsts replyOpts.val replyVals =
      [(53, [2]), (3, [10, 0, 0, 1]), (1, [255, 255, 255, 0])] := by
    decide +kernel
  rw [hinsts, hinsts_eq] at hlt
  exact absurd hlt (by decide)

end DhcpRfcCheck
