import SshProofs.Lemmas.KexWriter
import SshProofs.Lemmas.RfcMessages

/-! # The transport message writer against the RFC spec

`ssh.Message.write` (the transport messages of RFC 4253,
`protocols/ssh/src/ssh.rs`) against `encodeMsg`, `Msg.SendValid` and
`MaySendIn` of the RFC spec (`rfc/ssh`): when it succeeds it wrote exactly
`encodeMsg` of the message its fields and spans give, a message every
side its role allows may send and that reads back as itself; when it
fails, that message breaks a sender rule, makes more than a payload, or
does not fit in `out`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshKexWriter SshRfcMessages

/-- `out'` is `out` but for the bytes from `a` to `n`. -/
def Frame (out : Slice U8) (a n : Usize) (out' : Slice U8) : Prop :=
  a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
    (octs out'.val).take a.val = (octs out.val).take a.val ∧
    (octs out'.val).drop n.val = (octs out.val).drop n.val

theorem frame_of {out out' : Slice U8} {a n : Usize} {X : Bytes} (W : Wrote out a X n out') :
    Frame out a n out' := by
  obtain ⟨e, l, s, o⟩ := W
  have hl := octs_len out
  refine ⟨by omega, l, s, ?_, ?_⟩
  · rw [o, List.append_assoc, List.take_left' (by simp only [List.length_take]; omega)]
  · rw [o, List.drop_left' (by simp only [List.length_append, List.length_take]; omega)]

/-- The numbers whose meaning the RFCs fix in every context, as ranges. -/
theorem fixed_iff (v : Nat) : v ∈ fixedNumbers ↔ (1 ≤ v ∧ v ≤ 6) ∨ v = 20 ∨ v = 21 ∨
    (50 ≤ v ∧ v ≤ 53) ∨ (80 ≤ v ∧ v ≤ 82) ∨ (90 ≤ v ∧ v ≤ 100) := by
  simp only [fixedNumbers, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩) <;> omega
  · intro h
    by_cases h9 : 90 ≤ v ∧ v ≤ 100
    · exact Or.inr ⟨v - 90, by omega, by omega⟩
    · left
      omega

theorem ok_bool {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    (ok b : Result Bool) = ok (decide P) := by
  congr 1
  by_cases hp : P <;> simp_all

theorem mk_val (b : BitVec 8) : (UScalar.mk b : U8).val = b.toNat := rfl

/-- `fixed_number` is membership in `fixedNumbers`. -/
theorem fn_spec (x : U8) : ssh.fixed_number x = ok (decide (x.val ∈ fixedNumbers)) := by
  rw [decide_eq_decide.mpr (fixed_iff x.val)]
  unfold ssh.fixed_number
  repeat' split
  all_goals
    apply ok_bool
    simp only [UScalar.le_equiv, UScalar.eq_equiv, mk_val, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat,
      Nat.reducePow, Nat.reduceMod, Bool.false_eq_true, false_iff, iff_true, true_iff] at *
    scalar_tac

theorem fn_ok (x : U8) : ∃ b, ssh.fixed_number x = ok b := ⟨_, fn_spec x⟩

/-- The value of a message number as the RFC spec's octet. -/
theorem ofbv_toNat (b : U8) : (UInt8.ofBitVec b.bv).toNat = b.val := rfl

theorem arr4_enc (s : Std.Array U8 4#usize) :
    octs s.val = encU32 (UInt32.ofNat (core.num.U32.from_be_bytes s).val) := by
  obtain ⟨l, hl⟩ : ∃ l, s.val = l := ⟨_, rfl⟩
  have hlen : l.length = 4 := by rw [← hl]; simp
  match l, hlen with
  | [x0, x1, x2, x3], _ =>
    have harr : s = Std.Array.make 4#usize [x0, x1, x2, x3] (by simp) := by
      apply Std.Array.ext; rw [hl]; rfl
    rw [harr, Pz.be32_val, encU32_bytes]
    rfl

/-- A name-list span that `check_names` accepts holds the list it splits
into, a non-empty list of algorithm names. -/
theorem names_split (d : Bytes) (hne : d ≠ []) (hc : contentRule .Names d = true) :
    joinWith 44 ((splitNameList d).getD []) = d ∧ (splitNameList d).getD [] ≠ [] ∧
      ∀ n ∈ (splitNameList d).getD [], validAlgName n = true := by
  have hs := getD_some _ (nm_listName d hc) []
  have he : d.isEmpty = false := by cases d <;> simp_all
  have hp : (splitNameList d).getD [] = splitOnByte 44 d := by
    unfold splitNameList at hs ⊢
    rw [he] at hs ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    split_ifs at hs ⊢ with h
    rfl
  rw [hp]
  refine ⟨joinWith_splitOnByte 44 d, splitOnByte_ne_nil 44 d, ?_⟩
  have : ((splitOnByte 44 d).all validAlgName) = true := by
    have hc' : (d.isEmpty || (splitOnByte 44 d).all validAlgName) = true := hc
    rw [he] at hc'
    simpa using hc'
  simpa [List.all_eq_true] using this

/-- A language-list span that `check_tags` accepts holds the list it
splits into, of non-empty language tags. -/
theorem langs_split (d : Bytes) (hc : contentRule .Languages d = true) :
    joinWith 44 ((splitNameList d).getD []) = d ∧
      ∀ n ∈ (splitNameList d).getD [], validLangTag n = true ∧ n ≠ [] := by
  by_cases hd : d = []
  · subst hd
    simp [splitNameList, joinWith]
  have hs := getD_some _ (lang_listName d hc) []
  have he : d.isEmpty = false := by cases d <;> simp_all
  have hp : (splitNameList d).getD [] = splitOnByte 44 d := by
    unfold splitNameList at hs ⊢
    rw [he] at hs ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    split_ifs at hs ⊢ with h
    rfl
  rw [hp]
  refine ⟨joinWith_splitOnByte 44 d, ?_⟩
  have hc' : (d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)) = true := hc
  rw [he] at hc'
  simp only [Bool.false_or, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hc'
  intro n hn
  exact ⟨(hc' n hn).1, (hc' n hn).2⟩

theorem u32_zero {x : U32} (h : UInt32.ofNat x.val = 0) : x = 0#u32 := by
  have hb := x.hBounds
  have : (UInt32.ofNat x.val).toNat = 0 := by rw [h]; rfl
  rw [UInt32.toNat_ofNat'] at this
  have e : x.val % 2 ^ 32 = x.val := Nat.mod_eq_of_lt (by simpa using hb)
  rw [e] at this
  scalar_tac

/-- What `Message::write` gives. -/
def WPost (m : ssh.Message) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
      | .Ok n => Frame out a n out' ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language)) ∧
            Ssh.FitsU32 (spb input.val d.description) ∧ Ssh.FitsU32 (spb input.val d.language) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))
        | .Ignore d => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.ignore (spb input.val d.data)) ∧ Ssh.FitsU32 (spb input.val d.data) ∧
            ∀ ctx side, Ssh.MaySendIn ctx side (.ignore (spb input.val d.data))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language)) ∧
            Ssh.FitsU32 (spb input.val d.message) ∧ Ssh.FitsU32 (spb input.val d.language) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))
        | .ServiceRequest s => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceRequest (spb input.val s.name)) ∧ Ssh.FitsU32 (spb input.val s.name) ∧
            ∀ ctx, Ssh.MaySendIn ctx .client (.serviceRequest (spb input.val s.name))
        | .ServiceAccept s => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceAccept (spb input.val s.name)) ∧ Ssh.FitsU32 (spb input.val s.name) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.serviceAccept (spb input.val s.name))
        | .KexInit k => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)
        | .NewKeys => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .newkeys ∧ ∀ ctx side, Ssh.MaySendIn ctx side .newkeys
        | .Other num u => Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧
            ∀ ctx side, (Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = none ∨ Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = some side) → Ssh.WireProps.CtxFits ctx (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) → Ssh.MaySendIn ctx side (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))
      | .Err _ =>
        match m with
        | .Disconnect d => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c →
            ¬ (SpanIn input d.description ∧ SpanIn input d.language ∧ Ssh.Msg.SendValid (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language)) ∧ (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ out.length)
        | .Ignore d => ¬ (SpanIn input d.data ∧ (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ out.length)
        | .Unimplemented u => ∀ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c →
            ¬ (a.val + (Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val))).length ≤ out.length)
        | .Debug d => ¬ (SpanIn input d.message ∧ SpanIn input d.language ∧ Ssh.Msg.SendValid (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language)) ∧ (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ out.length)
        | .ServiceRequest s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceRequest (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ out.length)
        | .ServiceAccept s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceAccept (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ out.length)
        | .KexInit k => ¬ (SpanIn input k.kex_algorithms ∧ SpanIn input k.server_host_key_algorithms ∧ SpanIn input k.encryption_client_to_server ∧ SpanIn input k.encryption_server_to_client ∧ SpanIn input k.mac_client_to_server ∧ SpanIn input k.mac_server_to_client ∧ SpanIn input k.compression_client_to_server ∧ SpanIn input k.compression_server_to_client ∧ SpanIn input k.languages_client_to_server ∧ SpanIn input k.languages_server_to_client ∧
            Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) = (spb input.val k.kex_algorithms) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) = (spb input.val k.server_host_key_algorithms) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) = (spb input.val k.encryption_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) = (spb input.val k.encryption_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) = (spb input.val k.mac_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) = (spb input.val k.mac_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) = (spb input.val k.compression_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) = (spb input.val k.compression_server_to_client) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) = (spb input.val k.languages_client_to_server) ∧ Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) = (spb input.val k.languages_server_to_client) ∧
            Ssh.Msg.SendValid (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩) ∧ (Ssh.encodeMsg (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length ≤ out.length)
        | .NewKeys => ¬ (a.val + (Ssh.encodeMsg .newkeys).length ≤ out.length)
        | .Other num u => ¬ (Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ SpanIn input u.data ∧ (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ out.length)

theorem w_disconnect (d : ssh.Disconnect) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Disconnect d) input out a ⦃ r out' => WPost (.Disconnect d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 1#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.DISCONNECT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (disconnect_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨c, hc, sp1, sp2, hv, hb, w⟩ := h1
      have W := wrote_trans h0 w
      have hlen : (encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description)
          (spb input.val d.language))).length =
          13 + (spb input.val d.description).length + (spb input.val d.language).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, c, hc, ?_, show _ < _ by omega, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      simp only [encodeMsg, List.append_assoc]
      rfl
    · rintro c hc ⟨s1, s2, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 c hc ⟨s1, s2, hv, by omega, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro c hc ⟨-, -, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_ignore (d : ssh.Ignore) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Ignore d) input out a ⦃ r out' => WPost (.Ignore d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 2#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.IGNORE, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (ignore_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hb, w⟩ := h1
      have W := wrote_trans h0 w
      have hlen : (encodeMsg (.ignore (spb input.val d.data))).length =
          5 + (spb input.val d.data).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, trivial⟩, decode_encode ctx _ trivial trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, by omega, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_unimplemented (u : ssh.Unimplemented) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Unimplemented u) input out a ⦃ r out' =>
      WPost (.Unimplemented u) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 3#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.UNIMPLEMENTED, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    simp only [ssh.Unimplemented.pz_write_eq, bind_ok, lift]
    apply WP.spec_mono (put_spec o0 n0 _)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · rw [to_slice_val, ssh.Unimplemented.toBytes_val, ssh.Unimplemented.bytes, arr4_enc] at h1
      have W := wrote_trans h0 h1
      refine ⟨frame_of W, core.num.U32.from_be_bytes u.sequence, Pz.u32_get _, ?_,
        fun ctx side => ⟨⟨Or.inl rfl, trivial⟩, decode_encode ctx _ trivial trivial
          (by simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]; omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro c hc hr
      obtain ⟨-, -, hlt⟩ := h1
      obtain ⟨hn, -, hol, -⟩ := h0
      have h4 : (Std.Array.to_slice (ssh.Unimplemented.toBytes u)).length = 4 := by
        simp [Slice.length, to_slice_val]
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr hn
      omega
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro c hc hr
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_debug (d : ssh.Debug) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Debug d) input out a ⦃ r out' => WPost (.Debug d) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 4#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.DEBUG, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (debug_write_spec d input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, sp2, hv, hb, w⟩ := h1
      have W := wrote_trans h0 w
      have hlen : (encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0)
          (spb input.val d.message) (spb input.val d.language))).length =
          10 + (spb input.val d.message).length + (spb input.val d.language).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega, show _ < _ by omega,
        fun ctx side => ⟨⟨Or.inl rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      simp only [encodeMsg, List.append_assoc]
      rfl
    · rintro ⟨s1, s2, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, s2, hv, by omega, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_serviceRequest (sv : ssh.Service) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.ServiceRequest sv) input out a ⦃ r out' => WPost (.ServiceRequest sv) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 5#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.SERVICE_REQUEST, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (service_write_spec sv input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hv, w⟩ := h1
      have W := wrote_trans h0 w
      have hb := validAlgName_length _ hv
      have hlen : (encodeMsg (.serviceRequest (spb input.val sv.name))).length =
          5 + (spb input.val sv.name).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx => ⟨⟨Or.inr rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, hv, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_serviceAccept (sv : ssh.Service) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.ServiceAccept sv) input out a ⦃ r out' => WPost (.ServiceAccept sv) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 6#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.SERVICE_ACCEPT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (service_write_spec sv input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨sp1, hv, w⟩ := h1
      have W := wrote_trans h0 w
      have hb := validAlgName_length _ hv
      have hlen : (encodeMsg (.serviceAccept (spb input.val sv.name))).length =
          5 + (spb input.val sv.name).length := by
        simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton]
        omega
      refine ⟨frame_of W, ?_, show _ < _ by omega,
        fun ctx => ⟨⟨Or.inr rfl, hv⟩, decode_encode ctx _ hv trivial (by omega)⟩⟩
      rw [wrote_bytes W]
      rfl
    · rintro ⟨s1, hv, hl, hr⟩
      obtain ⟨hn, -, hol, -⟩ := h0
      simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hl hr hn
      exact h1 ⟨s1, hv, by omega⟩
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    rintro ⟨-, -, -, hr⟩
    simp only [encodeMsg, List.length_append, encStr_length, encU32_length, encBool_length, List.length_singleton] at hr
    omega

theorem w_newkeys (input out : Slice U8) (a : Usize) :
    ssh.Message.write .NewKeys input out a ⦃ r out' => WPost .NewKeys input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 21#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.NEWKEYS, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨frame_of h0, ?_, fun ctx side => ⟨⟨Or.inl rfl, trivial⟩,
      decode_encode ctx _ trivial trivial (by simp [encodeMsg])⟩⟩
    rw [wrote_bytes h0]
    rfl
  · tryerr
    simp only [WP.uncurry'_pair]
    obtain ⟨-, -, hlt⟩ := h0
    intro hr
    simp only [encodeMsg, List.length_singleton] at hr
    omega

theorem w_other (num : U8) (u : ssh.Unknown) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.Other num u) input out a ⦃ r out' => WPost (.Other num u) input out a r out' ⦄ := by
  simp only [ssh.Message.write, ssh.Message.number, bind_ok, fn_spec]
  split
  · rename_i hc
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hc
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rintro ⟨⟨hz, hn⟩, -⟩
    rcases hc with h | h
    · rw [ofbv_toNat] at hn
      exact hn h
    · exact hz (by rw [h]; rfl)
  · rename_i hc
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨hnum, hz0⟩ := hc
    have hz : UInt8.ofBitVec num.bv ≠ 0 := by
      intro h
      apply hz0
      apply UScalar.eq_of_val_eq
      have := congrArg UInt8.toNat h
      rw [ofbv_toNat] at this
      rw [this]
      rfl
    have hv : Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) :=
      ⟨hz, by rw [ofbv_toNat]; exact hnum⟩
    apply WP.spec_bind (put_byte_spec out a _)
    rintro ⟨r0, o0⟩ h0
    simp only [WP.uncurry'_pair] at h0
    simp only [uncurry_apply_pair]
    rcases r0 with n0 | e0
    · tryok
      apply WP.spec_mono (unknown_write_spec u input o0 n0)
      rintro ⟨r1, o1⟩ h1
      simp only [WP.uncurry'_pair] at h1 ⊢
      rcases r1 with n1 | e1
      · obtain ⟨sp1, hb, w⟩ := h1
        have W := wrote_trans h0 w
        refine ⟨frame_of W, hv, ?_, fun ctx side hs hc => ⟨⟨hs, hv⟩, decode_encode ctx _ hv hc ?_⟩⟩
        · rw [wrote_bytes W]
          rfl
        · simp only [encodeMsg, List.length_append, List.length_singleton]
          omega
      · rintro ⟨-, s1, hl, hr⟩
        obtain ⟨hn, -, hol, -⟩ := h0
        simp only [encodeMsg, List.length_append, List.length_singleton] at hl hr hn
        exact h1 ⟨s1, by omega, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair]
      obtain ⟨-, -, hlt⟩ := h0
      rintro ⟨-, -, -, hr⟩
      simp only [encodeMsg, List.length_append, List.length_singleton] at hr
      omega

theorem kex_len (input : Slice U8) (k : ssh.KexInit)
    (j0 : joinWith 44 ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) = (spb input.val k.kex_algorithms)) (j1 : joinWith 44 ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) = (spb input.val k.server_host_key_algorithms)) (j2 : joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) = (spb input.val k.encryption_client_to_server)) (j3 : joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) = (spb input.val k.encryption_server_to_client)) (j4 : joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) = (spb input.val k.mac_client_to_server)) (j5 : joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) = (spb input.val k.mac_server_to_client)) (j6 : joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) = (spb input.val k.compression_client_to_server)) (j7 : joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) = (spb input.val k.compression_server_to_client)) (j8 : joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) = (spb input.val k.languages_client_to_server)) (j9 : joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) = (spb input.val k.languages_server_to_client)) :
    (encodeMsg (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length = 62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length := by
  simp only [encodeMsg, encKexInit, encNameList, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, List.length_append, encStr_length,
    encBool_length, encU32_length, List.length_singleton, cookie_len]
  omega

theorem kex_ok_post (input : Slice U8) (k : ssh.KexInit) (out o0 o1 : Slice U8) (a n0 n1 : Usize)
    (h0 : Wrote out a [oct 20#u8] n0 o0) (hC : SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ SpanIn input k.languages_client_to_server ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ SpanIn input k.languages_server_to_client ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ k.reserved = 0#u32) (hsum : 62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768)
    (w : Wrote o0 n0 (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client) ++ encBool (oct k.first_kex_packet_follows.value != 0) ++ encU32 0) n1 o1) :
    WPost (.KexInit k) input out a (.Ok n1) o1 := by
  obtain ⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩ := hC
  obtain ⟨j0, ne0, v0⟩ := names_split _ m0 c0
  obtain ⟨j1, ne1, v1⟩ := names_split _ m1 c1
  obtain ⟨j2, ne2, v2⟩ := names_split _ m2 c2
  obtain ⟨j3, ne3, v3⟩ := names_split _ m3 c3
  obtain ⟨j4, ne4, v4⟩ := names_split _ m4 c4
  obtain ⟨j5, ne5, v5⟩ := names_split _ m5 c5
  obtain ⟨j6, ne6, v6⟩ := names_split _ m6 c6
  obtain ⟨j7, ne7, v7⟩ := names_split _ m7 c7
  obtain ⟨j8, v8⟩ := langs_split _ c8
  obtain ⟨j9, v9⟩ := langs_split _ c9
  have W := wrote_trans h0 w
  have hK : Msg.SendValid (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩) := by
    refine ⟨cookie_len k, ?_, ?_, by rw [rv]; rfl⟩
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨ne0, v0⟩, ⟨ne1, v1⟩, ⟨ne2, v2⟩, ⟨ne3, v3⟩, ⟨ne4, v4⟩, ⟨ne5, v5⟩, ⟨ne6, v6⟩, ⟨ne7, v7⟩]
    · intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      exacts [v8, v9]
  have hlen := kex_len input k j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  refine ⟨frame_of W, ?_, fun ctx side => ⟨⟨Or.inl rfl, hK⟩, decode_encode ctx _ hK trivial (by omega)⟩⟩
  rw [wrote_bytes W]
  simp only [encodeMsg, encKexInit, encNameList, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, List.append_assoc]
  rw [rv]
  rfl

theorem kex_err_post (input : Slice U8) (k : ssh.KexInit) (out o0 o1 : Slice U8) (a n0 : Usize)
    (e : ssh.Error) (h0 : Wrote out a [oct 20#u8] n0 o0) (h1 : KexWrote input k o0 n0 (.Err e) o1) :
    WPost (.KexInit k) input out a (.Err e) o1 := by
  rintro ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, hv, hl, hr⟩
  obtain ⟨-, halg, hlang, hrv⟩ := hv
  obtain ⟨c0, m0⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) (by simp)).2
  rw [j0] at c0 m0
  obtain ⟨c1, m1⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) (by simp)).2
  rw [j1] at c1 m1
  obtain ⟨c2, m2⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) (by simp)).2
  rw [j2] at c2 m2
  obtain ⟨c3, m3⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) (by simp)).2
  rw [j3] at c3 m3
  obtain ⟨c4, m4⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) (by simp)).2
  rw [j4] at c4 m4
  obtain ⟨c5, m5⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) (by simp)).2
  rw [j5] at c5 m5
  obtain ⟨c6, m6⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) (by simp)).2
  rw [j6] at c6 m6
  obtain ⟨c7, m7⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) (by simp)).2
  rw [j7] at c7 m7
  have c8 := langs_join _ (hlang ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) (by simp))
  rw [j8] at c8
  have c9 := langs_join _ (hlang ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) (by simp))
  rw [j9] at c9
  have rv := u32_zero hrv
  have hlen := kex_len input k j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  obtain ⟨hn, -, hol, -⟩ := h0
  simp only [List.length_singleton] at hn
  exact h1 ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, by omega, by omega⟩

theorem kex_err_room (input : Slice U8) (k : ssh.KexInit) (out o1 : Slice U8) (a : Usize)
    (e : ssh.Error) (h : out.length < a.val + 1) :
    WPost (.KexInit k) input out a (.Err e) o1 := by
  rintro ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, hv, hl, hr⟩
  have : 1 ≤ (encodeMsg (.kexinit ⟨octs k.cookie.val, (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD [], (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD [], (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD [], (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length := by
    simp only [encodeMsg, List.length_append, List.length_singleton]
    omega
  omega

theorem w_kexinit (k : ssh.KexInit) (input out : Slice U8) (a : Usize) :
    ssh.Message.write (.KexInit k) input out a ⦃ r out' => WPost (.KexInit k) input out a r out' ⦄ := by
  obtain ⟨t, ht⟩ := fn_ok 20#u8
  simp only [ssh.Message.write, ssh.Message.number, ssh.msg.KEXINIT, bind_ok, ht, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (put_byte_spec out a _)
  rintro ⟨r0, o0⟩ h0
  simp only [WP.uncurry'_pair] at h0
  simp only [uncurry_apply_pair]
  rcases r0 with n0 | e0
  · tryok
    apply WP.spec_mono (kexinit_write_spec k input o0 n0)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨hC, hsum, w⟩ := h1
      exact kex_ok_post input k out o0 o1 a n0 n1 h0 hC hsum w
    · exact kex_err_post input k out o0 o1 a n0 e1 h0 h1
  · tryerr
    simp only [WP.uncurry'_pair]
    exact kex_err_room input k out _ a e0 h0.2.2

theorem message_write_spec (m : ssh.Message) (input out : Slice U8) (a : Usize) :
    ssh.Message.write m input out a ⦃ r out' => WPost m input out a r out' ⦄ := by
  cases m with
  | Disconnect d => exact w_disconnect d input out a
  | Ignore d => exact w_ignore d input out a
  | Unimplemented u => exact w_unimplemented u input out a
  | Debug d => exact w_debug d input out a
  | ServiceRequest sv => exact w_serviceRequest sv input out a
  | ServiceAccept sv => exact w_serviceAccept sv input out a
  | KexInit k => exact w_kexinit k input out a
  | NewKeys => exact w_newkeys input out a
  | Other num u => exact w_other num u input out a

/-- The transport message writer against RFC 4253 and RFC 4251 sections 5
and 7: when `Message::write` succeeds, it changed only the bytes from `a` to
`n` of `out`, and those bytes are `encodeMsg` of the message its fields and
the spans of `input` give (a name-list span gives the list it splits into),
a message every side its role allows may send in every context, and that
reads back as itself. An extension message (`Other`) follows the sender
rules (`Msg.SendValid`: not 0, and no number the RFCs fix in every context),
and every side its role allows may send it in every context where its number
has no meaning of the method in progress (`CtxFits`, RFC 4251 section 7: 30
to 49 and 60 to 79 are reused by methods). When it fails, that message breaks
a sender rule, makes more than a payload of 32768 bytes (RFC 4253 section
6.1), does not fit in `out`, or has a span outside `input` or a span that
does not hold its list. -/
theorem message_write_rfc (m : ssh.Message) (input out : Slice U8) (a : Usize) :
    ssh.Message.write m input out a ⦃ r out' =>
      match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
        (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            Ssh.FitsU32 ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.FitsU32 ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .Ignore d => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx side, Ssh.MaySendIn ctx side (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            Ssh.FitsU32 ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.FitsU32 ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .ServiceRequest s => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .client (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .ServiceAccept s => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ Ssh.FitsU32 ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            ∀ ctx, Ssh.MaySendIn ctx .server (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))
        | .KexInit k => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩) ∧ ∀ ctx side, Ssh.MaySendIn ctx side (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)
        | .NewKeys => (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .newkeys ∧ ∀ ctx side, Ssh.MaySendIn ctx side .newkeys
        | .Other num u => Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (((out'.val).map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧
            ∀ ctx side, (Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) = none ∨ Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) = some side) → Ssh.WireProps.CtxFits ctx (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) → Ssh.MaySendIn ctx side (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))
      | .Err _ =>
        match m with
        | .Disconnect d => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c →
            ¬ ((d.description.start.val ≤ d.description.end.val ∧ d.description.end.val ≤ input.length) ∧ (d.language.start.val ≤ d.language.end.val ∧ d.language.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) ((input.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .Ignore d => ¬ ((d.data.start.val ≤ d.data.end.val ∧ d.data.end.val ≤ input.length) ∧ (Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.ignore ((input.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .Unimplemented u => ∀ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c →
            ¬ (a.val + (Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val))).length ≤ out.length)
        | .Debug d => ¬ ((d.message.start.val ≤ d.message.end.val ∧ d.message.end.val ≤ input.length) ∧ (d.language.start.val ≤ d.language.end.val ∧ d.language.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) ((input.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)) ((input.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .ServiceRequest s => ¬ ((s.name.start.val ≤ s.name.end.val ∧ s.name.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceRequest ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .ServiceAccept s => ¬ ((s.name.start.val ≤ s.name.end.val ∧ s.name.end.val ≤ input.length) ∧ Ssh.Msg.SendValid (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceAccept ((input.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length)
        | .KexInit k => ¬ ((k.kex_algorithms.start.val ≤ k.kex_algorithms.end.val ∧ k.kex_algorithms.end.val ≤ input.length) ∧ (k.server_host_key_algorithms.start.val ≤ k.server_host_key_algorithms.end.val ∧ k.server_host_key_algorithms.end.val ≤ input.length) ∧ (k.encryption_client_to_server.start.val ≤ k.encryption_client_to_server.end.val ∧ k.encryption_client_to_server.end.val ≤ input.length) ∧ (k.encryption_server_to_client.start.val ≤ k.encryption_server_to_client.end.val ∧ k.encryption_server_to_client.end.val ≤ input.length) ∧ (k.mac_client_to_server.start.val ≤ k.mac_client_to_server.end.val ∧ k.mac_client_to_server.end.val ≤ input.length) ∧ (k.mac_server_to_client.start.val ≤ k.mac_server_to_client.end.val ∧ k.mac_server_to_client.end.val ≤ input.length) ∧ (k.compression_client_to_server.start.val ≤ k.compression_client_to_server.end.val ∧ k.compression_client_to_server.end.val ≤ input.length) ∧ (k.compression_server_to_client.start.val ≤ k.compression_server_to_client.end.val ∧ k.compression_server_to_client.end.val ≤ input.length) ∧ (k.languages_client_to_server.start.val ≤ k.languages_client_to_server.end.val ∧ k.languages_client_to_server.end.val ≤ input.length) ∧ (k.languages_server_to_client.start.val ≤ k.languages_server_to_client.end.val ∧ k.languages_server_to_client.end.val ≤ input.length) ∧
            Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧ Ssh.joinWith 44 ((Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []) = ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
            Ssh.Msg.SendValid (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩) ∧ (Ssh.encodeMsg (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((input.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((input.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)).length ≤ out.length)
        | .NewKeys => ¬ (a.val + (Ssh.encodeMsg .newkeys).length ≤ out.length)
        | .Other num u => ¬ (Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv))) ∧ (u.data.start.val ≤ u.data.end.val ∧ u.data.end.val ≤ input.length) ∧ (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) ((input.val.slice u.data.start.val u.data.end.val).map (fun b => UInt8.ofBitVec b.bv)))).length ≤ out.length) ⦄ :=
  message_write_spec m input out a

end SshRfcWrite
