import SshProofs.Lemmas.KexWriter
import SshProofs.Lemmas.RfcMessages

/-! # Pure helpers and postconditions for the transport message writer -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcWrite

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters
open SshKexWriter SshRfcMessages

/-- `out'` is `out` but for the bytes from `a` to `n`. -/
structure Frame (out : Slice U8) (a n : Usize) (out' : Slice U8) : Prop where
  ordered : a.val ≤ n.val
  in_bounds : n.val ≤ out.length
  len_eq : out'.length = out.length
  prefix_eq : (octs out'.val).take a.val = (octs out.val).take a.val
  suffix_eq : (octs out'.val).drop n.val = (octs out.val).drop n.val

theorem frame_of {out out' : Slice U8} {a n : Usize} {X : Bytes} (W : Wrote out a X n out') :
    Frame out a n out' := by
  obtain ⟨e, l, s, o⟩ := W
  have hl := octs_len out
  exact {
    ordered := by omega
    in_bounds := l
    len_eq := s
    prefix_eq := by rw [o, List.append_assoc, List.take_left' (by simp only [List.length_take]; omega)]
    suffix_eq := by rw [o, List.drop_left' (by simp only [List.length_append, List.length_take]; omega)]
  }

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

/-- The spec `Ssh.KexInit` built from an `ssh.KexInit` and its backing `input`. -/
abbrev specKex (input : Slice U8) (k : ssh.KexInit) : Ssh.KexInit :=
  {
    cookie := octs k.cookie.val
    kexAlgs := (Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []
    hostKeyAlgs := (Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []
    encC2S := (Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []
    encS2C := (Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []
    macC2S := (Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []
    macS2C := (Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []
    compC2S := (Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []
    compS2C := (Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []
    langC2S := (Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []
    langS2C := (Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []
    firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
    reserved := UInt32.ofNat k.reserved.val
  }

/-- Preconditions for `Message.write` on a `Disconnect` message. -/
structure DiscMsgReq (input out : Slice U8) (a : Usize) (d : ssh.Disconnect) (c : U32) : Prop where
  desc_in : SpanIn input d.description
  lang_in : SpanIn input d.language
  send_valid : Ssh.Msg.SendValid (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))
  payload_le : (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ 32768
  has_room : a.val + (Ssh.encodeMsg (.disconnect (UInt32.ofNat c.val) (spb input.val d.description) (spb input.val d.language))).length ≤ out.length

/-- Preconditions for `Message.write` on a `Debug` message. -/
structure DebMsgReq (input out : Slice U8) (a : Usize) (d : ssh.Debug) : Prop where
  msg_in : SpanIn input d.message
  lang_in : SpanIn input d.language
  send_valid : Ssh.Msg.SendValid (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))
  payload_le : (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ 32768
  has_room : a.val + (Ssh.encodeMsg (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (spb input.val d.message) (spb input.val d.language))).length ≤ out.length

/-- Preconditions for `Message.write` on a `KexInit` message. -/
structure KexMsgReq (input out : Slice U8) (a : Usize) (k : ssh.KexInit) : Prop where
  in1 : SpanIn input k.kex_algorithms
  in2 : SpanIn input k.server_host_key_algorithms
  in3 : SpanIn input k.encryption_client_to_server
  in4 : SpanIn input k.encryption_server_to_client
  in5 : SpanIn input k.mac_client_to_server
  in6 : SpanIn input k.mac_server_to_client
  in7 : SpanIn input k.compression_client_to_server
  in8 : SpanIn input k.compression_server_to_client
  in9 : SpanIn input k.languages_client_to_server
  in10 : SpanIn input k.languages_server_to_client
  join1 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) = (spb input.val k.kex_algorithms)
  join2 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) = (spb input.val k.server_host_key_algorithms)
  join3 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) = (spb input.val k.encryption_client_to_server)
  join4 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) = (spb input.val k.encryption_server_to_client)
  join5 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) = (spb input.val k.mac_client_to_server)
  join6 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) = (spb input.val k.mac_server_to_client)
  join7 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) = (spb input.val k.compression_client_to_server)
  join8 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) = (spb input.val k.compression_server_to_client)
  join9 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) = (spb input.val k.languages_client_to_server)
  join10 : Ssh.joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) = (spb input.val k.languages_server_to_client)
  send_valid : Ssh.Msg.SendValid (.kexinit (specKex input k))
  payload_le : (Ssh.encodeMsg (.kexinit (specKex input k))).length ≤ 32768
  has_room : a.val + (Ssh.encodeMsg (.kexinit (specKex input k))).length ≤ out.length

/-- What `Message::write` gives. -/
def WPostEff (m : ssh.Message) (input out : Slice U8) (a : Usize)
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
        | .KexInit k => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.kexinit (specKex input k)) ∧
            ∀ ctx side, Ssh.MaySendIn ctx side (.kexinit (specKex input k))
        | .NewKeys => ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg .newkeys ∧ ∀ ctx side, Ssh.MaySendIn ctx side .newkeys
        | .Other num u => Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ ((octs out'.val).drop a.val).take (n.val - a.val) = Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧
            ∀ ctx side, (Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = none ∨ Ssh.senderOf (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) = some side) → Ssh.WireProps.CtxFits ctx (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) → Ssh.MaySendIn ctx side (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))
      | .Err _ =>
        match m with
        | .Disconnect d => ∀ c : U32, ssh.DisconnectReason.code d.reason = ok c → ¬ DiscMsgReq input out a d c
        | .Ignore d => ¬ (SpanIn input d.data ∧ (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.ignore (spb input.val d.data))).length ≤ out.length)
        | .Unimplemented u => ∀ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c →
            ¬ (a.val + (Ssh.encodeMsg (.unimplemented (UInt32.ofNat c.val))).length ≤ out.length)
        | .Debug d => ¬ DebMsgReq input out a d
        | .ServiceRequest s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceRequest (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceRequest (spb input.val s.name))).length ≤ out.length)
        | .ServiceAccept s => ¬ (SpanIn input s.name ∧ Ssh.Msg.SendValid (.serviceAccept (spb input.val s.name)) ∧ (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.serviceAccept (spb input.val s.name))).length ≤ out.length)
        | .KexInit k => ¬ KexMsgReq input out a k
        | .NewKeys => ¬ (a.val + (Ssh.encodeMsg .newkeys).length ≤ out.length)
        | .Other num u => ¬ (Ssh.Msg.SendValid (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data)) ∧ SpanIn input u.data ∧ (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ 32768 ∧ a.val + (Ssh.encodeMsg (.unrecognized (UInt8.ofBitVec num.bv) (spb input.val u.data))).length ≤ out.length)

theorem kex_len (input : Slice U8) (k : ssh.KexInit)
    (j0 : joinWith 44 ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) = (spb input.val k.kex_algorithms)) (j1 : joinWith 44 ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) = (spb input.val k.server_host_key_algorithms)) (j2 : joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) = (spb input.val k.encryption_client_to_server)) (j3 : joinWith 44 ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) = (spb input.val k.encryption_server_to_client)) (j4 : joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) = (spb input.val k.mac_client_to_server)) (j5 : joinWith 44 ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) = (spb input.val k.mac_server_to_client)) (j6 : joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) = (spb input.val k.compression_client_to_server)) (j7 : joinWith 44 ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) = (spb input.val k.compression_server_to_client)) (j8 : joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) = (spb input.val k.languages_client_to_server)) (j9 : joinWith 44 ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) = (spb input.val k.languages_server_to_client)) :
    (encodeMsg (.kexinit (specKex input k))).length = 62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length := by
  simp only [encodeMsg, encKexInit, encNameList, specKex, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    List.length_append, encStr_length, encBool_length, encU32_length, List.length_singleton, cookie_len]
  omega

theorem kex_ok_post (input : Slice U8) (k : ssh.KexInit) (out o0 o1 : Slice U8) (a n0 n1 : Usize)
    (h0 : Wrote out a [oct 20#u8] n0 o0) (hC : KexWriteFields input k)
    (hsum : 62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768)
    (w : Wrote o0 n0 (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client) ++ encBool (oct k.first_kex_packet_follows.value != 0) ++ encU32 0) n1 o1) :
    WPostEff (.KexInit k) input out a (.Ok n1) o1 := by
  obtain ⟨j0, ne0, v0⟩ := names_split _ hC.ne1 hC.ok1
  obtain ⟨j1, ne1, v1⟩ := names_split _ hC.ne2 hC.ok2
  obtain ⟨j2, ne2, v2⟩ := names_split _ hC.ne3 hC.ok3
  obtain ⟨j3, ne3, v3⟩ := names_split _ hC.ne4 hC.ok4
  obtain ⟨j4, ne4, v4⟩ := names_split _ hC.ne5 hC.ok5
  obtain ⟨j5, ne5, v5⟩ := names_split _ hC.ne6 hC.ok6
  obtain ⟨j6, ne6, v6⟩ := names_split _ hC.ne7 hC.ok7
  obtain ⟨j7, ne7, v7⟩ := names_split _ hC.ne8 hC.ok8
  obtain ⟨j8, v8⟩ := langs_split _ hC.ok9
  obtain ⟨j9, v9⟩ := langs_split _ hC.ok10
  have W := wrote_trans h0 w
  have rv := hC.reserved_zero
  have hK : Msg.SendValid (.kexinit (specKex input k)) := by
    refine ⟨cookie_len k, ?_, ?_, by simp only [specKex]; rw [rv]; rfl⟩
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
  simp only [encodeMsg, encKexInit, encNameList, specKex, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9,
    List.append_assoc]
  rw [rv]
  rfl

theorem kex_err_post (input : Slice U8) (k : ssh.KexInit) (out o0 o1 : Slice U8) (a n0 : Usize)
    (e : ssh.Error) (h0 : Wrote out a [oct 20#u8] n0 o0) (h1 : KexWrote input k o0 n0 (.Err e) o1) :
    WPostEff (.KexInit k) input out a (.Err e) o1 := by
  intro req
  have hl := req.payload_le
  have hr := req.has_room
  obtain ⟨-, halg, hlang, hrv⟩ := req.send_valid
  obtain ⟨c0, m0⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.kex_algorithms)).getD []) (by simp)).2
  rw [req.join1] at c0 m0
  obtain ⟨c1, m1⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.server_host_key_algorithms)).getD []) (by simp)).2
  rw [req.join2] at c1 m1
  obtain ⟨c2, m2⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.encryption_client_to_server)).getD []) (by simp)).2
  rw [req.join3] at c2 m2
  obtain ⟨c3, m3⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.encryption_server_to_client)).getD []) (by simp)).2
  rw [req.join4] at c3 m3
  obtain ⟨c4, m4⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.mac_client_to_server)).getD []) (by simp)).2
  rw [req.join5] at c4 m4
  obtain ⟨c5, m5⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.mac_server_to_client)).getD []) (by simp)).2
  rw [req.join6] at c5 m5
  obtain ⟨c6, m6⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.compression_client_to_server)).getD []) (by simp)).2
  rw [req.join7] at c6 m6
  obtain ⟨c7, m7⟩ := names_join _ (halg ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) (by simp)).1 (halg ((Ssh.splitNameList (spb input.val k.compression_server_to_client)).getD []) (by simp)).2
  rw [req.join8] at c7 m7
  have c8 := langs_join _ (hlang ((Ssh.splitNameList (spb input.val k.languages_client_to_server)).getD []) (by simp))
  rw [req.join9] at c8
  have c9 := langs_join _ (hlang ((Ssh.splitNameList (spb input.val k.languages_server_to_client)).getD []) (by simp))
  rw [req.join10] at c9
  have rv := u32_zero hrv
  have hlen := kex_len input k req.join1 req.join2 req.join3 req.join4 req.join5 req.join6 req.join7 req.join8 req.join9 req.join10
  obtain ⟨hn, -, hol, -⟩ := h0
  simp only [List.length_singleton] at hn
  exact h1 ⟨{
    in1 := req.in1, ne1 := m0, ok1 := c0
    in2 := req.in2, ne2 := m1, ok2 := c1
    in3 := req.in3, ne3 := m2, ok3 := c2
    in4 := req.in4, ne4 := m3, ok4 := c3
    in5 := req.in5, ne5 := m4, ok5 := c4
    in6 := req.in6, ne6 := m5, ok6 := c5
    in7 := req.in7, ne7 := m6, ok7 := c6
    in8 := req.in8, ne8 := m7, ok8 := c7
    in9 := req.in9, ok9 := c8
    in10 := req.in10, ok10 := c9
    reserved_zero := rv
  }, by omega, by omega⟩

theorem kex_err_room (input : Slice U8) (k : ssh.KexInit) (out o1 : Slice U8) (a : Usize)
    (e : ssh.Error) (h : out.length < a.val + 1) :
    WPostEff (.KexInit k) input out a (.Err e) o1 := by
  intro req
  have hr := req.has_room
  have : 1 ≤ (encodeMsg (.kexinit (specKex input k))).length := by
    simp only [encodeMsg, List.length_append, List.length_singleton]
    omega
  omega

end SshRfcWrite
