import SshMessages
import SshDecodeFacts

/-! # The transport messages against the RFC spec

`ssh.Message.parse` (the transport messages of RFC 4253,
`protocols/ssh/src/ssh.rs`) against `decodeMsg` and `RecvAllowed` of the RFC
spec (`rfc/ssh`): what it reads is what `decodeMsg` reads from the bytes it
consumed, and when it refuses a payload of at most 32768 bytes, every
reading of that payload is one `RecvAllowed` lets a receiver refuse. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshDecodeFacts SshNameFacts


/-- What the top theorem says of a result of `Message::parse`. -/
def MsgPost (source : Slice U8) (r : core.result.Result (ssh.Message × Usize) ssh.Error) : Prop :=
  match r with
      | .Ok (m, n) => n.val ≤ source.length ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
              .ok (.disconnect (UInt32.ofNat c.val) (((source.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)))
                (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Ignore d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.ignore (((source.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
              .ok (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (((source.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceRequest s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.serviceRequest (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceAccept s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.serviceAccept (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .KexInit k => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((source.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [],
              UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)
        | .NewKeys => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) = .ok .newkeys
        | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
            u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
            ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
              (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
      | .Err _ => source.length ≤ 32768 → ∀ ctx,
          (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
          (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M))

theorem rej_of (ctx : Ctx) (S : Bytes) (h : ∀ M, decodeMsg ctx S = .ok M → ¬ M.SendValid) :
    (∃ e, RecvAllowed ctx S (.reject e)) ∨ (∃ M, RecvAllowed ctx S (.rejectContent M)) := by
  cases hd : decodeMsg ctx S with
  | error e => exact Or.inl ⟨e, hd⟩
  | ok M => exact Or.inr ⟨M, hd, h M hd⟩

theorem take_of_drop (L X : Bytes) (a n : Nat) (hd : L.drop a = X ++ L.drop n) (hn : n ≤ L.length)
    (han : a ≤ n) : L.take n = L.take a ++ X := by
  have hl := congrArg List.length hd
  simp only [List.length_drop, List.length_append] at hl
  have hsplit : L = L.take a ++ (X ++ L.drop n) := by rw [← hd, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [← List.append_assoc, List.take_left']
  simp only [List.length_append, List.length_take]
  omega

/-- The payload starts with its message number. -/
theorem head_of (source : Slice U8) (k : U8) (n1 : Usize)
    (h : n1.val = (0#usize : Usize).val + 1 ∧ n1.val ≤ source.length ∧
      (octs source.val).drop (0#usize : Usize).val = oct k :: (octs source.val).drop n1.val) :
    n1.val = 1 ∧ octs source.val = oct k :: (octs source.val).drop 1 := by
  obtain ⟨h1, -, h2⟩ := h
  have e0 : (0#usize : Usize).val = 0 := rfl
  rw [e0] at h1 h2
  rw [List.drop_zero] at h2
  refine ⟨by omega, ?_⟩
  rw [h2, show n1.val = 1 by omega]
  simp

theorem len_of (source : Slice U8) : (octs source.val).length = source.length := by
  simp [octs_length, Slice.length]

theorem nm_listName (d : Bytes) (h : contentRule .Names d = true) : (splitNameList d).isSome := by
  unfold contentRule at h
  unfold splitNameList
  by_cases he : d.isEmpty
  · simp [he]
  · rw [ite_neg' he]
    simp only [he, Bool.false_or, List.all_eq_true] at h
    have : (splitOnByte 44 d).all validListName = true := by
      rw [List.all_eq_true]
      intro n hn
      exact (validAlgName_listName n (h n hn)).1
    simp [this]

theorem lang_listName (d : Bytes) (h : contentRule .Languages d = true) : (splitNameList d).isSome := by
  unfold contentRule at h
  unfold splitNameList
  by_cases he : d.isEmpty
  · simp [he]
  · rw [ite_neg' he]
    simp only [he, Bool.false_or, List.all_eq_true] at h
    have : (splitOnByte 44 d).all validListName = true := by
      rw [List.all_eq_true]
      intro n hn
      have := h n hn
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact (validLangTag_listName n this.1 (by simpa using this.2)).1
    simp [this]

theorem getD_some {α : Type} (o : Option α) (h : o.isSome) (d : α) : o = some (o.getD d) := by
  cases o <;> simp_all

/-- The bytes of the names of a list that follows the sender's rules
follow `check_names`'s rule. -/
theorem names_join (l : List Bytes) (hne : l ≠ []) (h : ∀ n ∈ l, validAlgName n = true) :
    contentRule .Names (joinWith 44 l) = true ∧ joinWith 44 l ≠ [] := by
  have hc : ∀ n ∈ l, (44 : UInt8) ∉ n := fun n hn => (validAlgName_listName n (h n hn)).2
  have hj := splitOnByte_joinWith 44 l hne hc
  have hnn : joinWith 44 l ≠ [] := joinWith_ne_nil 44 l hne (fun n hn e => by
    have := h n hn; subst e; simp [validAlgName] at this)
  refine ⟨?_, hnn⟩
  show ((joinWith 44 l).isEmpty || (splitOnByte 44 (joinWith 44 l)).all validAlgName) = true
  rw [hj]
  simp only [Bool.or_eq_true, List.all_eq_true]
  exact Or.inr h

theorem langs_join (l : List Bytes) (h : ∀ n ∈ l, validLangTag n = true ∧ n ≠ []) :
    contentRule .Languages (joinWith 44 l) = true := by
  by_cases hl : l = []
  · subst hl; rfl
  · have hc : ∀ n ∈ l, (44 : UInt8) ∉ n := fun n hn => (validLangTag_listName n (h n hn).1 (h n hn).2).2
    have hj := splitOnByte_joinWith 44 l hl hc
    show ((joinWith 44 l).isEmpty ||
      (splitOnByte 44 (joinWith 44 l)).all (fun t => validLangTag t && !t.isEmpty)) = true
    rw [hj]
    simp only [Bool.or_eq_true, List.all_eq_true]
    right
    intro n hn
    simp [(h n hn).1, (h n hn).2]

theorem post_disconnect_ok (source : Slice U8) (d : ssh.Disconnect) (n : Usize)
    (hS : octs source.val = 1 :: (octs source.val).drop 1) (h : DisconnectRead source 1#usize (.Ok (d, n))) :
    MsgPost source (.Ok (.Disconnect d, n)) := by
  obtain ⟨hn, c, hc, hu, ht, hsum, hd⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hd
  refine ⟨hn, c, hc, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  have hn1 : 1 ≤ n.val := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_append, len_of, encU32_length, encStr_length] at this
    omega
  rw [take_of_drop _ _ 1 n.val hd (by rw [len_of]; exact hn) hn1]
  have h1 : (octs source.val).take 1 = [1] := by rw [hS]; rfl
  rw [h1]
  simp only [List.append_assoc, List.singleton_append]
  exact dec_disconnect ctx _ _ _ (by omega) (by omega)

theorem post_disconnect_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 1 :: (octs source.val).drop 1) (h : DisconnectRead source 1#usize (.Err e)) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨c, d, l, rfl, hb, hd, hl⟩ := inv_disconnect ctx _ M hM
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, List.length_append, encU32_length, encStr_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  refine ⟨c, d, l, [], by rw [e1, hb]; simp, hv.2.1, hv.2.2, by omega⟩

theorem post_ignore_ok (source : Slice U8) (d : ssh.Ignore) (n : Usize)
    (hS : octs source.val = 2 :: (octs source.val).drop 1) (h : IgnoreRead source 1#usize (.Ok (d, n))) :
    MsgPost source (.Ok (.Ignore d, n)) := by
  obtain ⟨hn, hsum, hd⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hd
  refine ⟨hn, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  have hn1 : 1 ≤ n.val := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_append, len_of, encStr_length] at this
    omega
  rw [take_of_drop _ _ 1 n.val hd (by rw [len_of]; exact hn) hn1]
  have h1 : (octs source.val).take 1 = [2] := by rw [hS]; rfl
  rw [h1]
  exact dec_ignore ctx _ (by omega)

theorem post_ignore_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 2 :: (octs source.val).drop 1) (h : IgnoreRead source 1#usize (.Err e)) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨d, rfl, hb, hd⟩ := inv_ignore ctx _ M hM
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, encStr_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  exact ⟨d, [], by rw [e1, hb]; simp, by omega⟩

theorem post_debug_ok (source : Slice U8) (d : ssh.Debug) (n : Usize)
    (hS : octs source.val = 4 :: (octs source.val).drop 1) (h : DebugRead source 1#usize (.Ok (d, n))) :
    MsgPost source (.Ok (.Debug d, n)) := by
  obtain ⟨hn, hu, ht, hsum, hd⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hd
  refine ⟨hn, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  have hd' : (octs source.val).drop 1 = [oct d.always_display.value] ++
      (encStr (spb source.val d.message) ++ encStr (spb source.val d.language)) ++
      (octs source.val).drop n.val := by rw [hd]; simp
  have hn1 : 1 ≤ n.val := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_append, List.length_cons, len_of, encStr_length] at this
    omega
  rw [take_of_drop _ _ 1 n.val hd' (by rw [len_of]; exact hn) hn1]
  have h1 : (octs source.val).take 1 = [4] := by rw [hS]; rfl
  rw [h1]
  simp only [List.singleton_append, List.cons_append]
  exact dec_debug ctx _ _ _ (by omega) (by omega)

theorem post_debug_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 4 :: (octs source.val).drop 1) (h : DebugRead source 1#usize (.Err e)) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨c, m, l, rfl, hb, hm, hl⟩ := inv_debug ctx _ M hM
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, List.length_append, encStr_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  exact ⟨c, m, l, [], by rw [e1, hb]; simp, hv.1, hv.2, by omega⟩

theorem post_service_ok (source : Slice U8) (sv : ssh.Service) (n : Usize) (k : UInt8)
    (hS : octs source.val = k :: (octs source.val).drop 1) (h : ServiceRead source 1#usize (.Ok (sv, n)))
    (hk : k = 5 ∨ k = 6) :
    n.val ≤ source.length ∧ ∀ ctx, decodeMsg ctx ((octs source.val).take n.val) =
      decodeMsg ctx (k :: encStr (spb source.val sv.name)) := by
  obtain ⟨hn, hv, hd⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hd
  refine ⟨hn, fun ctx => ?_⟩
  have hn1 : 1 ≤ n.val := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_append, len_of, encStr_length] at this
    omega
  rw [take_of_drop _ _ 1 n.val hd (by rw [len_of]; exact hn) hn1]
  have h1 : (octs source.val).take 1 = [k] := by rw [hS]; rfl
  rw [h1]
  rfl

theorem post_service_len (source : Slice U8) (sv : ssh.Service) (n : Usize)
    (h : ServiceRead source 1#usize (.Ok (sv, n))) : (spb source.val sv.name).length < 2 ^ 32 := by
  obtain ⟨hn, hv, hd⟩ := h
  have := SshMessages.validAlgName_length _ hv
  omega

theorem post_unimplemented_ok (source : Slice U8) (u : ssh.Unimplemented) (n : Usize)
    (hS : octs source.val = 3 :: (octs source.val).drop 1)
    (h : FixedRead ssh.Unimplemented.bytes 4 source 1#usize (.Ok (u, n))) :
    MsgPost source (.Ok (.Unimplemented u, n)) := by
  obtain ⟨hn, h4, hb⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hn h4 hb
  have hl : source.val.length = source.length := rfl
  refine ⟨by omega, core.num.U32.from_be_bytes u.sequence, Pz.u32_get _, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  have hx : u.sequence = Std.Array.make 4#usize [source.val[1], source.val[1 + 1],
      source.val[1 + 2], source.val[1 + 3]] (by simp) := by
    apply Std.Array.ext
    change ssh.Unimplemented.bytes u = _
    rw [hb, take4 source.val 1 (by omega)]
    rfl
  have hd : (octs source.val).drop 1 = encU32 (UInt32.ofNat (core.num.U32.from_be_bytes u.sequence).val) ++
      (octs source.val).drop n.val := by
    rw [hx, Pz.be32_val, encU32_bytes, drop_cons4 source.val 1 (by omega), hn]
  rw [take_of_drop _ _ 1 n.val hd (by rw [len_of]; omega) (by omega)]
  have h1 : (octs source.val).take 1 = [3] := by rw [hS]; rfl
  rw [h1]
  exact dec_unimplemented ctx _

theorem post_unimplemented_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 3 :: (octs source.val).drop 1)
    (h : FixedRead ssh.Unimplemented.bytes 4 source 1#usize (.Err e)) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨sq, rfl, hb⟩ := inv_unimplemented ctx _ M hM
  obtain ⟨-, h5⟩ := h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, encU32_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at h5
  omega

theorem post_newkeys (source : Slice U8) (n : Usize) (hn : n.val = 1) (hl : n.val ≤ source.length)
    (hS : octs source.val = 21 :: (octs source.val).drop 1) :
    MsgPost source (.Ok (.NewKeys, n)) := by
  refine ⟨hl, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  rw [hn, hS]
  rfl

theorem post_service_err (source : Slice U8) (e : ssh.Error) (k : UInt8)
    (hS : octs source.val = k :: (octs source.val).drop 1) (h : ServiceRead source 1#usize (.Err e))
    (hinv : ∀ ctx M, decodeMsg ctx (k :: (octs source.val).drop 1) = .ok M →
      ∃ d, ((M = .serviceRequest d ∨ M = .serviceAccept d) ∧ (M.SendValid → validAlgName d = true)) ∧
        (octs source.val).drop 1 = encStr d) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨d, ⟨-, hvd⟩, hb⟩ := hinv ctx M hM
  apply h
  have e1 : (1#usize : Usize).val = 1 := rfl
  exact ⟨d, [], by rw [e1, hb]; simp, hvd hv⟩

theorem post_other_ok (source : Slice U8) (num : U8) (u : ssh.Unknown) (n : Usize)
    (hS : octs source.val = oct num :: (octs source.val).drop 1)
    (hnum : num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21]) (hn : n.val = source.length)
    (hs : u.data.start.val = 1) (he : u.data.end.val = source.length) :
    MsgPost source (.Ok (.Other num u, n)) := by
  refine ⟨by omega, hnum, hn, hs, he, fun ctx => ?_⟩
  show decodeMsg ctx (octs source.val) = (pBody ctx (oct num)).run' ((octs source.val).drop 1)
  conv_lhs => rw [hS]
  rfl

theorem post_empty (source : Slice U8) (e : ssh.Error) (h : source.length ≤ (0#usize : Usize).val) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  have he : octs source.val = [] := by
    have := len_of source
    have e0 : (0#usize : Usize).val = 0 := rfl
    rw [e0] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  left
  refine ⟨.emptyPayload, ?_⟩
  show decodeMsg ctx (octs source.val) = _
  rw [he]
  rfl

theorem post_kexinit_ok (source : Slice U8) (k : ssh.KexInit) (n : Usize)
    (hS : octs source.val = 20 :: (octs source.val).drop 1) (h : KexRead source 1#usize (.Ok (k, n))) :
    MsgPost source (.Ok (.KexInit k, n)) := by
  obtain ⟨hn, hne1, hc1, hne2, hc2, hne3, hc3, hne4, hc4, hne5, hc5, hne6, hc6, hne7, hc7, hne8, hc8, hc9, hc10, hsum, hd⟩ := h
  have e1 : (1#usize : Usize).val = 1 := rfl
  rw [e1] at hd
  refine ⟨hn, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  have hd' : (octs source.val).drop 1 = (octs k.cookie.val ++ (encStr (spb source.val k.kex_algorithms) ++ (encStr (spb source.val k.server_host_key_algorithms) ++ (encStr (spb source.val k.encryption_client_to_server) ++ (encStr (spb source.val k.encryption_server_to_client) ++ (encStr (spb source.val k.mac_client_to_server) ++ (encStr (spb source.val k.mac_server_to_client) ++ (encStr (spb source.val k.compression_client_to_server) ++ (encStr (spb source.val k.compression_server_to_client) ++ (encStr (spb source.val k.languages_client_to_server) ++ (encStr (spb source.val k.languages_server_to_client) ++ (oct k.first_kex_packet_follows.value :: encU32 (UInt32.ofNat k.reserved.val))))))))))))) ++ (octs source.val).drop n.val := by
    rw [hd]; simp only [List.append_assoc, List.cons_append]
  have hn1 : 1 ≤ n.val := by
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_append, List.length_cons, len_of, encStr_length] at this
    omega
  rw [take_of_drop _ _ 1 n.val hd' (by rw [len_of]; exact hn) hn1]
  have h1 : (octs source.val).take 1 = [20] := by rw [hS]; rfl
  rw [h1, List.singleton_append]
  exact dec_kexinit ctx _ (by simp [octs_length]) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by omega) (getD_some _ (nm_listName _ hc1) []) (by omega) (getD_some _ (nm_listName _ hc2) []) (by omega) (getD_some _ (nm_listName _ hc3) []) (by omega) (getD_some _ (nm_listName _ hc4) []) (by omega) (getD_some _ (nm_listName _ hc5) []) (by omega) (getD_some _ (nm_listName _ hc6) []) (by omega) (getD_some _ (nm_listName _ hc7) []) (by omega) (getD_some _ (nm_listName _ hc8) []) (by omega) (getD_some _ (lang_listName _ hc9) []) (by omega) (getD_some _ (lang_listName _ hc10) []) _ _

theorem post_kexinit_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 20 :: (octs source.val).drop 1) (h : KexRead source 1#usize (.Err e)) :
    MsgPost source (.Err e) := by
  unfold MsgPost
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨K, c, rfl, hf, hC, hb, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10⟩ := inv_kexinit ctx _ M hM
  obtain ⟨hcook, halg, hlang, -⟩ := hv
  obtain ⟨hne1, hv1⟩ := halg K.kexAlgs (by simp)
  obtain ⟨hk1, hn1⟩ := names_join K.kexAlgs hne1 hv1
  obtain ⟨hne2, hv2⟩ := halg K.hostKeyAlgs (by simp)
  obtain ⟨hk2, hn2⟩ := names_join K.hostKeyAlgs hne2 hv2
  obtain ⟨hne3, hv3⟩ := halg K.encC2S (by simp)
  obtain ⟨hk3, hn3⟩ := names_join K.encC2S hne3 hv3
  obtain ⟨hne4, hv4⟩ := halg K.encS2C (by simp)
  obtain ⟨hk4, hn4⟩ := names_join K.encS2C hne4 hv4
  obtain ⟨hne5, hv5⟩ := halg K.macC2S (by simp)
  obtain ⟨hk5, hn5⟩ := names_join K.macC2S hne5 hv5
  obtain ⟨hne6, hv6⟩ := halg K.macS2C (by simp)
  obtain ⟨hk6, hn6⟩ := names_join K.macS2C hne6 hv6
  obtain ⟨hne7, hv7⟩ := halg K.compC2S (by simp)
  obtain ⟨hk7, hn7⟩ := names_join K.compC2S hne7 hv7
  obtain ⟨hne8, hv8⟩ := halg K.compS2C (by simp)
  obtain ⟨hk8, hn8⟩ := names_join K.compS2C hne8 hv8
  have hk9 := langs_join K.langC2S (hlang K.langC2S (by simp))
  have hk10 := langs_join K.langS2C (hlang K.langS2C (by simp))
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, List.length_append, encNameList, encStr_length, encU32_length, hC] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  refine ⟨K.cookie, joinWith 44 K.kexAlgs, joinWith 44 K.hostKeyAlgs, joinWith 44 K.encC2S, joinWith 44 K.encS2C, joinWith 44 K.macC2S, joinWith 44 K.macS2C, joinWith 44 K.compC2S, joinWith 44 K.compS2C, joinWith 44 K.langC2S, joinWith 44 K.langS2C, c, K.reserved, [], hC, by rw [e1, hb]; simp [encNameList], hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, by omega⟩

theorem message_parse_spec (source : Slice U8) :
    ssh.Message.parse source ⦃ r => MsgPost source r ⦄ := by
  unfold ssh.Message.parse
  apply WP.spec_bind (byte_spec source 0#usize)
  intro r h
  rcases r with ⟨num, n1⟩ | e <;> simp only [ByteRead] at h
  · obtain ⟨hn1, hS⟩ := head_of source num n1 h
    have hn1' : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [hn1]; rfl)
    subst hn1'
    tryok
    split
    · -- Disconnect
      have hS' : octs source.val = 1 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (disconnect_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact post_disconnect_ok source body n hS' h
      · tryerr
        exact post_disconnect_err source e hS' h
    · -- Ignore
      have hS' : octs source.val = 2 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (ignore_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact post_ignore_ok source body n hS' h
      · tryerr
        exact post_ignore_err source e hS' h
    · -- Unimplemented
      have hS' : octs source.val = 3 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (fixed_unimplemented_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact post_unimplemented_ok source body n hS' h
      · tryerr
        exact post_unimplemented_err source e hS' h
    · -- Debug
      have hS' : octs source.val = 4 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (debug_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact post_debug_ok source body n hS' h
      · tryerr
        exact post_debug_err source e hS' h
    · -- ServiceRequest
      have hS' : octs source.val = 5 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (service_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        obtain ⟨hl, hdec⟩ := post_service_ok source body n 5 hS' h (by decide)
        refine ⟨hl, fun ctx => ?_⟩
        show decodeMsg ctx ((octs source.val).take n.val) = _
        rw [hdec ctx]
        exact dec_service_request ctx _ (post_service_len source body n h)
      · tryerr
        apply post_service_err source e 5 hS' h
        intro ctx M hM
        obtain ⟨d, rfl, hb, -⟩ := inv_service_request ctx _ M hM
        exact ⟨d, ⟨Or.inl rfl, fun hv => hv⟩, hb⟩
    · -- ServiceAccept
      have hS' : octs source.val = 6 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (service_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        obtain ⟨hl, hdec⟩ := post_service_ok source body n 6 hS' h (by decide)
        refine ⟨hl, fun ctx => ?_⟩
        show decodeMsg ctx ((octs source.val).take n.val) = _
        rw [hdec ctx]
        exact dec_service_accept ctx _ (post_service_len source body n h)
      · tryerr
        apply post_service_err source e 6 hS' h
        intro ctx M hM
        obtain ⟨d, rfl, hb, -⟩ := inv_service_accept ctx _ M hM
        exact ⟨d, ⟨Or.inr rfl, fun hv => hv⟩, hb⟩
    · -- KexInit
      have hS' : octs source.val = 20 :: (octs source.val).drop 1 := hS
      apply WP.spec_bind (kexinit_parse_spec source 1#usize)
      intro r h
      rcases r with ⟨body, n⟩ | e
      · tryok
        simp only [WP.spec_ok]
        exact post_kexinit_ok source body n hS' h
      · tryerr
        exact post_kexinit_err source e hS' h
    · -- NewKeys
      simp only [WP.spec_ok]
      exact post_newkeys source 1#usize rfl (by omega) hS
    · -- Other
      rename_i h1 h2 h3 h4 h5 h6 h7 h8
      unfold ssh.Unknown.parse ssh.to_end
      simp only [bind_ok, uncurry_apply_pair]
      unfold ssh.Unknown.fits
      obtain ⟨q, hq, hqv⟩ := span_len_eq ⟨1#usize, Slice.len source⟩
      rw [hq, bind_ok]
      simp only [lift, bind_ok, fits_eq]
      have hl : source.val.length = source.length := rfl
      split_ifs with hfit
      · have hnum : num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] := by
          intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm <;>
            first
            | exact h1 (UScalar.eq_of_val_eq hm)
            | exact h2 (UScalar.eq_of_val_eq hm)
            | exact h3 (UScalar.eq_of_val_eq hm)
            | exact h4 (UScalar.eq_of_val_eq hm)
            | exact h5 (UScalar.eq_of_val_eq hm)
            | exact h6 (UScalar.eq_of_val_eq hm)
            | exact h7 (UScalar.eq_of_val_eq hm)
            | exact h8 (UScalar.eq_of_val_eq hm)
        rw [bind_ok]
        tryok
        rw [WP.spec_ok]
        exact post_other_ok source num ⟨⟨1#usize, Slice.len source⟩⟩ (Slice.len source) hS hnum
          (by simp) rfl (by simp)
      · rw [bind_ok]
        tryerr
        unfold MsgPost
        intro hlen
        exfalso
        apply hfit
        rw [core.num.Usize.saturating_add_val_eq]
        have e1 : (1#usize : Usize).val = 1 := rfl
        have hq1 : q.val = source.length - 1 := by
          rw [hqv]
          show (Slice.len source).val - (1#usize : Usize).val = _
          rw [Slice.len_val, e1]
        rw [e1]
        exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  · obtain ⟨rfl, h0⟩ := h
    tryerr
    exact post_empty source _ h0

/-- `Message::parse` against the RFC spec: a transport message it reads is what
`decodeMsg` reads from the bytes it consumed, in every context (RFC 4253 sections 7.1,
10, 11; RFC 4251 sections 5 and 6); any other message number is left to the layer
whose number it is, with the payload's meaning `pBody` of that number; and when it
refuses a payload of at most 32768 bytes (RFC 4253 section 6.1), every context reads
it as an error or as a message that breaks a sender rule, both refusals `RecvAllowed`
allows. -/
theorem message_parse_rfc (source : Slice U8) :
    ssh.Message.parse source ⦃ r => match r with
      | .Ok (m, n) => n.val ≤ source.length ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
              .ok (.disconnect (UInt32.ofNat c.val) (((source.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)))
                (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Ignore d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.ignore (((source.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
              .ok (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (((source.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceRequest s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.serviceRequest (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceAccept s => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.serviceAccept (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .KexInit k => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) =
            .ok (.kexinit ⟨k.cookie.val.map (fun b => UInt8.ofBitVec b.bv), (Ssh.splitNameList ((source.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [], (Ssh.splitNameList ((source.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD [],
              UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0, UInt32.ofNat k.reserved.val⟩)
        | .NewKeys => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) = .ok .newkeys
        | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
            u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
            ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
              (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
      | .Err _ => source.length ≤ 32768 → ∀ ctx,
          (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
          (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M)) ⦄ :=
  message_parse_spec source

/-- The mpint check against RFC 4251 section 5: `check_mpint` accepts exactly
the strings that represent an integer, minimal two's complement with zero as
the empty string, and refuses the rest with `Mpint`. -/
theorem check_mpint_rfc (data : Slice U8) :
    ssh.check_mpint data ⦃ r =>
      (r = .Ok () ↔ ∃ v, Ssh.MpintRep v (data.val.map (fun b => UInt8.ofBitVec b.bv))) ∧
      (r ≠ .Ok () → r = .Err .Mpint) ⦄ := by
  apply WP.spec_mono (check_mpint_spec data)
  intro r hr
  rw [hr]
  change ((if mpintMinimal (octs data.val) = true then core.result.Result.Ok () else .Err ssh.Error.Mpint) = .Ok () ↔
      ∃ v, MpintRep v (octs data.val)) ∧ _
  by_cases hm : mpintMinimal (octs data.val) = true
  · rw [ite_pos' hm]
    exact ⟨Iff.intro (fun _ => ⟨twosVal (octs data.val), hm, rfl⟩) (fun _ => rfl), fun h => absurd rfl h⟩
  · rw [ite_neg' hm]
    refine ⟨Iff.intro (fun h => by cases h) (fun h => ?_), fun _ => rfl⟩
    obtain ⟨v, hv, -⟩ := h
    exact absurd hv hm

end SshRfcMessages
