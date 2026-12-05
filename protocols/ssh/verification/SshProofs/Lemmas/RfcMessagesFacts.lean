import SshProofs.Lemmas.Messages
import SshProofs.Lemmas.DecodeFacts

/-! # Pure helpers and postconditions for transport message parsing -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshDecodeFacts SshNameFacts

/-- What `Message::read` gives: the message at the start of the payload. -/
def MsgReadEff (source : Slice U8) (r : core.result.Result (ssh.Message × Usize) ssh.Error) : Prop :=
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
            .ok (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((source.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((source.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((source.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((source.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((source.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((source.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((source.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((source.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((source.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((source.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })
        | .NewKeys => ∀ ctx, Ssh.decodeMsg ctx ((source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val) = .ok .newkeys
        | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
            u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
            ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
              (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
      | .Err _ => source.length ≤ 32768 → ∀ ctx,
          (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
          (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M))

/-- For a transport message `Message::read` read, the payload starts with
its number. -/
def HeadPost (source : Slice U8) : core.result.Result (ssh.Message × Usize) ssh.Error → Prop
  | .Ok (.Other _ _, _) => True
  | .Ok _ => ∃ k : UInt8, k.toNat ∈ [1, 2, 3, 4, 5, 6, 20, 21] ∧ octs source.val = k :: (octs source.val).drop 1
  | .Err _ => True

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
    MsgReadEff source (.Ok (.Disconnect d, n)) := by
  obtain ⟨c, dok⟩ := h
  have hn := dok.in_bounds
  have hc := dok.code_eq
  have hsum := dok.total_le
  have hd := dok.drop_eq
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
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨w, hinv⟩ := inv_disconnect ctx _ M hM
  have hMeq := hinv.msg_eq
  subst hMeq
  have hb := hinv.body_eq
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, List.length_append, encU32_length, encStr_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  exact ⟨{ code := w.code, desc := w.desc, lang := w.lang, rest := [] }, {
    drop_eq := by dsimp only; rw [e1, hb]; simp
    desc_utf8 := hv.2.1
    lang_ok := hv.2.2
    total_le := by dsimp only; omega
  }⟩

theorem post_ignore_ok (source : Slice U8) (d : ssh.Ignore) (n : Usize)
    (hS : octs source.val = 2 :: (octs source.val).drop 1) (h : IgnoreRead source 1#usize (.Ok (d, n))) :
    MsgReadEff source (.Ok (.Ignore d, n)) := by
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
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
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
    MsgReadEff source (.Ok (.Debug d, n)) := by
  have hn := h.in_bounds
  have hsum := h.total_le
  have hd := h.drop_eq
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
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨w, hinv⟩ := inv_debug ctx _ M hM
  have hMeq := hinv.msg_eq
  subst hMeq
  have hb := hinv.body_eq
  apply h
  have hlen' := congrArg List.length hS
  rw [hb] at hlen'
  simp only [len_of, List.length_cons, List.length_append, encStr_length] at hlen'
  have e1 : (1#usize : Usize).val = 1 := rfl
  exact ⟨{ flag := w.flag, msg := w.msg, lang := w.lang, rest := [] }, {
    drop_eq := by dsimp only; rw [e1, hb]; simp
    msg_utf8 := hv.1
    lang_ok := hv.2
    total_le := by dsimp only; omega
  }⟩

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
    MsgReadEff source (.Ok (.Unimplemented u, n)) := by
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
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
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
    MsgReadEff source (.Ok (.NewKeys, n)) := by
  refine ⟨hl, fun ctx => ?_⟩
  show decodeMsg ctx ((octs source.val).take n.val) = _
  rw [hn, hS]
  rfl

theorem post_service_err (source : Slice U8) (e : ssh.Error) (k : UInt8)
    (hS : octs source.val = k :: (octs source.val).drop 1) (h : ServiceRead source 1#usize (.Err e))
    (hinv : ∀ ctx M, decodeMsg ctx (k :: (octs source.val).drop 1) = .ok M →
      ∃ d, ((M = .serviceRequest d ∨ M = .serviceAccept d) ∧ (M.SendValid → validAlgName d = true)) ∧
        (octs source.val).drop 1 = encStr d) :
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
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
    MsgReadEff source (.Ok (.Other num u, n)) := by
  refine ⟨by omega, hnum, hn, ?_⟩
  refine ⟨hs, he, fun ctx => ?_⟩
  show decodeMsg ctx (octs source.val) = (pBody ctx (oct num)).run' ((octs source.val).drop 1)
  conv_lhs => rw [hS]
  rfl

theorem post_empty (source : Slice U8) (e : ssh.Error) (h : source.length ≤ (0#usize : Usize).val) :
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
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
    MsgReadEff source (.Ok (.KexInit k, n)) := by
  have hn := h.in_bounds
  have hsum := h.total_le
  have hd := h.drop_eq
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
    (by omega) (getD_some _ (nm_listName _ h.ok1) [])
    (by omega) (getD_some _ (nm_listName _ h.ok2) [])
    (by omega) (getD_some _ (nm_listName _ h.ok3) [])
    (by omega) (getD_some _ (nm_listName _ h.ok4) [])
    (by omega) (getD_some _ (nm_listName _ h.ok5) [])
    (by omega) (getD_some _ (nm_listName _ h.ok6) [])
    (by omega) (getD_some _ (nm_listName _ h.ok7) [])
    (by omega) (getD_some _ (nm_listName _ h.ok8) [])
    (by omega) (getD_some _ (lang_listName _ h.ok9) [])
    (by omega) (getD_some _ (lang_listName _ h.ok10) []) _ _

theorem post_kexinit_err (source : Slice U8) (e : ssh.Error)
    (hS : octs source.val = 20 :: (octs source.val).drop 1) (h : KexRead source 1#usize (.Err e)) :
    MsgReadEff source (.Err e) := by
  unfold MsgReadEff
  intro hlen ctx
  apply rej_of
  intro M hM hv
  change decodeMsg ctx (octs source.val) = .ok M at hM
  rw [hS] at hM
  obtain ⟨K, c, dk⟩ := inv_kexinit ctx _ M hM
  have hMeq := dk.msg_eq
  subst hMeq
  have hC := dk.cookie_len
  have hb := dk.body_eq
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
  exact ⟨{
    cookie := K.cookie
    x1 := joinWith 44 K.kexAlgs
    x2 := joinWith 44 K.hostKeyAlgs
    x3 := joinWith 44 K.encC2S
    x4 := joinWith 44 K.encS2C
    x5 := joinWith 44 K.macC2S
    x6 := joinWith 44 K.macS2C
    x7 := joinWith 44 K.compC2S
    x8 := joinWith 44 K.compS2C
    x9 := joinWith 44 K.langC2S
    x10 := joinWith 44 K.langS2C
    follows := c
    reserved := K.reserved
    rest := []
  }, {
    cookie_len := hC
    drop_eq := by rw [e1, hb]; simp [encNameList]
    ne1 := hn1, ok1 := hk1
    ne2 := hn2, ok2 := hk2
    ne3 := hn3, ok3 := hk3
    ne4 := hn4, ok4 := hk4
    ne5 := hn5, ok5 := hk5
    ne6 := hn6, ok6 := hk6
    ne7 := hn7, ok7 := hk7
    ne8 := hn8, ok8 := hk8
    ok9 := hk9, ok10 := hk10
    total_le := by dsimp only; omega
  }⟩

/-- What the top theorem says of a result of `Message::parse`. -/
def ParsePost (source : Slice U8) (r : core.result.Result (ssh.Message × Usize) ssh.Error) : Prop :=
  match r with
      | .Ok (m, n) => n.val = source.length ∧
        match m with
        | .Disconnect d => ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
            ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
              .accept (.disconnect (UInt32.ofNat c.val) (((source.val.slice d.description.start.val d.description.end.val).map (fun b => UInt8.ofBitVec b.bv)))
                (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Ignore d => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.ignore (((source.val.slice d.data.start.val d.data.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .Unimplemented u => ∃ c : U32, fictionet_pz.byteorder.U32.get u.sequence = ok c ∧
            ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
              .accept (.unimplemented (UInt32.ofNat c.val))
        | .Debug d => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.debug (UInt8.ofBitVec d.always_display.value.bv != 0) (((source.val.slice d.message.start.val d.message.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (((source.val.slice d.language.start.val d.language.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceRequest s => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.serviceRequest (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .ServiceAccept s => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.serviceAccept (((source.val.slice s.name.start.val s.name.end.val).map (fun b => UInt8.ofBitVec b.bv))))
        | .KexInit k => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <|
            .accept (.kexinit {
              cookie := k.cookie.val.map (fun b => UInt8.ofBitVec b.bv)
              kexAlgs := (Ssh.splitNameList ((source.val.slice k.kex_algorithms.start.val k.kex_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              hostKeyAlgs := (Ssh.splitNameList ((source.val.slice k.server_host_key_algorithms.start.val k.server_host_key_algorithms.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encC2S := (Ssh.splitNameList ((source.val.slice k.encryption_client_to_server.start.val k.encryption_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              encS2C := (Ssh.splitNameList ((source.val.slice k.encryption_server_to_client.start.val k.encryption_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macC2S := (Ssh.splitNameList ((source.val.slice k.mac_client_to_server.start.val k.mac_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              macS2C := (Ssh.splitNameList ((source.val.slice k.mac_server_to_client.start.val k.mac_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compC2S := (Ssh.splitNameList ((source.val.slice k.compression_client_to_server.start.val k.compression_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              compS2C := (Ssh.splitNameList ((source.val.slice k.compression_server_to_client.start.val k.compression_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langC2S := (Ssh.splitNameList ((source.val.slice k.languages_client_to_server.start.val k.languages_client_to_server.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              langS2C := (Ssh.splitNameList ((source.val.slice k.languages_server_to_client.start.val k.languages_server_to_client.end.val).map (fun b => UInt8.ofBitVec b.bv))).getD []
              firstKexFollows := UInt8.ofBitVec k.first_kex_packet_follows.value.bv != 0
              reserved := UInt32.ofNat k.reserved.val
            })
        | .NewKeys => ∀ ctx, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) <| .accept .newkeys
        | .Other num u => num.val ∉ [1, 2, 3, 4, 5, 6, 20, 21] ∧ n.val = source.length ∧
            u.data.start.val = 1 ∧ u.data.end.val = source.length ∧
            ∀ ctx, Ssh.decodeMsg ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
              (Ssh.pBody ctx (UInt8.ofBitVec num.bv)).run' ((source.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1)
      | .Err _ => source.length ≤ 32768 → ∀ ctx,
          (∃ e, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
          (∃ M, Ssh.RecvAllowed ctx (source.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M))

/-- Octets after a transport message that `Message::read` read: every
context reads the payload as `DecodeError.trailing`. -/
theorem trailing_of (source : Slice U8) (n : Nat) (k : UInt8) (M : Msg) (ctx : Ctx)
    (hk : k.toNat ∈ [1, 2, 3, 4, 5, 6, 20, 21]) (hS : octs source.val = k :: (octs source.val).drop 1)
    (hn : n < source.length) (hd : decodeMsg ctx ((octs source.val).take n) = .ok M) :
    decodeMsg ctx (octs source.val) = .error .trailing := by
  rcases n with _ | n
  · rw [List.take_zero] at hd
    cases hd
  · rw [hS] at hd ⊢
    rw [List.take_succ_cons] at hd
    have hl : ((octs source.val).drop 1).length = source.length - 1 := by
      rw [List.length_drop, len_of]
    have hR : ((octs source.val).drop 1).drop n ≠ [] := by
      intro he
      have := congrArg List.length he
      rw [List.length_drop, hl] at this
      simp only [List.length_nil] at this
      omega
    have h := dec_trailing ctx k (((octs source.val).drop 1).take n) (((octs source.val).drop 1).drop n) M hk hd hR
    rwa [List.take_append_drop] at h

theorem parse_trailing (source : Slice U8) (m : ssh.Message) (n : Usize) (e : ssh.Error)
    (hp : MsgReadEff source (.Ok (m, n))) (hh : HeadPost source (.Ok (m, n))) (hn : n.val < source.length) :
    ParsePost source (.Err e) := by
  intro hlen ctx
  left
  refine ⟨.trailing, ?_⟩
  show decodeMsg ctx (octs source.val) = _
  cases m with
  | Other num u =>
    obtain ⟨-, -, h, -⟩ := hp
    omega
  | Disconnect d =>
    obtain ⟨k, hk, hS⟩ := hh
    obtain ⟨-, c, -, hd⟩ := hp
    exact trailing_of source n.val k _ ctx hk hS hn (hd ctx)
  | Ignore d =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)
  | Unimplemented u =>
    obtain ⟨k, hk, hS⟩ := hh
    obtain ⟨-, c, -, hd⟩ := hp
    exact trailing_of source n.val k _ ctx hk hS hn (hd ctx)
  | Debug d =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)
  | ServiceRequest sv =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)
  | ServiceAccept sv =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)
  | KexInit kx =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)
  | NewKeys =>
    obtain ⟨k, hk, hS⟩ := hh
    exact trailing_of source n.val k _ ctx hk hS hn (hp.2 ctx)

theorem parse_whole (source : Slice U8) (m : ssh.Message) (n : Usize)
    (hp : MsgReadEff source (.Ok (m, n))) (hn : ¬ n.val < source.length) :
    ParsePost source (.Ok (m, n)) := by
  have hle : n.val ≤ source.length := hp.1
  have ht : (source.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val = source.val.map (fun b => UInt8.ofBitVec b.bv) :=
    List.take_of_length_le (by rw [List.length_map]; exact Nat.le_of_not_lt hn)
  simp only [MsgReadEff] at hp
  simp only [ht] at hp
  exact ⟨by omega, hp.2⟩

end SshRfcMessages
