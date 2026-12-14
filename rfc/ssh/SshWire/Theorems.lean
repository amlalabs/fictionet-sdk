import SshWire

namespace Ssh
namespace WireProps

/-- The simp set that runs the readers over what the writers produced. -/
macro "wire_run" : tactic => `(tactic| (
  simp (disch := first | omega | decide) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
    pU32_enc, pStr_enc, pBool_enc, pMpint_enc, pU32_enc', pStr_enc', pBool_enc', pMpint_enc',
    pEnd_ok, pRest_ok, Except.bind, pure, StateT.pure, Except.pure, Functor.map, StateT.map, Except.map,
    List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]))

macro "wire_len" : tactic => `(tactic| (
  simp only [encodeMsg, encAuthMethod, encGlobalReq, chanTypeData, chanReqData, encKexInit,
    List.length_append, encStr_length, encU32_length, encBool_length,
    encMpint_length, encNameList_length, List.length_singleton, List.length_cons, List.length_nil]
    at *))

macro "wire_shape" : tactic => `(tactic| (
  simp only [encodeMsg, encAuthMethod, encGlobalReq, encKexInit, List.append_assoc,
    List.singleton_append, List.cons_append]))

theorem decode_encode (ctx : Ctx) (m : Msg) (hv : m.SendValid) (hc : CtxFits ctx m)
    (hlen : (encodeMsg m).length < 2 ^ 32) : decodeMsg ctx (encodeMsg m) = .ok m := by
  cases m with
  | disconnect r d l => wire_len; wire_shape; wire_run
  | ignore d => wire_len; wire_shape; wire_run
  | unimplemented sq => wire_shape; wire_run
  | debug a ms l => wire_len; wire_shape; wire_run
  | serviceRequest n => wire_len; wire_shape; wire_run
  | serviceAccept n => wire_len; wire_shape; wire_run
  | newkeys => rfl
  | userauthSuccess => rfl
  | requestFailure => rfl
  | kexdhInit e => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexdhReply k f sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexEcdhInit q => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexEcdhReply k q sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexRequestOld n => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexRequest a n b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | kexGexGroup p g => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexInit e => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | kexGexReply k f sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | userauthBanner ms l => wire_len; wire_shape; wire_run
  | userauthPkOk a b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | userauthPasswdChangereq a b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | requestSuccess d => wire_shape; wire_run
  | channelOpenConfirmation r sn w mp d => wire_shape; wire_run
  | channelOpenFailure r c d l => wire_len; wire_shape; wire_run
  | channelWindowAdjust r b => wire_shape; wire_run
  | channelData r d => wire_len; wire_shape; wire_run
  | channelExtendedData r c d => wire_len; wire_shape; wire_run
  | channelEof r => wire_shape; wire_run
  | channelClose r => wire_shape; wire_run
  | channelSuccess r => wire_shape; wire_run
  | channelFailure r => wire_shape; wire_run
  | userauthFailure l ps =>
    simp only [Msg.SendValid] at hv
    have hl : ∀ n ∈ l, ListName n := fun n hn => validAlgName_listName n (hv.1 n hn)
    wire_len; wire_shape
    simp (disch := omega) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
      pNameList_enc _ _ hl, pBool_enc', Except.bind, pEnd_ok, pure, StateT.pure, Except.pure,
      List.nil_append, Functor.map, Except.map]
  | userauthRequest u sv a =>
    cases a
    case other n f =>
      simp only [Msg.SendValid, AuthMethod.SendValid, authMethodKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hv
      wire_len; wire_shape; wire_run
      simp only [pAuthMethod, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4]
      wire_run
    all_goals
      wire_len; wire_shape; wire_run
      simp (config := {decide := true}) only [pAuthMethod, ↓reduceIte]
      wire_run
  | globalRequest w q =>
    cases q
    case other n d =>
      simp only [Msg.SendValid, GlobalReq.SendValid, globalReqKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, h1, h2⟩ := hv
      wire_len; wire_shape; wire_run
      simp only [pGlobalReq, ite_neg' h1, ite_neg' h2]
      wire_run
    all_goals wire_len; wire_shape; wire_run; simp (config := {decide := true}) only [pGlobalReq, ↓reduceIte]
    all_goals wire_run
  | channelOpen sn w mp ty =>
    cases ty
    case other n d =>
      simp only [Msg.SendValid, ChanType.SendValid, chanTypeKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, h1, h2, h3, h4⟩ := hv
      wire_len; simp only [chanTypeName] at *; wire_shape; wire_run
      simp only [pChanType, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4]
      wire_run
    all_goals wire_len; simp only [chanTypeName] at *; wire_shape; wire_run
    all_goals simp (config := {decide := true}) only [pChanType, ↓reduceIte]
    all_goals wire_run
  | channelRequest r w q =>
    simp only [CtxFits] at hc
    have hsess : ∀ n d, (ctx.channelType = some .session ∨ ctx.channelType = none) →
        q = .other n d → n ∉ chanReqKnown := by
      intro n d hct hq
      rcases hct with hct | hct <;> rw [hct] at hc <;> exact hc n d hq
    generalize hct : ctx.channelType = ct at hc
    rcases ct with _ | ty
    · -- no channel type known: the session meaning
      cases q
      case other n d =>
        have hk := hsess n d (Or.inr hct) rfl
        simp only [chanReqKnown, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true] at hk
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hk
        wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        simp only [hct, pChanReq, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4, ite_neg' h5, ite_neg' h6,
          ite_neg' h7, ite_neg' h8, ite_neg' h9, ite_neg' h10, ite_neg' h11]
        wire_run
      all_goals wire_len; simp only [chanReqName] at *; wire_shape; wire_run
      all_goals simp (config := {decide := true}) only [hct, pChanReq, ↓reduceIte]
      all_goals wire_run
    · cases ty
      case session =>
        cases q
        case other n d =>
          have hk := hsess n d (Or.inl hct) rfl
          simp only [chanReqKnown, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
            and_true] at hk
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hk
          wire_len; simp only [chanReqName] at *; wire_shape; wire_run
          simp only [hct, pChanReq, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4, ite_neg' h5, ite_neg' h6,
            ite_neg' h7, ite_neg' h8, ite_neg' h9, ite_neg' h10, ite_neg' h11]
          wire_run
        all_goals wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        all_goals simp (config := {decide := true}) only [hct, pChanReq, ↓reduceIte]
        all_goals wire_run
      all_goals
        obtain ⟨n, d, rfl⟩ := hc
        wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        simp only [hct]
        wire_run
  | kexinit k =>
    obtain ⟨c, ka, hk, ec, es, mc, ms, cc, cs, lc, ls, f, rsv⟩ := k
    simp only [Msg.SendValid, KexInit.SendValid, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hv
    obtain ⟨hcookie, ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩, ⟨-, h6⟩, ⟨-, h7⟩, ⟨-, h8⟩⟩,
      ⟨h9, h10⟩, -⟩ := hv
    have a1 : ∀ n ∈ ka, ListName n := fun n hn => validAlgName_listName n (h1 n hn)
    have a2 : ∀ n ∈ hk, ListName n := fun n hn => validAlgName_listName n (h2 n hn)
    have a3 : ∀ n ∈ ec, ListName n := fun n hn => validAlgName_listName n (h3 n hn)
    have a4 : ∀ n ∈ es, ListName n := fun n hn => validAlgName_listName n (h4 n hn)
    have a5 : ∀ n ∈ mc, ListName n := fun n hn => validAlgName_listName n (h5 n hn)
    have a6 : ∀ n ∈ ms, ListName n := fun n hn => validAlgName_listName n (h6 n hn)
    have a7 : ∀ n ∈ cc, ListName n := fun n hn => validAlgName_listName n (h7 n hn)
    have a8 : ∀ n ∈ cs, ListName n := fun n hn => validAlgName_listName n (h8 n hn)
    have a9 : ∀ n ∈ lc, ListName n := fun n hn => validLangTag_listName n (h9 n hn).1 (h9 n hn).2
    have a10 : ∀ n ∈ ls, ListName n := fun n hn => validLangTag_listName n (h10 n hn).1 (h10 n hn).2
    wire_len; wire_shape
    simp (disch := omega) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
      pTake_append' 16 c _ hcookie, pNameList_enc _ _ a1, pNameList_enc _ _ a2, pNameList_enc _ _ a3,
      pNameList_enc _ _ a4, pNameList_enc _ _ a5, pNameList_enc _ _ a6, pNameList_enc _ _ a7,
      pNameList_enc _ _ a8, pNameList_enc _ _ a9, pNameList_enc _ _ a10, pBool_enc, pU32_enc',
      Except.bind, pEnd_ok, pure, StateT.pure, Except.pure, List.nil_append, Functor.map, Except.map]
  | unrecognized n b =>
    simp only [CtxFits] at hc
    simp only [Msg.SendValid, fixedNumbers] at hv
    obtain ⟨h0, hfix⟩ := hv
    obtain ⟨c1, c2, c3⟩ := hc
    simp only [encodeMsg, List.singleton_append, decodeMsg_cons]
    have hn := n.toNat_lt
    simp only [pBody]
    split
    all_goals try (rename_i heq; exfalso; rw [heq] at hfix; exact hfix (by decide))
    case h_9 heq | h_10 heq =>
      obtain ⟨d1, d2, d3⟩ := c1 (by omega)
      generalize ctx.kex = kk at *
      rcases kk with _ | ⟨_ | _ | _ | _⟩
      all_goals first | exact absurd rfl d1 | exact absurd rfl d2 | exact absurd rfl d3 | wire_run
    case h_11 heq | h_12 heq | h_13 heq =>
      rw [ite_neg' (c2 (by omega))]
      wire_run
    case h_18 heq =>
      rw [c3 heq]
      wire_run
    case h_33 =>
      wire_run

/-- One meaning: two messages that decode back from their encodings in the same
context and share a payload are the same message. -/
theorem encode_injective (ctx : Ctx) (m₁ m₂ : Msg)
    (h₁ : decodeMsg ctx (encodeMsg m₁) = .ok m₁) (h₂ : decodeMsg ctx (encodeMsg m₂) = .ok m₂)
    (h : encodeMsg m₁ = encodeMsg m₂) : m₁ = m₂ := by
  rw [h, h₂] at h₁
  exact (Except.ok.inj h₁).symm

/-- The roundtrip in `MaySendIn` is implied by the sender rule and the context:
a message whose sender rule holds, read in a context that gives its number
this meaning, with a payload a packet can carry, is one the side may send there
(as far as roles allow). -/
theorem maySendIn_of_sendValid (ctx : Ctx) (side : Side) (m : Msg)
    (hrole : senderOf m = none ∨ senderOf m = some side) (hv : m.SendValid) (hc : CtxFits ctx m)
    (hlen : (encodeMsg m).length < 2 ^ 32) : MaySendIn ctx side m :=
  ⟨⟨hrole, hv⟩, decode_encode ctx m hv hc hlen⟩

/-! ## The identification line (RFC 4253 §4.2) -/

theorem splitLine_append (l rest : Bytes) (h : (10 : UInt8) ∉ l) :
    splitLine (l ++ 10 :: rest) = some (l, rest) := by
  induction l with
  | nil => simp [splitLine]
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, splitLine, Ne.symm h.1, ite_false, ih h.2]

theorem versionChar_ne (b : UInt8) (h : versionChar b = true) :
    b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 32 ∧ b ≠ 45 ∧ b ≠ 13 := by
  revert b; decide

/-- The bytes of the identification line after the software version. -/
def commentsPart : Option Bytes → Bytes
  | none => []
  | some c => 32 :: c

/-- The protoversions a sender may write: "2.0" (§4.2: "the 'protoversion'
MUST be "2.0""), and "1.99" for a compatibility server (§5.1). -/
theorem proto_facts {pv : Bytes} (hp : pv = nm "2.0" ∨ pv = nm "1.99") :
    pv.all versionChar = true ∧ (45 : UInt8) ∉ pv ∧ (10 : UInt8) ∉ pv ∧ (0 : UInt8) ∉ pv := by
  rcases hp with rfl | rfl <;> decide

/-- An identification body written under the sender rules (protoversion
"2.0" or "1.99", version characters, comments without null or LF) starts
with "SSH-", has no LF and no null, and parses back to the identification
under any accepted versions that include its protoversion. -/
theorem identBody_reads (accepted : List Bytes) (i : Ident)
    (hp : i.proto = nm "2.0" ∨ i.proto = nm "1.99") (hacc : i.proto ∈ accepted)
    (hs : i.software.all versionChar = true)
    (hc : ∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) :
    (∀ r, startsWithSSH (identBody i ++ r) = true) ∧ (10 : UInt8) ∉ identBody i ∧
    (0 : UInt8) ∉ identBody i ∧ parseIdentBody accepted (identBody i) = .ok i := by
  obtain ⟨hall, h45, hp10, hp0⟩ := proto_facts hp
  generalize hcmdef : commentsPart i.comments = cm
  have hbody : identBody i = nm "SSH-" ++ (i.proto ++ 45 :: (i.software ++ cm)) := by
    rw [← hcmdef]
    cases hcm : i.comments <;> simp [identBody, hcm, commentsPart]
  have hsw : ∀ b ∈ i.software, b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 32 := fun b hb => by
    have := versionChar_ne b (List.all_eq_true.mp hs b hb)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hcm10 : (10 : UInt8) ∉ cm ∧ (0 : UInt8) ∉ cm := by
    rw [← hcmdef]
    cases hcm : i.comments with
    | none => simp [commentsPart]
    | some c =>
      obtain ⟨h0, h10⟩ := hc c hcm
      simp only [commentsPart, List.mem_cons, not_or]
      exact ⟨⟨by decide, fun h => h10 (List.contains_iff_mem.mpr h)⟩,
        ⟨by decide, fun h => h0 (List.contains_iff_mem.mpr h)⟩⟩
  have hn10 : (10 : UInt8) ∉ identBody i := by
    rw [hbody]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, hp10, by decide, fun h => (hsw _ h).2.1 rfl, hcm10.1⟩
  have hn0 : (0 : UInt8) ∉ identBody i := by
    rw [hbody]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, hp0, by decide, fun h => (hsw _ h).1 rfl, hcm10.2⟩
  have hstart : ∀ r, startsWithSSH (identBody i ++ r) = true := by
    intro r
    simp only [startsWithSSH, hbody, List.append_assoc]
    rw [List.take_left' (by decide)]
    simp
  have htw : (i.software ++ cm).takeWhile (· != 32) = i.software := by
    rw [List.takeWhile_append_of_pos (by intro b hb; simpa using (hsw b hb).2.2)]
    rw [← hcmdef]; cases i.comments <;> simp [commentsPart]
  have hsplit2 : ∃ x xs, splitOnByte 45 (i.software ++ cm) = x :: xs := by
    cases h : splitOnByte 45 (i.software ++ cm) with
    | nil =>
      exfalso
      cases hx : i.software ++ cm with
      | nil => rw [hx] at h; simp [splitOnByte] at h
      | cons b r =>
        rw [hx] at h
        simp only [splitOnByte] at h
        split at h
        · simp at h
        · split at h <;> simp at h
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨x, xs, hx⟩ := hsplit2
  have hparse : parseIdentBody accepted (identBody i) = .ok i := by
    unfold parseIdentBody
    rw [ite_neg' (by intro h; exact hn0 (List.contains_iff_mem.mp h))]
    have hdrop : (identBody i).drop 4 = i.proto ++ 45 :: (i.software ++ cm) := by
      rw [hbody, List.drop_left' (by decide)]
    simp only [hdrop]
    rw [splitOnByte_sep 45 i.proto _ h45, hx]
    simp only
    have hd2 : (i.proto ++ 45 :: (i.software ++ cm)).drop (i.proto.length + 1) = i.software ++ cm := by
      rw [show i.proto.length + 1 = (i.proto ++ [45]).length by simp]
      rw [show i.proto ++ 45 :: (i.software ++ cm) = (i.proto ++ [45]) ++ (i.software ++ cm) by simp]
      rw [List.drop_left]
    rw [hd2, htw, List.drop_left]
    simp only [hall, hs, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_neg' (by simpa using hacc)]
    rw [← hcmdef]
    obtain ⟨p, sw, cmt⟩ := i
    cases cmt <;> simp [commentsPart]
  exact ⟨hstart, hn10, hn0, hparse⟩

theorem identBody_noLF (i : Ident) (hv : i.SendValid) : (10 : UInt8) ∉ identBody i ∧ (0 : UInt8) ∉ identBody i := by
  obtain ⟨hp, hs, hc, -⟩ := hv
  obtain ⟨-, h10, h0, -⟩ := identBody_reads [nm "2.0"] i (Or.inl hp) (by simp [hp]) hs hc
  exact ⟨h10, h0⟩

/-- The pieces of reading an identification line written under the sender
rules: it starts with "SSH-", the line ends at its LF, and its body parses
back to the identification under any accepted versions that include "2.0". -/
theorem identLine_reads (mode : IdentMode) (accepted : List Bytes) (hacc : nm "2.0" ∈ accepted)
    (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    startsWithSSH (identLine i ++ rest) = true ∧
    takeIdentLine mode (identLine i ++ rest) = .ok (identBody i, rest) ∧
    startsWithSSH (identBody i) = true ∧
    parseIdentBody accepted (identBody i) = .ok i := by
  obtain ⟨hp, hs, hc, hlen⟩ := hv
  obtain ⟨hstartB, hnl, -, hparse⟩ := identBody_reads accepted i (Or.inl hp) (hp ▸ hacc) hs hc
  have hline : identLine i ++ rest = (identBody i ++ [13]) ++ 10 :: rest := by
    simp [identLine]
  have hsplit : splitLine (identLine i ++ rest) = some (identBody i ++ [13], rest) := by
    rw [hline]; apply splitLine_append
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnl, by decide⟩
  have hstart : startsWithSSH (identLine i ++ rest) = true := by
    rw [identLine, List.append_assoc]; exact hstartB _
  have hll : (identLine i).length = (identBody i).length + 2 := by simp [identLine]
  have htake : takeIdentLine mode (identLine i ++ rest) = .ok (identBody i, rest) := by
    unfold takeIdentLine
    rw [hsplit]
    simp only
    rw [ite_neg' (by simp; omega)]
    simp [stripCR]
  have hstart2 : startsWithSSH (identBody i) = true := by
    simpa using hstartB []
  exact ⟨hstart, htake, hstart2, hparse⟩

/-- A client reads back the identification line a server wrote under the
sender rules, with no lines before it, and the bytes after it. -/
theorem recvServerIdent_identLine (mode : IdentMode) (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    recvServerIdent mode (identLine i ++ rest) = .ok ([], i, rest) := by
  obtain ⟨hstart, htake, -, hparse⟩ := identLine_reads mode clientAccepts (by decide) i rest hv
  unfold recvServerIdent
  simp only [recvServerIdentAux, hstart, ite_true, htake, hparse]

/-- A server reads back the identification line a client wrote under the
sender rules, and the bytes after it. -/
theorem recvClientIdent_identLine (mode : IdentMode) (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    recvClientIdent mode (identLine i ++ rest) = .ok (i, rest) := by
  obtain ⟨-, htake, hstart, hparse⟩ := identLine_reads mode serverAccepts (by decide) i rest hv
  unfold recvClientIdent
  simp only [htake, hstart, Bool.not_true, Bool.false_eq_true, ite_false, hparse]

/-! ## The readers accept exactly the RFC 4251 §5 encodings, each with one meaning -/

theorem beVal_lt (d : Bytes) : beVal d < 256 ^ d.length := by
  have := Wire.beNat_lt (d.map (fun b => (⟨b.toBitVec⟩ : Wire.Byte)))
  simpa [beVal] using this

theorem pTake_inv (n : Nat) (s a r : Bytes) (h : pTake n s = .ok (a, r)) : s = a ++ r ∧ a.length = n := by
  unfold pTake at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(List.take_append_drop n s).symm, ?_⟩
    simp; omega

/-- uint32: the reader reads four bytes, and they are the writer's bytes of
the value read. -/
theorem pU32_inv (s r : Bytes) (x : UInt32) (h : pU32 s = .ok (x, r)) : s = encU32 x ++ r := by
  simp only [pU32, bind, StateT.bind, pure, StateT.pure] at h
  cases ht : pTake 4 s with
  | error e => rw [ht] at h; cases h
  | ok ar =>
    obtain ⟨a, r'⟩ := ar
    rw [ht] at h
    simp only [Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hl⟩ := pTake_inv 4 s a r' ht
    congr 1
    have hlt := beVal_lt a
    rw [hl] at hlt
    simp only [encU32, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by simpa using hlt), ← hl, beNat_beVal]

theorem pU32_iff (s r : Bytes) (x : UInt32) : pU32 s = .ok (x, r) ↔ s = encU32 x ++ r :=
  ⟨pU32_inv s r x, fun h => h ▸ pU32_enc x r⟩

/-- boolean: any byte is read, nonzero as TRUE (RFC 4251 §5). -/
theorem pBool_iff (s r : Bytes) (b : Bool) : pBool s = .ok (b, r) ↔ ∃ c, s = c :: r ∧ b = (c != 0) := by
  constructor
  · intro h
    cases s with
    | nil => cases h
    | cons c rest =>
      simp only [pBool, bind, StateT.bind, pByte, Except.bind, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨c, by rw [h.2], h.1.symm⟩
  · rintro ⟨c, rfl, rfl⟩
    rfl

/-- string: a uint32 length and exactly that many bytes. -/
theorem pStr_inv (s r x : Bytes) (h : pStr s = .ok (x, r)) : s = encStr x ++ r ∧ x.length < 2 ^ 32 := by
  simp only [pStr, bind, StateT.bind] at h
  cases hu : pU32 s with
  | error e => rw [hu] at h; cases h
  | ok nr =>
    obtain ⟨n, s1⟩ := nr
    rw [hu] at h
    simp only [Except.bind] at h
    obtain ⟨hs1, hl⟩ := pTake_inv _ _ _ _ h
    have hs := pU32_inv _ _ _ hu
    have hn := n.toNat_lt
    refine ⟨?_, by rw [hl]; simpa using hn⟩
    rw [hs, hs1]
    simp only [encStr, encU32, hl, List.append_assoc]

theorem pStr_iff (s r x : Bytes) : pStr s = .ok (x, r) ↔ s = encStr x ++ r ∧ x.length < 2 ^ 32 :=
  ⟨pStr_inv s r x, fun ⟨h1, h2⟩ => h1 ▸ pStr_enc x r h2⟩

theorem splitOnByte_ne_nil (sep : UInt8) (d : Bytes) : splitOnByte sep d ≠ [] := by
  cases d with
  | nil => simp [splitOnByte]
  | cons b r =>
    simp only [splitOnByte]
    split
    · simp
    · split <;> simp

theorem joinWith_splitOnByte (sep : UInt8) (d : Bytes) : joinWith sep (splitOnByte sep d) = d := by
  induction d with
  | nil => rfl
  | cons b r ih =>
    simp only [splitOnByte]
    by_cases hb : b = sep
    · rw [ite_pos' hb, hb]
      obtain ⟨x, xs, hx⟩ : ∃ x xs, splitOnByte sep r = x :: xs := by
        cases h : splitOnByte sep r with
        | nil => exact absurd h (splitOnByte_ne_nil sep r)
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hx] at ih ⊢
      simp only [joinWith, List.nil_append, List.singleton_append]
      rw [ih]
    · rw [ite_neg' hb]
      cases h : splitOnByte sep r with
      | nil => exact absurd h (splitOnByte_ne_nil sep r)
      | cons x xs =>
        rw [h] at ih
        cases xs with
        | nil => simp only [joinWith] at ih ⊢; rw [ih]
        | cons y ys =>
          simp only [joinWith, List.cons_append] at ih ⊢
          rw [← ih]

theorem not_mem_splitOnByte (sep : UInt8) (d : Bytes) : ∀ x ∈ splitOnByte sep d, sep ∉ x := by
  induction d with
  | nil => simp [splitOnByte]
  | cons b r ih =>
    intro x hx
    simp only [splitOnByte] at hx
    by_cases hb : b = sep
    · rw [ite_pos' hb] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx
    · rw [ite_neg' hb] at hx
      split at hx
      · simp at hx; subst hx; simp [Ne.symm hb]
      · rename_i y ys heq
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hb, ih y (by rw [heq]; exact List.mem_cons_self)⟩
        · exact ih x (by rw [heq]; exact List.mem_cons_of_mem _ hx)

/-- name-list: the reader accepts exactly the strings whose comma-separated
parts are list names, and the list it gives back is written as the same
bytes. -/
theorem pNameList_inv (s r : Bytes) (l : List Bytes) (h : pNameList s = .ok (l, r)) :
    s = encNameList l ++ r ∧ (∀ n ∈ l, ListName n) ∧ (joinWith 44 l).length < 2 ^ 32 := by
  simp only [pNameList, bind, StateT.bind] at h
  cases hs : pStr s with
  | error e => rw [hs] at h; cases h
  | ok dr =>
    obtain ⟨d, s1⟩ := dr
    rw [hs] at h
    simp only [Except.bind] at h
    obtain ⟨hsd, hlen⟩ := pStr_inv _ _ _ hs
    cases hsp : splitNameList d with
    | none => rw [hsp] at h; cases h
    | some l' =>
      rw [hsp] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold splitNameList at hsp
      by_cases he : d.isEmpty
      · rw [ite_pos' he] at hsp
        cases hsp
        have : d = [] := List.isEmpty_iff.mp he
        subst this
        exact ⟨hsd, by simp, by simp [joinWith]⟩
      · rw [ite_neg' he] at hsp
        dsimp only at hsp
        split at hsp
        · rename_i hall
          cases hsp
          have hj := joinWith_splitOnByte 44 d
          refine ⟨by rw [hsd, encNameList, hj], fun n hn => ⟨?_, not_mem_splitOnByte 44 d n hn⟩,
            by rw [hj]; exact hlen⟩
          exact List.all_eq_true.mp hall n hn
        · cases hsp

theorem pNameList_iff (s r : Bytes) (l : List Bytes) :
    pNameList s = .ok (l, r) ↔ s = encNameList l ++ r ∧ (∀ n ∈ l, ListName n) ∧
      (joinWith 44 l).length < 2 ^ 32 :=
  ⟨pNameList_inv s r l, fun ⟨h1, h2, h3⟩ => h1 ▸ pNameList_enc l r h2 h3⟩

theorem beVal_cons (b : UInt8) (r : Bytes) : beVal (b :: r) = b.toNat * 256 ^ r.length + beVal r := by
  simp only [beVal, List.map_cons]
  rw [Wire.beNat_cons]
  simp
  rfl

theorem pow_lt_of (a c x : Nat) (h1 : 2 ^ a ≤ x) (h2 : x < 2 ^ c) : a < c :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 h2)

/-- RFC 4251 §5 mpint: the minimal two's complement form of a value is unique,
so a minimal string has one meaning and is the writer's form of it. -/
theorem mpint_unique (v : Int) (d : Bytes) (h : MpintRep v d) : d = mpintBytes v := by
  obtain ⟨hmin, hval⟩ := h
  cases d with
  | nil => simp [twosVal] at hval; subst hval; rfl
  | cons b0 rest =>
    generalize hL : rest.length = L
    have hvd : beVal (b0 :: rest) = b0.toNat * 256 ^ L + beVal rest := by rw [beVal_cons, hL]
    have hrest := beVal_lt rest
    rw [hL] at hrest
    have hb0 := b0.toNat_lt
    have hlen : (b0 :: rest).length = L + 1 := by simp [hL]
    -- the second byte, when there is one
    have hsecond : ∀ b1 rest', rest = b1 :: rest' → b1.toNat * 256 ^ (L - 1) ≤ beVal rest ∧
        beVal rest < (b1.toNat + 1) * 256 ^ (L - 1) := by
      intro b1 rest' hr
      subst hr
      have hL' : L = rest'.length + 1 := by simp at hL; omega
      rw [beVal_cons, show L - 1 = rest'.length by omega]
      have := beVal_lt rest'
      constructor
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    by_cases hneg : 128 ≤ b0.toNat
    · -- negative
      have htv : twosVal (b0 :: rest) = (beVal (b0 :: rest) : Int) - (2 ^ (8 * (L + 1)) : Nat) := by
        simp only [twosVal, hlen]
        rw [ite_pos' (by rw [UInt8.le_iff_toNat_le]; simpa using hneg)]
      rw [htv] at hval
      have hP : (256 : Nat) ^ (L + 1) = 2 ^ (8 * (L + 1)) := pow256 _
      have hbig : beVal (b0 :: rest) < 2 ^ (8 * (L + 1)) := by
        rw [← hP, ← hlen]; exact beVal_lt _
      generalize hm : 2 ^ (8 * (L + 1)) - beVal (b0 :: rest) = m
      have hv : v = -(m : Int) := by omega
      have hm0 : 0 < m := by omega
      have hmle : m ≤ 2 ^ (8 * L + 7) := by
        have : 128 * 256 ^ L ≤ beVal (b0 :: rest) := by rw [hvd]; nlinarith
        rw [pow256] at this
        have e : 2 ^ (8 * (L + 1)) = 2 * 2 ^ (8 * L + 7) := by
          rw [show 8 * (L + 1) = (8 * L + 7) + 1 by ring, pow_succ]; ring
        have e2 : 2 ^ (8 * L + 7) = 128 * 2 ^ (8 * L) := by rw [pow_add]; norm_num; ring
        omega
      have hk : (bitLen (m - 1) + 8) / 8 = L + 1 := by
        have hb := bitLen_lt (m - 1)
        rcases Nat.eq_zero_or_pos L with hL0 | hL0
        · subst hL0
          have : bitLen (m - 1) ≤ 7 := by
            rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
            · rw [h0]; decide
            · have := pow_lt_of _ _ _ (bitLen_ge (m - 1) h0) (show m - 1 < 2 ^ 7 by simp at hmle; omega)
              omega
          omega
        · -- m - 1 ≥ 2^(8L-1): the leading byte and, after 255, the next one
          have hlow : 2 ^ (8 * L - 1) ≤ m - 1 := by
            obtain ⟨b1, rest', hr⟩ : ∃ b1 rest', rest = b1 :: rest' := by
              cases rest with
              | nil => simp at hL; omega
              | cons b1 rest' => exact ⟨b1, rest', rfl⟩
            have hs := hsecond b1 rest' hr
            have hPL : (256 : Nat) ^ L = 256 * 256 ^ (L - 1) := by
              rw [← pow_succ']; congr 1; omega
            have hpw : 2 ^ (8 * L - 1) = 128 * 256 ^ (L - 1) := by
              rw [pow256, show 8 * L - 1 = 7 + 8 * (L - 1) by omega, pow_add]; norm_num
            have hP2 : 2 ^ (8 * (L + 1)) = 256 * 256 ^ L := by rw [← pow256, pow_succ']
            by_cases h255 : b0.toNat = 255
            · subst hr
              have h1 : b1.toNat < 128 := by
                have := hmin
                simp only [mpintMinimal_cons2] at this
                rw [ite_neg' (by intro h; rw [h] at h255; simp at h255),
                  ite_pos' (by apply UInt8.toNat_inj.mp; simpa using h255)] at this
                simpa [UInt8.lt_iff_toNat_lt] using this
              rw [hvd, h255] at hm
              have : beVal (b1 :: rest') < 128 * 256 ^ (L - 1) := by nlinarith [hs.2]
              omega
            · rw [hvd] at hm
              have : b0.toNat * 256 ^ L + beVal rest < 255 * 256 ^ L := by
                have : b0.toNat ≤ 254 := by omega
                nlinarith
              omega
          have hb1 := bitLen_ge (m - 1) (lt_of_lt_of_le (by positivity) hlow)
          have c1 := pow_lt_of _ _ _ hlow hb
          have c2 := pow_lt_of _ _ _ hb1 (lt_of_lt_of_le (by omega) (show m - 1 < 2 ^ (8 * L + 7) by omega))
          omega
      unfold mpintBytes
      rw [ite_neg' (by omega), ite_neg' (by omega)]
      dsimp only
      rw [show (-v).toNat = m by omega, hk, ← hlen]
      conv_lhs => rw [← beNat_beVal (b0 :: rest)]
      congr 1
      rw [hlen]; omega
    · -- positive (or zero)
      have htv : twosVal (b0 :: rest) = (beVal (b0 :: rest) : Int) := by
        simp only [twosVal]
        rw [ite_neg' (by rw [UInt8.le_iff_toNat_le]; simpa using hneg)]
      rw [htv] at hval
      generalize hn : beVal (b0 :: rest) = n at hval
      have hlt : n < 2 ^ (8 * L + 7) := by
        rw [← hn, hvd]
        have e2 : 2 ^ (8 * L + 7) = 128 * 256 ^ L := by rw [pow256, pow_add]; norm_num; ring
        nlinarith
      -- n is not zero, and n ≥ 2^(8L-1) when L ≥ 1
      have hlow : 0 < n ∧ (1 ≤ L → 2 ^ (8 * L - 1) ≤ n) := by
        have hpw : ∀ L', 1 ≤ L' → 2 ^ (8 * L' - 1) = 128 * 256 ^ (L' - 1) := by
          intro L' hL'
          rw [pow256, show 8 * L' - 1 = 7 + 8 * (L' - 1) by omega, pow_add]; norm_num
        by_cases hz : b0.toNat = 0
        · cases rest with
          | nil =>
            exfalso
            have : b0 = 0 := UInt8.toNat_inj.mp (by simpa using hz)
            subst this; simp [mpintMinimal] at hmin
          | cons b1 rest' =>
            have hs := hsecond b1 rest' rfl
            have h1 : 128 ≤ b1.toNat := by
              have := hmin
              simp only [mpintMinimal_cons2] at this
              rw [ite_pos' (UInt8.toNat_inj.mp (by simpa using hz))] at this
              simpa [UInt8.le_iff_toNat_le] using this
            have hL1 : 1 ≤ L := by simp at hL; omega
            rw [← hn, hvd, hz]
            refine ⟨by nlinarith [hs.1, Nat.one_le_two_pow (n := 8 * (L - 1))], fun _ => ?_⟩
            rw [hpw L hL1]
            have : 128 * 256 ^ (L - 1) ≤ b1.toNat * 256 ^ (L - 1) := Nat.mul_le_mul_right _ h1
            omega
        · rw [← hn, hvd]
          refine ⟨by positivity, fun hL1 => ?_⟩
          rw [hpw L hL1]
          have hPL : (256 : Nat) ^ L = 256 * 256 ^ (L - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hPL]
          have : 1 ≤ b0.toNat := by omega
          nlinarith
      obtain ⟨hn0, hnl⟩ := hlow
      have hk : (bitLen n + 8) / 8 = L + 1 := by
        have hb := bitLen_lt n
        have hb1 := bitLen_ge n hn0
        have c2 := pow_lt_of _ _ _ hb1 hlt
        rcases Nat.eq_zero_or_pos L with hL0 | hL0
        · subst hL0
          have : 1 ≤ bitLen n := by
            rcases Nat.eq_zero_or_pos (bitLen n) with h0 | h0
            · rw [h0] at hb; simp at hb; omega
            · exact h0
          omega
        · have c1 := pow_lt_of _ _ _ (hnl hL0) hb
          omega
      unfold mpintBytes
      rw [ite_neg' (by omega), ite_pos' (by omega)]
      dsimp only
      rw [show v.toNat = n by omega, hk, ← hlen, ← hn, beNat_beVal]

theorem pMpint_inv (s r : Bytes) (v : Int) (h : pMpint s = .ok (v, r)) :
    s = encMpint v ++ r ∧ (mpintBytes v).length < 2 ^ 32 := by
  simp only [pMpint, bind, StateT.bind] at h
  cases hs : pStr s with
  | error e => rw [hs] at h; cases h
  | ok dr =>
    obtain ⟨d, s1⟩ := dr
    rw [hs] at h
    simp only [Except.bind] at h
    obtain ⟨hsd, hlen⟩ := pStr_inv _ _ _ hs
    by_cases hm : mpintMinimal d = true
    · rw [ite_pos' hm] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := mpint_unique (twosVal d) d ⟨hm, rfl⟩
      show s = encStr (mpintBytes (twosVal d)) ++ s1 ∧ (mpintBytes (twosVal d)).length < 2 ^ 32
      rw [← this]
      exact ⟨hsd, hlen⟩
    · rw [ite_neg' hm] at h
      cases h

/-- mpint: the reader accepts exactly the writer's minimal form of a value. -/
theorem pMpint_iff (s r : Bytes) (v : Int) :
    pMpint s = .ok (v, r) ↔ s = encMpint v ++ r ∧ (mpintBytes v).length < 2 ^ 32 :=
  ⟨pMpint_inv s r v, fun ⟨h1, h2⟩ => h1 ▸ pMpint_enc v r h2⟩

end WireProps
end Ssh
