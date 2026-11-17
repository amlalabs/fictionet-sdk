import Http1Satisfiable.HeadParse

/-!
# What every parse of a response head agrees on

The decoder reports a response head with its kind, and a complete or
incomplete response through the client's outcome on the same octets, which may
parse the head again (obs-fold replacement chooses the number of spaces; RFC
9112 5.2). Two facts the engine relies on hold for every such parse:

* `toClose_not_next`: a head framed to run to the close never has a next
  message after it (RFC 9112 6.3 items 4 and 8). The proof counts the codings
  of the Transfer-Encoding value, a count delivery cannot change.
* `headOnly_not_incomplete`: a head that frames no body is not an incomplete
  response (RFC 9112 6.3 items 1, 2 and 6; 8). The proof shows that every parse
  of a head has the same status code and the same field names.
-/

namespace Http1Spec

set_option autoImplicit false

/-! ## Counting list members -/

/-- A scanner over a list-valued field value: whether it is inside a quoted
string (`q = 1`) or just after a backslash in one (`q = 2`), whether the
current member has non-whitespace octets, and how many members ended so far. -/
structure Scan where
  q : Nat
  seen : Bool
  n : Nat
deriving DecidableEq

def scanStep (st : Scan) (x : Byte) : Scan :=
  match st.q with
  | 0 => if x = bComma then ⟨0, false, st.n + (if st.seen then 1 else 0)⟩
         else if x = bDQUOTE then ⟨1, true, st.n⟩
         else if isWsp x = true then st
         else ⟨0, true, st.n⟩
  | 1 => if x = bBackslash then ⟨2, st.seen, st.n⟩
         else if x = bDQUOTE then ⟨0, st.seen, st.n⟩
         else st
  | _ => ⟨1, st.seen, st.n⟩

def scanRun (st : Scan) (s : Bytes) : Scan := s.foldl scanStep st

def Scan.total (st : Scan) : Nat := st.n + (if st.seen then 1 else 0)

/-- The number of non-empty members of a comma-separated list, outside quoted
strings (RFC 9110 5.6.1, 5.6.4). -/
def listCount (s : Bytes) : Nat := (scanRun ⟨0, false, 0⟩ s).total

theorem scanRun_append (st : Scan) (a b : Bytes) : scanRun st (a ++ b) = scanRun (scanRun st a) b := by
  unfold scanRun; rw [List.foldl_append]

theorem scanRun_nil (st : Scan) : scanRun st [] = st := rfl

theorem scanRun_cons (st : Scan) (x : Byte) (s : Bytes) :
    scanRun st (x :: s) = scanRun (scanStep st x) s := rfl

theorem wsp_facts (x : Byte) (h : isWsp x = true) : x ≠ bComma ∧ x ≠ bDQUOTE ∧ x ≠ bBackslash := by
  revert h; revert x; decide

theorem tchar_facts (x : Byte) (h : isTchar x = true) :
    x ≠ bComma ∧ x ≠ bDQUOTE ∧ isWsp x = false := by
  revert h; revert x; decide

theorem qdtext_facts (x : Byte) (h : isQdtext x = true) : x ≠ bBackslash ∧ x ≠ bDQUOTE := by
  revert h; revert x; decide

theorem scanRun_wsp_out (seen : Bool) (n : Nat) (w : Bytes) (hw : w.all isWsp = true) :
    scanRun ⟨0, seen, n⟩ w = ⟨0, seen, n⟩ := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨h1, h2, _⟩ := wsp_facts x hw.1
    rw [scanRun_cons]
    have : scanStep ⟨0, seen, n⟩ x = ⟨0, seen, n⟩ := by
      simp [scanStep, h1, h2, hw.1]
    rw [this]; exact ih hw.2

theorem scanRun_wsp_in (seen : Bool) (n : Nat) (w : Bytes) (hw : w.all isWsp = true) :
    scanRun ⟨1, seen, n⟩ w = ⟨1, seen, n⟩ := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨_, h2, h3⟩ := wsp_facts x hw.1
    rw [scanRun_cons]
    have : scanStep ⟨1, seen, n⟩ x = ⟨1, seen, n⟩ := by
      simp [scanStep, h2, h3]
    rw [this]; exact ih hw.2

/-- Whitespace right after a comma changes nothing the scanner keeps. -/
theorem scanRun_comma_wsp (st : Scan) (w : Bytes) (hw : w.all isWsp = true) :
    scanRun (scanStep st bComma) w = scanStep st bComma := by
  obtain ⟨q, seen, n⟩ := st
  rcases q with _ | _ | q
  · have : scanStep ⟨0, seen, n⟩ bComma = ⟨0, false, n + (if seen then 1 else 0)⟩ := by
      simp [scanStep]
    rw [this]; exact scanRun_wsp_out _ _ w hw
  · have : scanStep ⟨1, seen, n⟩ bComma = ⟨1, seen, n⟩ := by
      simp [scanStep, show bComma ≠ bBackslash by decide, show bComma ≠ bDQUOTE by decide]
    rw [this]; exact scanRun_wsp_in _ _ w hw
  · have : scanStep ⟨q + 2, seen, n⟩ bComma = ⟨1, seen, n⟩ := rfl
    rw [this]; exact scanRun_wsp_in _ _ w hw

/-- The values of a field, separated by commas without whitespace (as in
`combinedValue`). -/
def joinC : List Bytes → Bytes
  | [] => []
  | [v] => v
  | v :: w :: ws => v ++ [bComma] ++ joinC (w :: ws)

theorem joinC_cons_append (a b : Bytes) (ws : List Bytes) :
    joinC ((a ++ [bComma] ++ b) :: ws) = a ++ [bComma] ++ joinC (b :: ws) := by
  cases ws <;> simp [joinC]

theorem foldl_joinC (v : Bytes) (vs : List Bytes) :
    vs.foldl (fun acc w => acc ++ [bComma] ++ w) v = joinC (v :: vs) := by
  induction vs generalizing v with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih, joinC_cons_append]
    cases ws <;> simp [joinC]

theorem combinedValue_joinC {fs : List Field} {n v : Bytes} (h : combinedValue fs n = some v) :
    v = joinC (valuesOf fs n) := by
  unfold combinedValue at h
  split at h
  · cases h
  · rename_i w ws hw
    cases h
    rw [hw, foldl_joinC]

theorem joinRel_ne_nil {vs : List Bytes} {c : Bytes} (h : JoinRel vs c) : vs ≠ [] := by
  cases h <;> simp

/-- Combining field lines with optional whitespace after the commas keeps the
scanner's result (RFC 9110 5.3). -/
theorem joinRel_scan {vs : List Bytes} {c : Bytes} (h : JoinRel vs c) :
    ∀ st, scanRun st c = scanRun st (joinC vs) := by
  induction h with
  | one v => intro st; rfl
  | @more v w c rest hw hr ih =>
    intro st
    cases rest with
    | nil => exact absurd rfl (joinRel_ne_nil hr)
    | cons r rs =>
      have hwa := Http1Spec.ows_all hw
      show scanRun st (v ++ [bComma] ++ w ++ c) = scanRun st (v ++ [bComma] ++ joinC (r :: rs))
      rw [scanRun_append, scanRun_append, scanRun_append, scanRun_append, scanRun_append]
      rw [show scanRun (scanRun st v) [bComma] = scanStep (scanRun st v) bComma from rfl]
      rw [scanRun_comma_wsp _ w hwa, ih]

theorem listCount_joinRel {vs : List Bytes} {c : Bytes} (h : JoinRel vs c) :
    listCount c = listCount (joinC vs) := by
  unfold listCount; rw [joinRel_scan h]

/-! ## The count of a Transfer-Encoding value -/

theorem scanRun_token (seen : Bool) (n : Nat) (s : Bytes) (h : token s) :
    scanRun ⟨0, seen, n⟩ s = ⟨0, true, n⟩ := by
  obtain ⟨hne, hall⟩ := token_all h
  clear h
  induction s generalizing seen with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨h1, h2, h3⟩ := tchar_facts x hall.1
    rw [scanRun_cons]
    have : scanStep ⟨0, seen, n⟩ x = ⟨0, true, n⟩ := by simp [scanStep, h1, h2, h3]
    rw [this]
    cases xs with
    | nil => rfl
    | cons y ys => exact ih true (by simp) hall.2

theorem scanRun_quotedBody (seen : Bool) (n : Nat) {body v : Bytes} (h : QuotedBody body v) :
    scanRun ⟨1, seen, n⟩ body = ⟨1, seen, n⟩ := by
  induction h with
  | nil => rfl
  | @qdtext x r v hx _ ih =>
    obtain ⟨h1, h2⟩ := qdtext_facts x hx
    rw [scanRun_cons]
    have : scanStep ⟨1, seen, n⟩ x = ⟨1, seen, n⟩ := by simp [scanStep, h1, h2]
    rw [this]; exact ih
  | @pair x r v _ _ ih =>
    rw [scanRun_cons, scanRun_cons]
    have : scanStep (scanStep ⟨1, seen, n⟩ bBackslash) x = ⟨1, seen, n⟩ := by
      simp [scanStep]
    rw [this]; exact ih

theorem scanRun_tokenOrQuoted (n : Nat) {raw v : Bytes} (h : TokenOrQuoted raw v) :
    scanRun ⟨0, true, n⟩ raw = ⟨0, true, n⟩ := by
  rcases h with ⟨ht, _⟩ | ⟨body, rfl, hb⟩
  · exact scanRun_token true n raw ht
  · have h1 : scanRun ⟨0, true, n⟩ [bDQUOTE] = ⟨1, true, n⟩ := by
      simp [scanRun, scanStep, show bDQUOTE ≠ bComma by decide]
    have h2 : scanRun ⟨1, true, n⟩ [bDQUOTE] = ⟨0, true, n⟩ := by
      simp [scanRun, scanStep, show bDQUOTE ≠ bBackslash by decide]
    rw [scanRun_append, scanRun_append, h1, scanRun_quotedBody true n hb, h2]

theorem scanRun_sym (n : Nat) (x : Byte) (h1 : x ≠ bComma) (h2 : x ≠ bDQUOTE)
    (h3 : isWsp x = false) : scanRun ⟨0, true, n⟩ [x] = ⟨0, true, n⟩ := by
  simp [scanRun, scanStep, h1, h2, h3]

theorem scanRun_params (n : Nat) {s : Bytes} {ps : List (Bytes × Bytes)}
    (h : TransferParams BWS s ps) : scanRun ⟨0, true, n⟩ s = ⟨0, true, n⟩ := by
  induction h with
  | nil => rfl
  | @cons w1 w2 x rest nv ps hw1 hw2 hx _ ih =>
    obtain ⟨nm, b1, b2, raw, v, rfl, hn, hb1, hb2, hraw, _⟩ := hx
    simp only [scanRun_append]
    rw [scanRun_wsp_out _ _ w1 (ows_all hw1), scanRun_sym n bSemi (by decide) (by decide) (by decide),
      scanRun_wsp_out _ _ w2 (ows_all hw2), scanRun_token true n nm hn,
      scanRun_wsp_out _ _ b1 (ows_all hb1), scanRun_sym n bEq (by decide) (by decide) (by decide),
      scanRun_wsp_out _ _ b2 (ows_all hb2), scanRun_tokenOrQuoted n hraw, ih]

theorem scanRun_coding (seen : Bool) (n : Nat) {x : Bytes} {tc : TransferCoding}
    (h : TransferCodingParse x tc) : scanRun ⟨0, seen, n⟩ x = ⟨0, true, n⟩ := by
  obtain ⟨rest, rfl, hn, hp⟩ := h
  rw [scanRun_append, scanRun_token seen n _ hn, scanRun_params n hp]

theorem scanRun_optElem (seen : Bool) (n : Nat) {x : Bytes} {e : Option Bytes}
    (h : OptElem transferCoding x e) :
    scanRun ⟨0, seen, n⟩ x = ⟨0, seen || e.isSome, n⟩ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, ⟨tc, htc⟩, rfl⟩
  · simp [scanRun_nil]
  · rw [scanRun_coding seen n htc]; simp

theorem tail_total {rest : Bytes} {es : List Bytes} (h : RecipientListTail transferCoding rest es) :
    ∀ seen n, (scanRun ⟨0, seen, n⟩ rest).total = n + (if seen then 1 else 0) + es.length := by
  induction h with
  | nil => intro seen n; cases seen <;> rfl
  | @cons w1 w2 x rest e es hw1 hw2 hx _ ih =>
    intro seen n
    simp only [scanRun_append]
    rw [scanRun_wsp_out _ _ w1 (ows_all hw1)]
    have hc : scanRun ⟨0, seen, n⟩ [bComma] = ⟨0, false, n + (if seen then 1 else 0)⟩ := by
      simp [scanRun, scanStep]
    rw [hc, scanRun_wsp_out _ _ w2 (ows_all hw2), scanRun_optElem _ _ hx, ih]
    cases e <;> simp <;> omega

/-- The codings of a Transfer-Encoding value are its non-empty members. -/
theorem each2_length {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (h : Each2 r as bs) : bs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem transferEncoding_length {s : Bytes} {tcs : List TransferCoding}
    (h : TransferEncodingValue s tcs) : tcs.length = listCount s := by
  obtain ⟨raws, ⟨x, rest, e, es', rfl, hx, ht, rfl⟩, he⟩ := h
  have hlen : tcs.length = (e.toList ++ es').length := by
    rw [each2_length he]
  rw [hlen]
  unfold listCount
  rw [scanRun_append, scanRun_optElem _ _ hx, tail_total ht]
  cases e <;> simp <;> omega

/-! ## A head framed to the close has no next message -/

theorem framing_untilClose_te {ch : Choices} {m : Bytes} {code : Nat} {fs : List Field}
    {tcs : List TransferCoding} (h : Framing ch ⟨false, m, code, fs⟩ (.ok (.untilClose tcs))) :
    ¬ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨ code = 304) ∧
    ¬ (m = str "CONNECT" ∧ isSuccessful code = true) ∧
    ((valuesOf fs nameTE = [] ∧ valuesOf fs nameCL = [] ∧ tcs = []) ∨
     (∃ tv, combinedValue fs nameTE = some tv ∧ TransferEncodingValue tv tcs ∧
       chunkedFinal tcs = false)) := by
  unfold Framing at h
  dsimp only at h
  by_cases h1 : (false = false ∧ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨
      code = 304))
  · rw [ite_eq_left h1] at h
    split at h
    · cases h
    · split at h <;> cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : (false = false ∧ m = str "CONNECT" ∧ isSuccessful code = true)
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      refine ⟨fun h' => h1 ⟨rfl, h'⟩, fun h' => h2 ⟨rfl, h'⟩, ?_⟩
      cases hte : combinedValue fs (str "Transfer-Encoding") with
      | some tv =>
        rw [hte] at h
        rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs', htev, h⟩⟩
        · cases h
        · split at h <;> cases h
        · refine .inr ⟨tv, rfl, ?_⟩
          split at h
          · cases h
          · rename_i hcf
            simp only [Bool.false_eq_true, ite_false] at h
            cases h
            exact ⟨htev, by simpa using hcf⟩
      | none =>
        rw [hte] at h
        obtain ⟨cl, hcl, hm⟩ := h
        cases cl with
        | invalid => cases hm
        | rejected => cases hm
        | value _ => cases hm
        | absent =>
          simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, BodyKind.untilClose.injEq] at hm
          refine .inl ⟨combinedValue_eq_none.mp hte, ?_, hm⟩
          unfold ContentLength at hcl
          split at hcl
          · rename_i hn; exact combinedValue_eq_none.mp hn
          · cases hcl with
            | inl h => cases h.2
            | inr h => rcases h.2 with ⟨_, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩ <;> cases h

theorem framing_none_item1 {ch : Choices} {m : Bytes} {code : Nat} {fs : List Field}
    (h : Framing ch ⟨false, m, code, fs⟩ (.ok .none)) :
    m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨ code = 304 := by
  unfold Framing at h
  dsimp only at h
  by_cases h1 : (false = false ∧ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨
      code = 304))
  · exact h1.2
  · rw [ite_eq_right h1] at h
    by_cases h2 : (false = false ∧ m = str "CONNECT" ∧ isSuccessful code = true)
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      exfalso
      cases hte : combinedValue fs (str "Transfer-Encoding") with
      | some tv =>
        rw [hte] at h
        rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs', _, h⟩⟩
        · cases h
        · split at h <;> cases h
        · split at h
          · cases h
          · split at h <;> cases h
      | none =>
        rw [hte] at h
        obtain ⟨cl, _, hm⟩ := h
        cases cl <;> simp at hm

theorem framing_chunked_te {ch : Choices} {m : Bytes} {code : Nat} {fs : List Field}
    {others : List TransferCoding} (h : Framing ch ⟨false, m, code, fs⟩ (.ok (.chunked others))) :
    ¬ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨ code = 304) ∧
    ¬ (m = str "CONNECT" ∧ isSuccessful code = true) ∧
    ∃ tv tcs, combinedValue fs nameTE = some tv ∧ TransferEncodingValue tv tcs ∧
      chunkedFinal tcs = true ∧ others = tcs.dropLast := by
  unfold Framing at h
  dsimp only at h
  by_cases h1 : (false = false ∧ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨
      code = 304))
  · rw [ite_eq_left h1] at h
    split at h
    · cases h
    · split at h <;> cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : (false = false ∧ m = str "CONNECT" ∧ isSuccessful code = true)
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      refine ⟨fun h' => h1 ⟨rfl, h'⟩, fun h' => h2 ⟨rfl, h'⟩, ?_⟩
      cases hte : combinedValue fs (str "Transfer-Encoding") with
      | some tv =>
        rw [hte] at h
        rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs', htev, h⟩⟩
        · cases h
        · split at h <;> cases h
        · split at h
          · rename_i hcf
            cases h
            exact ⟨tv, tcs', rfl, htev, hcf, rfl⟩
          · split at h <;> cases h
      | none =>
        rw [hte] at h
        obtain ⟨cl, _, hm⟩ := h
        cases cl <;> simp at hm

theorem readBody_some {ch : Choices} {fold : Bool} {conn : ConnEnd} {kind : BodyKind} {s c : Bytes}
    {t : List Field} {r : Bytes} {tl : Nat} (h : ReadBody ch fold conn kind s c t (some r) tl) :
    Interface.toClose kind = false := by
  cases h <;> rfl

theorem normalize_cl_nil {act : Prop} {fs norm : List Field} (h : NormalizeContentLength act fs norm) :
    valuesOf norm nameCL = [] ↔ valuesOf fs nameCL = [] := by
  rcases normalize_cl h with ⟨he, _⟩ | ⟨_, v, ⟨_, _, w, _, hw, _⟩, _, _, hv⟩
  · rw [he]
  · rw [hv]
    have : valuesOf fs nameCL ≠ [] := by
      intro hn
      rw [combinedValue_eq_none.mpr hn] at hw
      cases hw
    simp [this]

theorem te_listBased (other : Bytes → Bool) : listBasedKnown other nameTE = true := by
  unfold listBasedKnown
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

/-- The Transfer-Encoding lines a response is delivered with combine to the
same value as the received ones (RFC 9110 5.3). -/
theorem deliversResponse_te_join {cl : ClientFieldLimit} {defs : FieldDefs} {method : Bytes}
    {rf : List Field} {r d : Response} (h : DeliversResponse cl defs method rf r d)
    (hne : valuesOf r.headers nameTE ≠ []) :
    ∃ c, JoinRel (valuesOf r.headers nameTE) c ∧ JoinRel (valuesOf d.headers nameTE) c := by
  obtain ⟨_, _, _, _, ⟨norm, refreshed, hh, tt, hn, hr, ht, _, hfd⟩, _, _⟩ := h
  have hv : valuesOf hh nameTE = valuesOf r.headers nameTE := by
    rw [trim_framing ht te_framing, refresh_values hr te_not_date, normalize_other hn te_not_cl]
  obtain ⟨_, merged, _, _, hm, he, _⟩ := hfd
  have hskip : ((fun _ => false) nameTE || !(valuesOf merged nameTE).isEmpty) = false := by
    rw [valuesOf_merged hm te_headerOnly]; rfl
  have := ((he nameTE hskip).2 (by rw [hv]; exact hne)).1 (te_listBased _)
  rw [hv] at this
  exact this

open Interface in
/-- RFC 9112 6.3 items 4 and 8: a response framed to run to the close is not
followed by a next response, whatever parse the client's outcome uses. -/
theorem toClose_not_next {cfg : DecoderConfig} {method : Bytes} {rf : List Field}
    {input : Bytes} {conn : ConnEnd} {r : Response} {kind : BodyKind} {content : Bytes}
    {trailers : List Field} {t : Nat} {rest : Bytes}
    (hhead : ResponseHeadOk cfg method rf input r kind) (hk : Interface.toClose kind = true)
    (hresp : ClientOk cfg method rf input conn (.response { r with content, trailers } t (.next rest))) :
    False := by
  obtain ⟨sl, fs, ah, _, hfr, hdel1⟩ := hhead
  have hrecv : ∃ r', RecvResponse cfg.choices method input conn r' (.next rest) ∧
      DeliversResponse cfg.fieldLimit cfg.defs method rf r' { r with content, trailers } := by
    unfold ClientOk ClientAllowedUnder at hresp
    rcases hresp.2.2 with ⟨r', a', d, t', hr, hout, hd, _⟩ | h | h | h | h | h | h | h
    · simp only [ClientOutcome.response.injEq] at hout
      obtain ⟨rfl, rfl, rfl⟩ := hout
      exact ⟨r', hr, hd⟩
    · cases h.1
    · obtain ⟨_, _, _, _, _, _, h⟩ := h
      cases h
    · obtain ⟨_, _, _, _, h⟩ := h
      cases h
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := h
      cases h
    · cases h.2.2
    · cases h.2.2.2.2
    · cases h.2.2.2.2.2
  obtain ⟨r', hrecv, hdel2⟩ := hrecv
  obtain ⟨_, _, ah2, sl2, kind2, next, _, _, _, _, hst, _, hfr2, ⟨tlen, hrb⟩, hcod2, hafter⟩ := hrecv
  -- the codings, the status and the framing fields agree
  have hcod : respCodingsOf kind = respCodingsOf kind2 := by
    obtain ⟨_, _, _, _, _, _, hc1⟩ := hdel1
    obtain ⟨_, _, _, _, _, _, hc2⟩ := hdel2
    simp only at hc1 hc2
    rw [← hcod2, ← hc2, hc1]
  have hcode : sl2.code = sl.code := by
    obtain ⟨_, _, hs1, _⟩ := hdel1
    obtain ⟨_, _, hs2, _⟩ := hdel2
    simp only at hs1 hs2
    rw [← hst, ← hs2, hs1]
  rw [hcode] at hfr2
  obtain ⟨n1, hn1, hcl1, hte1, _⟩ := deliversResponse_fields hdel1
  obtain ⟨n2, hn2, hcl2, hte2, _⟩ := deliversResponse_fields hdel2
  simp only at hcl1 hte1 hcl2 hte2 hn1 hn2
  have hTE : valuesOf fs nameTE = [] ↔ valuesOf r'.headers nameTE = [] := by
    rw [← normalize_other hn1 te_not_cl, hte1, ← normalize_other hn2 te_not_cl, hte2]
  have hCL : valuesOf fs nameCL = [] ↔ valuesOf r'.headers nameCL = [] := by
    rw [← normalize_cl_nil hn1, ← hcl1, hcl2, normalize_cl_nil hn2]
  -- after a next message, the second parse frames a body with an end
  have hnext : ∃ r0, next = some r0 := by
    cases next with
    | some r0 => exact ⟨r0, rfl⟩
    | none =>
      split at hafter
      · cases hafter
      · cases kind2 <;> simp at hafter
  obtain ⟨r0, rfl⟩ := hnext
  have hk2 : Interface.toClose kind2 = false := readBody_some hrb
  have hnt : kind2 ≠ .tunnel ∧ kind2 ≠ .switched := by
    split at hafter
    · cases hafter
    · constructor <;> rintro rfl <;> simp at hafter
  cases kind with
  | untilCloseOpaque =>
    cases kind2 <;> simp [respCodingsOf, codingsOf, Interface.toClose] at hcod hk2
  | untilClose tcs =>
    obtain ⟨hi1, hi2, hparse1⟩ := framing_untilClose_te hfr
    cases kind2 with
    | none =>
      exact hi1 (framing_none_item1 hfr2)
    | length n =>
      obtain ⟨_, _, hte2', hcl2'⟩ := framing_length hfr2
      simp only at hte2' hcl2'
      rcases hparse1 with ⟨_, hc, _⟩ | ⟨tv, htv, _, _⟩
      · have : valuesOf r'.headers nameCL ≠ [] := by
          intro hn
          unfold ContentLength at hcl2'
          rw [combinedValue_eq_none.mpr hn] at hcl2'
          cases hcl2'
        exact this (hCL.mp hc)
      · have : valuesOf fs nameTE ≠ [] := by
          intro hn; rw [combinedValue_eq_none.mpr hn] at htv; cases htv
        exact this (hTE.mpr hte2')
    | chunked others =>
      obtain ⟨_, _, tv2, tcs2, htv2, htev2, hcf2, hoth⟩ := framing_chunked_te hfr2
      have hte2ne : valuesOf r'.headers nameTE ≠ [] := by
        intro hn; rw [combinedValue_eq_none.mpr hn] at htv2; cases htv2
      rcases hparse1 with ⟨hte0, _, _⟩ | ⟨tv1, htv1, htev1, _⟩
      · exact hte2ne (hTE.mp hte0)
      · have hte1ne : valuesOf fs nameTE ≠ [] := by
          intro hn; rw [combinedValue_eq_none.mpr hn] at htv1; cases htv1
        -- the codings agree up to the last
        simp [respCodingsOf, codingsOf] at hcod
        have hlen2 : tcs2.length = tcs.length + 1 := by
          rw [hcod, hoth]
          cases h2 : tcs2.getLast? with
          | none => unfold chunkedFinal at hcf2; rw [h2] at hcf2; cases hcf2
          | some x =>
            have hne : tcs2 ≠ [] := by intro h; rw [h] at h2; cases h2
            simp [List.length_dropLast]
            have := List.length_pos_iff.mpr hne
            omega
        have hc1 := transferEncoding_length htev1
        have hc2 := transferEncoding_length htev2
        rw [combinedValue_joinC htv1] at hc1
        rw [combinedValue_joinC htv2] at hc2
        -- delivery: both combine to the delivered lines
        obtain ⟨c1, hj1, hjd1⟩ := deliversResponse_te_join hdel1 hte1ne
        obtain ⟨c2, hj2, hjd2⟩ := deliversResponse_te_join hdel2 hte2ne
        simp only at hj1 hjd1 hjd2
        have e1 := listCount_joinRel hj1
        have e2 := listCount_joinRel hj2
        have ed1 := listCount_joinRel hjd1
        have ed2 := listCount_joinRel hjd2
        omega
    | untilClose _ => cases hk2
    | untilCloseOpaque => cases hk2
    | tunnel => exact hnt.1 rfl
    | switched => exact hnt.2 rfl
  | none => cases hk
  | tunnel => cases hk
  | switched => cases hk
  | chunked _ => cases hk
  | length _ => cases hk

/-! ## A head that frames no body is not an incomplete response -/

/-- RFC 9112 6.3 items 1 and 2: a tunnel or a switch comes only from the
request method and the status code. -/
theorem framing_special {ch : Choices} {m : Bytes} {code : Nat} {fs : List Field} {k : BodyKind}
    (h : Framing ch ⟨false, m, code, fs⟩ (.ok k)) (hk : k = .tunnel ∨ k = .switched) :
    (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨ code = 304) ∨
    (m = str "CONNECT" ∧ isSuccessful code = true) := by
  unfold Framing at h
  dsimp only at h
  by_cases h1 : (false = false ∧ (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨
      code = 304))
  · exact .inl h1.2
  · rw [ite_eq_right h1] at h
    by_cases h2 : (false = false ∧ m = str "CONNECT" ∧ isSuccessful code = true)
    · exact .inr h2.2
    · rw [ite_eq_right h2] at h
      exfalso
      rcases hk with rfl | rfl <;>
      · cases hte : combinedValue fs (str "Transfer-Encoding") with
        | some tv =>
          rw [hte] at h
          rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs', _, h⟩⟩
          · cases h
          · split at h <;> cases h
          · split at h
            · cases h
            · split at h <;> cases h
        | none =>
          rw [hte] at h
          obtain ⟨cl, _, hm⟩ := h
          cases cl <;> simp at hm

/-- A head framed with no body: by RFC 9112 6.3 items 1 and 2, or by a zero
Content-Length without Transfer-Encoding. -/
theorem framing_headOnly {ch : Choices} {m : Bytes} {code : Nat} {fs : List Field} {k : BodyKind}
    (h : Framing ch ⟨false, m, code, fs⟩ (.ok k)) (hk : Interface.headOnly k = true) :
    (m = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨ code = 304) ∨
    (m = str "CONNECT" ∧ isSuccessful code = true) ∨ valuesOf fs nameTE = [] := by
  cases k with
  | none => exact .inl (framing_none_item1 h)
  | tunnel => rcases framing_special h (.inl rfl) with h' | h' <;> simp_all
  | switched => rcases framing_special h (.inr rfl) with h' | h' <;> simp_all
  | length n => exact .inr (.inr (framing_length h).2.2.1)
  | chunked _ => cases hk
  | untilClose _ => cases hk
  | untilCloseOpaque => cases hk

/-- A decoded head that frames no body is a complete response. -/
theorem recvResponse_of_head {ch : Choices} {method input ah : Bytes} {conn : ConnEnd}
    {sl : StatusLine} {fs : List Field} {kind : BodyKind}
    (hdec : respHeadDecodes ch input sl fs ah)
    (hfr : Framing ch ⟨false, method, sl.code, fs⟩ (.ok kind)) (hk : Interface.headOnly kind = true) :
    ∃ r a, RecvResponse ch method input conn r a := by
  obtain ⟨start, fls, hs, hst, hfs⟩ := hdec
  have hrb : ReadBody ch true conn kind ah [] [] (some ah) 0 := by
    cases kind with
    | none => exact .none
    | tunnel => exact .tunnel
    | switched => exact .switched
    | length n =>
      cases n with
      | zero => exact .length (body := []) rfl
      | succ _ => cases hk
    | chunked _ => cases hk
    | untilClose _ => cases hk
    | untilCloseOpaque => cases hk
  let resp : Response := ⟨sl.version, sl.code, sl.reason, fs, [], respCodingsOf kind, []⟩
  by_cases hc : (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0)
  · exact ⟨resp, .close, start, fls, ah, sl, kind, some ah, hs, hst, hfs, rfl, rfl, rfl, hfr,
      ⟨0, hrb⟩, rfl, by simp [resp, hc]⟩
  · by_cases hkeep : (persists ch sl.version fs ∧
        ¬ (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0))
    · cases kind with
      | tunnel =>
        exact ⟨resp, .tunnel ah, start, fls, ah, sl, .tunnel, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]⟩
      | switched =>
        exact ⟨resp, .switched ah, start, fls, ah, sl, .switched, some ah, hs, hst, hfs, rfl, rfl,
          rfl, hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]⟩
      | none =>
        exact ⟨resp, .next ah, start, fls, ah, sl, .none, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc, hkeep]⟩
      | length n =>
        exact ⟨resp, .next ah, start, fls, ah, sl, .length n, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc, hkeep]⟩
      | chunked _ => cases hk
      | untilClose _ => cases hk
      | untilCloseOpaque => cases hk
    · cases kind with
      | tunnel =>
        exact ⟨resp, .tunnel ah, start, fls, ah, sl, .tunnel, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]⟩
      | switched =>
        exact ⟨resp, .switched ah, start, fls, ah, sl, .switched, some ah, hs, hst, hfs, rfl, rfl,
          rfl, hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]⟩
      | none =>
        exact ⟨resp, .close, start, fls, ah, sl, .none, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]; exact fun hp => hkeep ⟨hp, hc⟩⟩
      | length n =>
        exact ⟨resp, .close, start, fls, ah, sl, .length n, some ah, hs, hst, hfs, rfl, rfl, rfl,
          hfr, ⟨0, hrb⟩, rfl, by simp [resp, hc]; exact fun hp => hkeep ⟨hp, hc⟩⟩
      | chunked _ => cases hk
      | untilClose _ => cases hk
      | untilCloseOpaque => cases hk

open Interface in
/-- RFC 9112 6.3 items 1, 2 and 6; 8: a response whose head frames no body is
complete with its head, so it is never recorded as incomplete. -/
theorem headOnly_not_incomplete {cfg : DecoderConfig} {method : Bytes} {rf : List Field}
    {input : Bytes} {conn : ConnEnd} {r : Response} {kind : BodyKind}
    (hhead : ResponseHeadOk cfg method rf input r kind) (hk : Interface.headOnly kind = true)
    (hinc : ClientOk cfg method rf input conn .incomplete) : False := by
  obtain ⟨sl, fs, ah, hdec, hfr, _⟩ := hhead
  unfold ClientOk ClientAllowedUnder at hinc
  obtain ⟨_, _, hinc⟩ := hinc
  rcases hinc with ⟨_, _, _, _, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨sl', fs', ah', others, hdec', hfr', _, _⟩ | ⟨_, _, h⟩ | ⟨_, hnr, _, _, _⟩ |
      ⟨_, _, _, _, _, h⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · obtain ⟨hcode, hte⟩ := respHeadDecodes_agree hdec hdec'
    obtain ⟨hi1, hi2, tv, tcs, htv, _, _, _⟩ := framing_chunked_te hfr'
    rw [hcode] at hi1 hi2
    have hte' : valuesOf fs' nameTE ≠ [] := by
      intro hn; rw [combinedValue_eq_none.mpr hn] at htv; cases htv
    rcases framing_headOnly hfr hk with h | h | h
    · exact hi1 h
    · exact hi2 h
    · exact hte' (hte.mp h)
  · cases h
  · exact hnr (recvResponse_of_head hdec hfr hk)
  · cases h

end Http1Spec
