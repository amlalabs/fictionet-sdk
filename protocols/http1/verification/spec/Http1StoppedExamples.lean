import Http1ProtoSpec
import Http1ReportClosure

/-! RFC 9112 9.3 and 9.5: a server that has decided to answer and close need not
read on. A report that stops and closes is judged on the octets the decoder had
read (`Interface.ReadTo`), not on octets that arrive after them.

The example: a server whose header section limit is 8 octets reads a
request-line and 9 octets of a header section, reports `headerTooLarge` and
closes (RFC 9110 5.4). The unread octets that follow hold a field line with
whitespace before the colon (RFC 9112 5.1, exactly 400). Judged on all the
octets, a 431 is no longer allowed; judged on the octets read, it is. -/

namespace Http1Spec.Interface

set_option autoImplicit false

/-- A report that is right for all of `input` meets the `request` obligation of
`CodecObligations`: the obligation as it was before `ReadTo` implies it. -/
theorem request_of_whole (cfg : DecoderConfig) (input : Bytes) (conn : ConnEnd)
    (rep : Report) (h : RequestReportOk cfg input conn rep) :
    ∃ seen conn', ReadTo input conn rep seen conn' ∧ RequestReportOk cfg seen conn' rep :=
  ⟨input, conn, .inl ⟨rfl, rfl⟩, h⟩

namespace Stopped

/-! ## Lines are fixed by the octets

`lineEnd_shape`, `takeWhile_crlf`, `takeWhile_lf`, `noLF_pos`, `line_unique` and
`lines_unique` are copies of the lemmas of the same names in the engine package
(`Http1Satisfiable/HeadParse.lean`), which this package cannot import. -/

theorem lineEnd_shape {ch : Choices} {l t : Bytes} (h : LineEnd ch l t) :
    t = CRLF ∨ (t = [bLF] ∧ l.getLast? ≠ some bCR) := by
  rcases h with h | ⟨_, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

theorem takeWhile_crlf (x : Bytes) : (CRLF ++ x).takeWhile (· != bLF) = [bCR] := by
  show List.takeWhile _ (bCR :: bLF :: x) = [bCR]
  rw [List.takeWhile_cons, ite_eq_left (by decide), List.takeWhile_cons, ite_eq_right (by decide)]

theorem takeWhile_lf (x : Bytes) : ([bLF] ++ x).takeWhile (· != bLF) = [] := by
  show List.takeWhile _ (bLF :: x) = []
  rw [List.takeWhile_cons, ite_eq_right (by decide)]

theorem noLF_pos {a : Bytes} (ha : bLF ∉ a) : ∀ c ∈ a, (c != bLF) = true :=
  fun _ hc => bne_iff_ne.mpr (fun he => ha (he ▸ hc))

theorem line_unique {ch : Choices} {a t x a' t' x' : Bytes} (ha : bLF ∉ a) (ha' : bLF ∉ a')
    (ht : LineEnd ch a t) (ht' : LineEnd ch a' t') (h : a ++ t ++ x = a' ++ t' ++ x') :
    a = a' ∧ t = t' ∧ x = x' := by
  have key := congrArg (List.takeWhile (· != bLF)) h
  simp only [List.append_assoc] at key
  rw [List.takeWhile_append_of_pos (noLF_pos ha), List.takeWhile_append_of_pos (noLF_pos ha')] at key
  rcases lineEnd_shape ht with rfl | ⟨rfl, hl⟩ <;> rcases lineEnd_shape ht' with rfl | ⟨rfl, hl'⟩
  · rw [takeWhile_crlf, takeWhile_crlf] at key
    have := List.append_cancel_right key
    subst this
    exact ⟨rfl, rfl, by simpa using h⟩
  · rw [takeWhile_crlf, takeWhile_lf, List.append_nil] at key
    subst key
    simp at hl'
  · rw [takeWhile_lf, takeWhile_crlf, List.append_nil] at key
    subst key
    simp at hl
  · rw [takeWhile_lf, takeWhile_lf, List.append_nil, List.append_nil] at key
    subst key
    exact ⟨rfl, rfl, by simpa using h⟩

/-- The field lines up to the empty line are fixed by the octets. -/
theorem lines_unique {ch : Choices} {ls ls' endT endT' R R' : Bytes} {fls fls' : List Bytes}
    (hl : Lines ch ls fls) (hl' : Lines ch ls' fls') (he : LineEnd ch [] endT)
    (he' : LineEnd ch [] endT') (h : ls ++ endT ++ R = ls' ++ endT' ++ R') : fls = fls' ∧ R = R' := by
  induction hl generalizing ls' fls' with
  | nil =>
    cases hl' with
    | nil =>
      simp only [List.nil_append] at h
      exact ⟨rfl, (line_unique (a := []) (a' := []) (by simp) (by simp) he he' (by simpa using h)).2.2⟩
    | @cons l' t' rest' ls'' hn' hf' ht' _ =>
      have h2 : [] ++ endT ++ R = l' ++ t' ++ (rest' ++ endT' ++ R') := by
        simpa [List.append_assoc] using h
      exact absurd (line_unique (by simp) hf' he ht' h2).1.symm hn'
  | @cons l t rest ls hn hf ht _ ih =>
    cases hl' with
    | nil =>
      have h2 : l ++ t ++ (rest ++ endT ++ R) = [] ++ endT' ++ R' := by
        simpa [List.append_assoc] using h
      exact absurd (line_unique hf (by simp) ht he' h2).1 hn
    | @cons l' t' rest' ls'' hn' hf' ht' hl'' =>
      have h2 : l ++ t ++ (rest ++ endT ++ R) = l' ++ t' ++ (rest' ++ endT' ++ R') := by
        simpa [List.append_assoc] using h
      obtain ⟨rfl, _, h3⟩ := line_unique hf hf' ht ht' h2
      obtain ⟨rfl, hR⟩ := ih hl'' h3
      exact ⟨rfl, hR⟩

/-- Octets that begin with a non-empty start-line, hold these field lines and
then an empty line are split that way by every reading (RFC 9112 2.1, 2.2). -/
theorem head_fixed {ch : Choices} {start startT ls endT X st rest : Bytes} {fls fls' : List Bytes}
    (hst : start ≠ []) (hlf : bLF ∉ start) (hT : LineEnd ch start startT) (hl : Lines ch ls fls)
    (he : LineEnd ch [] endT)
    (h : HeadSplitAny ch true (start ++ startT ++ (ls ++ endT ++ X)) st fls' rest) :
    st = start ∧ fls' = fls ∧ rest = X := by
  obtain ⟨es, _, stT', ls', endT', hs, _, _, hes, _, hlf', hT', hl', he'⟩ := h
  have h2 : start ++ startT ++ (ls ++ endT ++ X) =
      concat es ++ st ++ stT' ++ (ls' ++ endT' ++ rest) := by
    simpa [List.append_assoc] using hs
  cases es with
  | nil =>
    simp only [concat, List.foldr_nil, List.nil_append] at h2
    obtain ⟨rfl, _, h3⟩ := line_unique hlf hlf' hT hT' h2
    obtain ⟨rfl, rfl⟩ := lines_unique hl hl' he he' h3
    exact ⟨rfl, rfl, rfl⟩
  | cons e es =>
    have h3 : start ++ startT ++ (ls ++ endT ++ X) =
        [] ++ e ++ (concat es ++ st ++ stT' ++ (ls' ++ endT' ++ rest)) := by
      simpa [concat, List.append_assoc] using h2
    exact absurd (line_unique hlf (by simp) hT (hes e List.mem_cons_self) h3).1 hst

/-- A complete header section holds the start-line's terminator and the empty
line's, so at least two LF (RFC 9112 2.1). -/
theorem headSplitAny_two_lf {ch : Choices} {srv : Bool} {s st rest : Bytes} {fls : List Bytes}
    (h : HeadSplitAny ch srv s st fls rest) : 2 ≤ s.count bLF := by
  obtain ⟨es, _, stT, ls, endT, hs, _, _, _, _, _, hT, _, he⟩ := h
  have c1 : List.count bLF CRLF = 1 := by decide
  have c2 : List.count bLF [bLF] = 1 := by decide
  rw [hs]
  rcases lineEnd_shape hT with rfl | ⟨rfl, _⟩ <;> rcases lineEnd_shape he with rfl | ⟨rfl, _⟩ <;>
    simp only [List.count_append, c1, c2] <;> omega

/-! ## Whitespace before a colon -/

/-- Some whitespace octet is directly followed by a colon. -/
def wsColon : Bytes → Bool
  | x :: y :: r => (isWsp x && y == bColon) || wsColon (y :: r)
  | _ => false

theorem wsColon_of (a : Bytes) (x : Byte) (tail : Bytes) (hx : isWsp x = true) :
    wsColon (a ++ x :: bColon :: tail) = true := by
  induction a with
  | nil => simp [wsColon, hx]
  | cons y ys ih =>
    cases ys with
    | nil => exact Bool.or_eq_true_iff.mpr (.inr ih)
    | cons z zs => exact Bool.or_eq_true_iff.mpr (.inr ih)

theorem rep_oneOf_all (p : Byte → Bool) : ∀ (n : Nat) (w : Bytes), rep n (oneOf p) w →
    w.length = n ∧ ∀ x ∈ w, p x = true
  | 0, w, h => by
    have hw : w = [] := h
    subst hw
    exact ⟨rfl, by simp⟩
  | n + 1, w, h => by
    obtain ⟨a, b, rfl, ⟨x, rfl, hx⟩, hb⟩ := h
    obtain ⟨hlen, hall⟩ := rep_oneOf_all p n b hb
    refine ⟨by simp [hlen], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hall y hy

/-- RWS ends in a whitespace octet (RFC 9110 5.6.3). -/
theorem rws_last {w : Bytes} (h : RWS w) : ∃ w' x, w = w' ++ [x] ∧ isWsp x = true := by
  obtain ⟨n, hn, hr⟩ := h
  obtain ⟨hlen, hall⟩ := rep_oneOf_all isWsp n w hr
  have hne : w ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  exact ⟨w.dropLast, w.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hall _ (List.getLast_mem hne)⟩

/-- A line with a token, whitespace and then a colon (RFC 9112 5.1) has a
whitespace octet directly before a colon. -/
theorem wsColon_of_line {line n w tail : Bytes} (h : line = n ++ w ++ [bColon] ++ tail)
    (hw : RWS w) : wsColon line = true := by
  obtain ⟨w', x, rfl, hx⟩ := rws_last hw
  have e : line = (n ++ w') ++ x :: bColon :: tail := by simp [h]
  rw [e]
  exact wsColon_of _ x tail hx

/-! ## The example -/

/-- The limits: a header section of at most 8 octets. -/
def lim : Limits := ⟨8000, 8, 64, 65536, 8192⟩

/-- The strict server profile with a header section limit of 8 octets. -/
def cfg : DecoderConfig :=
  { limits := lim, choices := strictChoices, understood := fun _ => true,
    defs := { listBased := fun _ => false
              mergeable := fun _ => false
              merge := fun _ _ _ _ => False }, knownStatus := fun _ => true,
    fieldLimit := { maxFieldLine := 8192, ignorable := fun _ => false } }

def startLine : Bytes := str "GET / HTTP/1.1"
def hostLine : Bytes := str "Host: abc"
def badLine : Bytes := str "A : b"

/-- The octets read: a request-line and 9 octets of the header section. -/
def P : Bytes := str "GET / HTTP/1.1\r\nHost: abc"

/-- The octets not read: the end of the Host line, a field line with
whitespace before the colon, and the end of the header section. -/
def more : Bytes := str "\r\nA : b\r\n\r\n"

/-- The method of the request-line read. -/
def m : Bytes := str "GET"

/-- The report of a decoder that stopped at a header section over its limit. -/
def stoppedReport : Report := ⟨[.rejectedHead .headerTooLarge m], some .close⟩

theorem words : RecvRequestWords strictChoices startLine m (str "/") http11 :=
  ⟨token_of _ (by decide) (by decide), by decide, ⟨by decide, by decide⟩,
    .inl ⟨by decide, startLine, ⟨by decide, rfl⟩, by decide⟩⟩

theorem method_read : MethodRead strictChoices P m :=
  .inl ⟨[], startLine, CRLF, hostLine, str "/", http11, rfl, Nat.zero_le _, by simp,
    by decide, by decide, .inl rfl, words⟩

/-- `P` holds one LF, so its header section has not ended. -/
theorem no_head {st rest : Bytes} {fls : List Bytes} :
    ¬ HeadSplitAny strictChoices true P st fls rest := by
  intro h
  have h2 := headSplitAny_two_lf h
  have h1 : P.count bLF = 1 := rfl
  omega

/-- RFC 9110 5.4: 9 octets of header section are over the limit of 8. -/
theorem too_large : headerTooLargeAt lim strictChoices P :=
  .inl ⟨headFieldBytes strictChoices P, .inr ⟨fun ⟨_, _, _, h⟩ => no_head h, rfl⟩, by decide⟩

theorem host_lines : Lines strictChoices (hostLine ++ CRLF ++ []) [hostLine] :=
  .cons (by decide) (by decide) (.inl rfl) .nil

/-- One way the octets read can go on: the header section ends after the Host
line. -/
theorem ok_head : HeadSplit strictChoices true (P ++ str "\r\n\r\n") startLine [hostLine] [] :=
  ⟨⟨[], 0, CRLF, hostLine ++ CRLF ++ [], CRLF, rfl, rfl, Nat.zero_le _, by simp,
    fun h => absurd h (by decide), by decide, .inl rfl, host_lines, .inl rfl⟩, by decide⟩

theorem ok_split {st rest : Bytes} {fls : List Bytes}
    (h : HeadSplitAny strictChoices true (P ++ str "\r\n\r\n") st fls rest) :
    st = startLine ∧ fls = [hostLine] ∧ rest = [] := by
  have e : P ++ str "\r\n\r\n" = startLine ++ CRLF ++ ((hostLine ++ CRLF ++ []) ++ CRLF ++ []) :=
    rfl
  rw [e] at h
  exact head_fixed (by decide) (by decide) (.inl rfl) host_lines (.inl rfl) h

/-- Whitespace before a colon is not yet unavoidable on the octets read. -/
theorem not_ws : ¬ Inevitably strictChoices P (hasWsBeforeColon strictChoices) := by
  rintro ⟨_, hall⟩
  obtain ⟨st, fls, rest, hsp, raw, hmem, norm, hn, n, w, tail, heq, _, hw⟩ :=
    hall (str "\r\n\r\n") ⟨_, _, _, ok_head.1⟩
  obtain ⟨_, rfl, _⟩ := ok_split hsp.1
  have hraw : raw = hostLine := by simpa using hmem
  subst hraw
  have hn' : bCR ∉ hostLine ∧ norm = hostLine := hn
  have hc := wsColon_of_line (hn'.2 ▸ heq) hw
  exact absurd hc (by decide)

/-- No obs-fold is unavoidable on the octets read, and they hold no trailer
section. -/
theorem not_fold : ¬ obsFoldErrorAt strictChoices P := by
  rintro ⟨_, ⟨_, hall⟩ | ⟨_, _, _, _, ⟨_, _, hsp, _⟩, _⟩⟩
  · obtain ⟨st, fls, rest, norms, hsp, he2, pre, a, c, post, hn, _, _⟩ :=
      hall (str "\r\n\r\n") ⟨_, _, _, ok_head.1⟩
    obtain ⟨_, rfl, _⟩ := ok_split hsp.1
    cases he2 with
    | cons _ h2 =>
      cases h2
      have hlen := congrArg List.length hn
      simp at hlen
      omega
  · exact no_head hsp.1

/-- No error with an exact status applies to the octets read. -/
theorem no_exact (conn : ConnEnd) (e : RequestError)
    (he : RequestErrorAt lim strictChoices cfg.understood P conn e)
    (hx : ErrorExactStatus e ≠ none) : False := by
  cases e with
  | wsBeforeColon => exact not_ws he
  | obsFold => exact not_fold he
  | host =>
    obtain ⟨_, _, _, ⟨_, _, hsp, _⟩, _⟩ := he
    exact no_head hsp.1
  | targetTooLong =>
    have h := he.2 (str "\r\n\r\n") startLine [hostLine] [] m (str "/") http11 ok_head words
    exact absurd h (by decide)
  | framing f =>
    obtain ⟨_, _, _, ⟨_, _, hsp, _⟩, _⟩ := he
    exact no_head hsp.1
  | _ => exact hx rfl

/-- On the octets read, the report is what RFC 9110 5.4 asks for. -/
theorem stopped_ok : RequestReportOk cfg P .open stoppedReport := by
  refine ⟨method_read, rfl, rfl, fun s hs => ?_⟩
  exact .inr (.inl ⟨.headerTooLarge, too_large, .inr rfl, .inr rfl,
    .inl (fun ⟨e, he, hx⟩ => no_exact _ e he hx), hs, trivial⟩)

/-- With the unread octets, the header section ends after a field line with
whitespace before the colon. -/
theorem bad_head (ext : Bytes) :
    HeadSplit strictChoices true (P ++ more ++ ext) startLine [hostLine, badLine] ext :=
  ⟨⟨[], 0, CRLF, hostLine ++ CRLF ++ (badLine ++ CRLF ++ []), CRLF, rfl, rfl, Nat.zero_le _,
    by simp, fun h => absurd h (by decide), by decide, .inl rfl,
    .cons (by decide) (by decide) (.inl rfl) (.cons (by decide) (by decide) (.inl rfl) .nil),
    .inl rfl⟩, by decide⟩

/-- RFC 9112 5.1: whitespace before a colon applies once the unread octets
follow. -/
theorem ws_applies : Inevitably strictChoices (P ++ more) (hasWsBeforeColon strictChoices) :=
  ⟨⟨[], _, _, _, (bad_head []).1⟩, fun ext _ =>
    ⟨startLine, [hostLine, badLine], ext, bad_head ext, badLine, by simp, badLine,
      ⟨by decide, rfl⟩, str "A", str " ", str " b", by decide, token_of _ (by decide) (by decide),
      repMin1_oneOf _ _ (by decide) (by decide)⟩⟩

/-- The old obligation rejects the same report once unread octets follow that hold a
field line with whitespace before the colon (RFC 9112 5.1). -/
theorem old_request_rejects_stopped : ¬ RequestReportOk cfg (P ++ more) .open stoppedReport := by
  rintro ⟨_, _, _, hall⟩
  have h431 : ServerOk cfg (P ++ more) .open (.reject 431 none) :=
    hall 431 (by decide : isClientError 431 = true)
  have hws : RequestErrorAt lim strictChoices cfg.understood (P ++ more) .open .wsBeforeColon :=
    ws_applies
  rcases h431 with ⟨_, _, _, _, _, _, _, hout, _⟩ | ⟨e, _, _, _, hex, hans⟩ | ⟨hnm, _⟩ |
    ⟨hout, _⟩ | ⟨hc, _⟩ | ⟨_, _, _, hout⟩ | ⟨_, hout, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hout, _⟩
  · cases hout
  · rcases hex with hno | hx
    · exact hno ⟨.wsBeforeColon, hws, by decide⟩
    · have hs : ErrorStatusOk e 431 := hans.1
      cases e with
      | framing f => cases f <;> first | exact hx rfl | simp [ErrorStatusOk] at hs
      | _ => first | exact hx rfl | simp [ErrorStatusOk] at hs
  · exact hnm ⟨.wsBeforeColon, hws, rfl⟩
  · cases hout
  · exact hc rfl
  · cases hout
  · cases hout
  · cases hout

/-- The fixed obligation accepts it. -/
theorem fixed_request_accepts_stopped :
    ∃ seen conn', ReadTo (P ++ more) .open stoppedReport seen conn' ∧
      RequestReportOk cfg seen conn' stoppedReport :=
  ⟨P, .open, .inr ⟨rfl, rfl, more, by decide, rfl⟩, stopped_ok⟩

end Stopped

/-! ## A client that gives up on a response head

RFC 9112 9.5: "A client, server, or proxy MAY close the transport connection at
any time." RFC 9110 5.4 lets a client discard or truncate field lines "larger
than the client wishes to process" only when that changes neither framing nor
semantics, so it gives the client no bound on a response head. Before the fix a
client decoder had no report for giving up: on an unfinished head the only
report allowed was to wait, whatever the size of the head.

The example: the strict client profile reads a status-line and 4 octets of a
header section, `HTTP/1.1 200 OK\r\nA: b`. -/

/-- A report that is right for all of `input` meets the `response` obligation of
`CodecObligations`: the obligation as it was before `ReadTo` implies it.
The voluntary give-up extension preserved earlier reports in
`GaveUp.giveUp_of_old`; the subsequent closure correction excludes silent
stops inside close-delimited bodies (`Http1ReportClosure`). -/
theorem response_of_whole (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
    (input : Bytes) (conn : ConnEnd) (rep : Report)
    (h : ResponseReportOk cfg method requestFields input conn rep) :
    ∃ seen conn', ReadTo input conn rep seen conn' ∧
      ResponseReportOk cfg method requestFields seen conn' rep :=
  ⟨input, conn, .inl ⟨rfl, rfl⟩, h⟩

namespace GaveUp

/-- `ResponseReportOk` in its earlier form, before a client could give up on a
response: no alternative of `responseHead` or `rejectedResponse` maps to
`ClientOutcome.abort`. -/
def OldResponseReportOk (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
    (input : Bytes) (conn : ConnEnd) (rep : Report) : Prop :=
  match rep.events with
  | [] =>
    (rep.stop = none ∧ ClientOk cfg method requestFields input conn .wait) ∨
    (conn ≠ .open ∧ rep.stop = some .close ∧
      ClientOk cfg method requestFields input conn .incomplete)
  | .responseHead r kind :: evs =>
    r.content = [] ∧ r.trailers = [] ∧ ResponseHeadOk cfg method requestFields input r kind ∧
    ((∃ content trailers a, BodyEvents kind content trailers evs ∧ rep.stop = some a ∧
        ∃ t, ClientOk cfg method requestFields input conn
          (.response { r with content, trailers } t a)) ∨
      (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg method input kind c ∧
        rep.stop = none ∧
        ClientOk cfg method requestFields input conn .wait) ∨
      ((∃ c, ResponseContentPrefix cfg method input kind c ∧
          (ContentEvents c evs ∨ ∃ pre, ContentEvents c pre ∧ evs = pre ++ [.brokenBody .badChunked])) ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .incomplete) ∨
      -- RFC 9110 5.5: trailer fields with unsafe controls; close and discard
      (∃ c pre, headOnly kind = false ∧ ContentEvents c pre ∧
        ResponseContentPrefix cfg method input kind c ∧ evs = pre ++ [.unsafeTrailers] ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .discard))
  | .rejectedResponse framing :: evs =>
    evs = [] ∧ rep.stop = some .close ∧
    ClientOk cfg method requestFields input conn .discard ∧
    ∀ x, framing = some x → ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error x)
  | _ :: _ => False

/-- Adding voluntary give-up preserved earlier reports. The subsequent
closure correction is stated separately in `Http1ReportClosure`. -/
theorem giveUp_of_old {cfg : DecoderConfig} {method : Bytes} {requestFields : List Field}
    {input : Bytes} {conn : ConnEnd} {rep : Report}
    (h : OldResponseReportOk cfg method requestFields input conn rep) :
    ResponseReportOkOld cfg method requestFields input conn rep := by
  unfold OldResponseReportOk at h
  unfold ResponseReportOkOld
  generalize rep.events = E at h ⊢
  cases E with
  | nil => exact h
  | cons ev evs =>
    cases ev with
    | responseHead r kind =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    | rejectedResponse f =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨h1, h2, .inl h3, h4⟩
    | _ => exact h

/-- The strict choices as a client makes them: a user agent replaces each
obs-fold with SP (RFC 9112 5.2) and reads no request-line. -/
def choices : Choices :=
  { strictChoices with obsFold := .replaceWithSP, emptyLinesBeforeRequest := 0 }

/-- The strict client profile. -/
def cfg : DecoderConfig :=
  { limits := bigLimits, choices := choices, understood := fun _ => true,
    defs := { listBased := fun _ => false
              mergeable := fun _ => false
              merge := fun _ _ _ _ => False }, knownStatus := fun _ => true,
    fieldLimit := { maxFieldLine := 8192, ignorable := fun _ => false } }

/-- The method of the request the response answers. -/
def method : Bytes := str "GET"

/-- The octets read: a status-line and 4 octets of the header section. -/
def P : Bytes := str "HTTP/1.1 200 OK\r\nA: b"

/-- `P` holds one LF, so its header section has not ended. -/
theorem no_head {srv : Bool} {st rest : Bytes} {fls : List Bytes} :
    ¬ HeadSplitAny choices srv P st fls rest := by
  intro h
  have h2 := Stopped.headSplitAny_two_lf h
  have h1 : P.count bLF = 1 := rfl
  omega

/-- No response head decodes from `P`. -/
theorem no_decode {sl : StatusLine} {fs : List Field} {ah : Bytes} :
    ¬ respHeadDecodes choices P sl fs ah := by
  rintro ⟨_, _, hsp, _⟩
  exact no_head hsp.1

/-- No complete response is at the start of `P`. -/
theorem no_response {conn : ConnEnd} {r : Response} {a : After} :
    ¬ RecvResponse choices method P conn r a := by
  rintro ⟨_, _, _, _, _, _, hsp, _⟩
  exact no_head hsp.1

/-- On an unfinished head there is nothing to discard. -/
theorem no_discard : ¬ ClientOk cfg method [] P .open .discard := by
  rintro ⟨_, _, h⟩
  rcases h with ⟨_, _, _, _, _, ho, _⟩ | ⟨ho, _⟩ | ⟨_, _, _, _, hd, _⟩ | ⟨_, _, hr, _⟩ |
    ⟨_, _, _, _, _, _, _, ho⟩ | ⟨hc, _⟩ | ⟨_, _, _, _, ho⟩ | ⟨_, _, _, _, _, ho⟩
  · cases ho
  · cases ho
  · exact no_decode hd
  · exact no_response hr
  · cases ho
  · obtain ⟨_, _, _, hsp⟩ := hc
    exact no_head hsp
  · cases ho
  · cases ho

/-- RFC 9112 9.5: the client may close on the octets read. No framing error and
no failed chunked decoding is known, and the connection is open. -/
theorem may_abort : ClientOk cfg method [] P .open .abort :=
  ⟨rfl, rfl, .inr (.inl ⟨rfl, fun ⟨_, _, _, _, hd, _⟩ => no_decode hd,
    fun ⟨_, _, _, _, hd, _⟩ => no_decode hd, .inl rfl⟩)⟩

/-- Before the fix: on an unfinished response head, with the connection open, the only
report the obligation allowed was to wait, whatever the size of the head. -/
theorem old_response_must_wait (rep : Report)
    (h : OldResponseReportOk cfg method [] P .open rep) : rep.events = [] ∧ rep.stop = none := by
  unfold OldResponseReportOk at h
  generalize rep.events = E at h ⊢
  cases E with
  | nil =>
    rcases h with ⟨hs, _⟩ | ⟨hc, _⟩
    · exact ⟨rfl, hs⟩
    · exact absurd rfl hc
  | cons ev evs =>
    cases ev with
    | responseHead r kind =>
      obtain ⟨_, _, ⟨_, _, _, hd, _⟩, _⟩ := h
      exact absurd hd no_decode
    | rejectedResponse f =>
      obtain ⟨_, _, hd, _⟩ := h
      exact absurd hd no_discard
    | _ => exact h.elim

/-- After the fix the client may give up on it (RFC 9112 9.5). -/
theorem fixed_response_may_abort :
    ResponseReportOk cfg method [] P .open ⟨[.rejectedResponse none], some .close⟩ :=
  ⟨rfl, rfl, .inr ⟨rfl, may_abort⟩, fun _ hx => nomatch hx⟩

end GaveUp

#print axioms request_of_whole
#print axioms Stopped.stopped_ok
#print axioms Stopped.old_request_rejects_stopped
#print axioms Stopped.fixed_request_accepts_stopped
#print axioms response_of_whole
#print axioms GaveUp.giveUp_of_old
#print axioms GaveUp.old_response_must_wait
#print axioms GaveUp.fixed_response_may_abort

end Http1Spec.Interface
