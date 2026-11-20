import Http1Reference.Config
import Http1Reference.WalkFacts
import Http1ContentCuts
import Http1Reference.ServerOk
import Http1Reference.ClientOk
import Http1Reference.EncoderRequestOk
import Http1Reference.EncoderResponseOk

/-!
# The reference codec meets every codec obligation

`ref_codec`: for the strict profile (`RefConfig`), `refDec` and `refEnc` meet all
fourteen fields of `Http1Spec.Interface.CodecObligations`, for every input the
fields quantify over. One theorem a field, named after it.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

variable {cfg : DecoderConfig} {server : Bool}

/-! ## The configuration fields -/

theorem ref_understandsChunked (h : RefConfig cfg server) : server = true →
    ∀ tc, isChunked tc = true → tc.params = [] → cfg.understood tc = true :=
  h.chunked

theorem ref_ignoresEmptyLine (h : RefConfig cfg server) :
    server = true → cfg.choices.emptyLinesBeforeRequest ≥ 1 := by
  intro hs
  have := h.empties
  rw [hs] at this
  simp [this]

/-- A request is never followed by a tunnel or another protocol: it ends with the next
request, or the server closes. -/
theorem requestOpen_stop_cases (cfg : DecoderConfig) (p : Bytes) (a : After)
    (h : (requestOpen cfg p).stop = some a) : a = .close ∨ ∃ rest, a = .next rest := by
  have body : ∀ head kind ah, (requestBody cfg head kind ah).stop = some a →
      a = .close ∨ ∃ rest, a = .next rest := by
    intro head kind ah hb
    unfold requestBody at hb
    repeat' split at hb
    all_goals simp only [Option.some.injEq, reduceCtorEq] at hb
    all_goals first
      | exact .inl hb.symm
      | exact .inr ⟨_, hb.symm⟩
  unfold requestOpen at h
  simp only at h
  repeat' split at h
  all_goals first
    | exact body _ _ _ h
    | (simp only [Option.some.injEq, reduceCtorEq] at h <;> first
        | exact .inl h.symm
        | exact .inr ⟨_, h.symm⟩)

/-- A valid request-target is written with at least one octet. -/
theorem target_render_pos {t : Target} (h : t.Valid) : 1 ≤ t.render.length := by
  cases t with
  | origin p q =>
    obtain ⟨⟨n, hn, hr⟩, _⟩ := h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, b, rfl, ⟨x, y, rfl, hx, _⟩, _⟩ := hr
      cases hx
      simp [Target.render, bSlash]
  | absolute u => simp only [Target.render, AbsUri.render, List.length_append, List.length_cons, List.length_nil]; omega
  | authority hh pp => simp only [Target.render, List.length_append, List.length_cons, List.length_nil]; omega
  | asterisk => simp [Target.render]

theorem ref_requestLines (h : RefConfig cfg server) :
    server = true → ∀ rl : RequestLine, rl.Valid → rl.render.length ≤ 8000 →
      rl.target.render.length ≤ cfg.limits.maxTarget ∧ rl.method.length ≤ cfg.limits.maxMethod := by
  intro hs rl hv hl
  obtain ⟨hT, hM⟩ := h.requestLines hs
  obtain ⟨hm, ht, _, _⟩ := hv
  have hm1 : 1 ≤ rl.method.length := by
    have := ((token_iff rl.method).mp hm).1
    cases hmm : rl.method with
    | nil => exact absurd hmm this
    | cons _ _ => simp
  have ht1 : 1 ≤ rl.target.render.length := target_render_pos ht
  have hlen : rl.render.length = rl.method.length + rl.target.render.length + 10 := by
    simp only [RequestLine.render, List.length_append, version_render, List.length_cons,
      List.length_nil]
    omega
  omega

theorem ref_clientObsFold (h : RefConfig cfg server) :
    server = false → cfg.choices.obsFold = .replaceWithSP := by
  intro hs
  have := h.fold
  rw [hs] at this
  simpa using this

theorem ref_clientNoRequestLines (h : RefConfig cfg server) :
    server = false → cfg.choices.emptyLinesBeforeRequest = 0 := by
  intro hs
  have := h.empties
  rw [hs] at this
  simpa using this

/-! ## The decoder fields -/

/-- The profile as the server decoder's proofs take it. -/
theorem RefConfig.serverConfig (h : RefConfig cfg true) : ServerConfig cfg :=
  { strict :=
      { lf := h.lf, cr := h.cr, ws := h.ws, nul := h.nul, ctl := h.ctl, lenient := h.lenient
        fold := by simpa using h.fold
        clte := h.clte, repeated := h.repeated
        empties := by simpa using h.empties }
    chunked := h.chunked rfl
    target := by have := (h.requestLines rfl).1; omega }

/-- The profile as the client decoder's proofs take it. -/
theorem RefConfig.strictClient (h : RefConfig cfg false) : StrictClient cfg.choices :=
  { lf := h.lf, cr := h.cr, ws := h.ws, nul := h.nul, ctl := h.ctl, lenient := h.lenient
    fold := by simpa using h.fold
    clte := h.clte, repeated := h.repeated, invalidTe := h.invalidTe
    noRequestLines := by simpa using h.empties }

/-- A walk only adds events when more octets come, if the verdict it walks does. -/
theorem walk_grows (open_ end_ : Bytes → Report)
    (g1 : ∀ p more, (open_ p).stop = none →
      EventsGrow (open_ p).events (open_ (p ++ more)).events)
    (g2 : ∀ p, (open_ p).stop = none → EventsGrow (open_ p).events (end_ p).events)
    (input more : Bytes) (conn : ConnEnd)
    (h : (walk open_ end_ .open [] input).stop = none) :
    EventsGrow (walk open_ end_ .open [] input).events
      (walk open_ end_ conn [] (input ++ more)).events := by
  obtain ⟨hno, hw⟩ := walk_open_none open_ end_ input h
  rw [hw]
  rcases walk_spec open_ end_ conn [] (input ++ more) with
    ⟨pre, post, a, hr, hb, _, hw2⟩ | ⟨hq, hw2⟩
  · rw [hw2]
    simp only [List.nil_append] at hb ⊢
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append pre post)
        (hr ▸ List.prefix_append input more) with hpp | hpp
    · have := hno pre hpp
      rw [hb] at this
      cases this
    · obtain ⟨t, rfl⟩ := hpp
      exact g1 input t (hno input (List.prefix_refl _))
  · rw [hw2]
    simp only [List.nil_append] at hq ⊢
    have hn := hno input (List.prefix_refl _)
    split
    · exact g1 input more hn
    · exact EventsGrow.trans (g1 input more hn) (g2 _ (hq _ (List.prefix_refl _)))

theorem ref_streams (cfg : DecoderConfig) :
    ∀ side input more conn, (refDec.read cfg side input .open).stop = none →
      EventsGrow (refDec.read cfg side input .open).events
        (refDec.read cfg side (input ++ more) conn).events := by
  intro side input more conn h
  cases side with
  | request =>
    exact walk_grows _ _ (requestOpen_grows cfg) (requestEnd_grows cfg) input more conn h
  | response method fs =>
    exact walk_grows (responseOpen cfg method) (responseEnd cfg method) (responseOpen_grows cfg method)
      (fun p _ => EventsGrow.refl (responseOpen cfg method p).events) input more conn h

theorem ref_request (h : RefConfig cfg server) : server = true →
    ∀ input conn, ∃ seen conn',
      ReadTo input conn (refDec.read cfg .request input conn) seen conn' ∧
        RequestReportOk cfg seen conn' (refDec.read cfg .request input conn) := by
  intro hs input conn
  subst hs
  have hc := h.serverConfig
  show ∃ seen conn', ReadTo input conn (walk (requestOpen cfg) (requestEnd cfg) conn [] input)
    seen conn' ∧ RequestReportOk cfg seen conn'
      (walk (requestOpen cfg) (requestEnd cfg) conn [] input)
  rcases walk_spec (requestOpen cfg) (requestEnd cfg) conn [] input with
    ⟨pre, post, a, hr, hb, hfirst, hw⟩ | ⟨hq, hw⟩
  · simp only [List.nil_append] at hb hfirst hw
    rw [hw]
    have hok := requestOpen_ok cfg hc pre
    rcases requestOpen_stop_cases cfg pre a hb with rfl | ⟨rest, rfl⟩
    · rw [hb] at hok
      obtain ⟨seen, hpre, heq, hall⟩ := hok
      have hseen : seen = pre := by
        apply Classical.byContradiction
        intro hne
        have := hfirst seen hpre hne
        rw [heq, hb] at this
        cases this
      subst hseen
      have hrep : (⟨(requestOpen cfg seen).events, some (afterAppend post .close)⟩ : Report) =
          requestOpen cfg seen := by
        cases hx : requestOpen cfg seen with
        | mk ev st => rw [hx] at hb; cases hb; rfl
      rw [hrep]
      cases post with
      | nil => exact ⟨seen, conn, .inl ⟨by simpa using hr.symm, rfl⟩, hall conn⟩
      | cons x xs =>
        exact ⟨seen, .open, .inr ⟨hb, rfl, x :: xs, by simp, hr⟩, hall .open⟩
    · have happ := requestOpen_next_append cfg pre post rest hb
      have hok2 := requestOpen_ok cfg hc (pre ++ post)
      rw [happ] at hok2
      exact ⟨input, conn, .inl ⟨rfl, rfl⟩, hr ▸ hok2 conn⟩
  · simp only [List.nil_append] at hq hw
    rw [hw]
    have hn := hq input (List.prefix_refl _)
    refine ⟨input, conn, .inl ⟨rfl, rfl⟩, ?_⟩
    split
    · rename_i hco
      have hok := requestOpen_ok cfg hc input
      rw [hn] at hok
      rw [hco]
      exact hok
    · rename_i hco
      exact requestEnd_ok cfg hc input conn hco hn

theorem ref_response (h : RefConfig cfg server) : server = false →
    ∀ method requestFields input conn, ∃ seen conn',
      ReadTo input conn (refDec.read cfg (.response method requestFields) input conn) seen conn' ∧
        ResponseReportOk cfg method requestFields seen conn'
          (refDec.read cfg (.response method requestFields) input conn) := by
  intro hs method requestFields input conn
  subst hs
  have hc := h.strictClient
  show ∃ seen conn',
    ReadTo input conn (walk (responseOpen cfg method) (responseEnd cfg method) conn [] input)
      seen conn' ∧ ResponseReportOk cfg method requestFields seen conn'
        (walk (responseOpen cfg method) (responseEnd cfg method) conn [] input)
  rcases walk_spec (responseOpen cfg method) (responseEnd cfg method) conn [] input with
    ⟨pre, post, a, hr, hb, hfirst, hw⟩ | ⟨hq, hw⟩
  · simp only [List.nil_append] at hb hfirst hw
    rw [hw]
    by_cases ha : a = .close
    · subst ha
      have hok := responseOpen_ok_readTo cfg hc method requestFields pre
      rw [hb] at hok
      have hrep : (⟨(responseOpen cfg method pre).events, some (afterAppend post .close)⟩ :
          Report) = responseOpen cfg method pre := by
        cases hx : responseOpen cfg method pre with
        | mk ev st => rw [hx] at hb; cases hb; rfl
      rw [hrep]
      rcases hok with hall | ⟨seen, more, hne, hsplit, hseen⟩
      · cases post with
        | nil => exact ⟨pre, conn, .inl ⟨by simpa using hr.symm, rfl⟩, hall conn⟩
        | cons x xs =>
          exact ⟨pre, .open, .inr ⟨hb, rfl, x :: xs, by simp, hr⟩, hall .open⟩
      · refine ⟨seen, .open, .inr ⟨hb, rfl, more ++ post, ?_, ?_⟩, hseen⟩
        · intro hnil
          exact hne (List.append_eq_nil_iff.mp hnil).1
        · rw [hr, hsplit, List.append_assoc]
    · have happ := responseOpen_stop_append cfg method pre post a hb ha
      have hok2 := responseOpen_ok_readTo cfg hc method requestFields (pre ++ post)
      rw [happ] at hok2
      refine ⟨input, conn, .inl ⟨rfl, rfl⟩, ?_⟩
      rw [hr]
      cases a with
      | close => exact absurd rfl ha
      | next r => exact hok2 conn
      | tunnel r => exact hok2 conn
      | switched r => exact hok2 conn
  · simp only [List.nil_append] at hq hw
    rw [hw]
    have hn := hq input (List.prefix_refl _)
    refine ⟨input, conn, .inl ⟨rfl, rfl⟩, ?_⟩
    split
    · rename_i hco
      have hok := responseOpen_ok_readTo cfg hc method requestFields input
      rw [hn] at hok
      rw [hco]
      exact hok
    · rename_i hco
      exact responseEnd_ok cfg hc method requestFields input conn hco hn

/-! ## All fourteen -/

/-- The reference codec meets the codec obligations, for a server and for a
client of the strict profile. -/
theorem ref_codec (cfg : DecoderConfig) (server : Bool) (h : RefConfig cfg server) :
    CodecObligations refDec cfg server refEnc where
  understandsChunked := ref_understandsChunked h
  ignoresEmptyLine := ref_ignoresEmptyLine h
  requestLines := ref_requestLines h
  clientObsFold := ref_clientObsFold h
  clientNoRequestLines := ref_clientNoRequestLines h
  streams := ref_streams cfg
  request := ref_request h
  response := ref_response h
  requestHeadOnly := ref_requestHeadOnly
  responseHeadOnly := ref_responseHeadOnly
  requestSound := ref_requestSound
  responseSound := ref_responseSound
  requestComplete := ref_requestComplete
  responseComplete := ref_responseComplete

end Http1Spec.Ref
