import Http1ProtoSpec

/-! RFC 9112 6.3 item 8 and 8: a decoder cannot silently abandon a response
delimited by closure. The earlier report contract confused that action with
completion when the transport subsequently closed cleanly. -/

namespace Http1Spec.Interface

set_option autoImplicit false

/-- The report contract before silent stops of close-delimited bodies were
excluded. It retains the old alternatives verbatim. -/
def ResponseReportOkOld (cfg : DecoderConfig) (method : Bytes) (requestFields : List Field)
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
        rep.stop = none ∧ ClientOk cfg method requestFields input conn .wait) ∨
      ((∃ c, ResponseContentPrefix cfg method input kind c ∧
          (ContentEvents c evs ∨ ∃ pre, ContentEvents c pre ∧ evs = pre ++ [.brokenBody .badChunked])) ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .incomplete) ∨
      (∃ c pre, headOnly kind = false ∧ ContentEvents c pre ∧
        ResponseContentPrefix cfg method input kind c ∧ evs = pre ++ [.unsafeTrailers] ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .discard) ∨
      (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg method input kind c ∧
        rep.stop = some .close ∧ ClientOk cfg method requestFields input conn .abort))
  | .rejectedResponse framing :: evs =>
    evs = [] ∧ rep.stop = some .close ∧
    (ClientOk cfg method requestFields input conn .discard ∨
      (framing = none ∧ ClientOk cfg method requestFields input conn .abort)) ∧
    ∀ x, framing = some x → ∃ sl fs ah, respHeadDecodes cfg.choices input sl fs ah ∧
      Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.error x)
  | _ :: _ => False

/-- Every fixed report was permitted by the earlier contract. -/
theorem responseReport_fixed_implies_old {cfg : DecoderConfig} {m input : Bytes}
    {fs : List Field} {conn : ConnEnd} {rep : Report}
    (h : ResponseReportOk cfg m fs input conn rep) :
    ResponseReportOkOld cfg m fs input conn rep := by
  cases he : rep.events with
  | nil => simpa [ResponseReportOkOld, ResponseReportOk, he] using h
  | cons ev evs =>
    cases ev <;> simp only [ResponseReportOk, ResponseReportOkOld, he] at h ⊢
    case responseHead r kind =>
      obtain ⟨hc, ht, hh, hb⟩ := h
      refine ⟨hc, ht, hh, ?_⟩
      rcases hb with hb | hb | ⟨hp, hs, hi, _⟩ | hb | ⟨c, he, hp, hs, ha, _⟩
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr (.inl ⟨hp, hs, hi⟩))
      · exact .inr (.inr (.inr (.inl hb)))
      · exact .inr (.inr (.inr (.inr ⟨c, he, hp, hs, ha⟩)))
    all_goals exact h

/-- A stopped close-delimited report on an open stream can only claim normal
completion. Silent give-up and silent incomplete alternatives cannot justify
it; a real transport error remains permitted after the stream ends. -/
theorem closeDelimited_stop_is_complete {cfg : DecoderConfig} {m input : Bytes}
    {fs : List Field} {r : Response} {kind : BodyKind} {evs : List Event}
    (hk : toClose kind = true)
    (he : ∀ pre, evs ≠ pre ++ [.unsafeTrailers])
    (h : ResponseReportOk cfg m fs input .open ⟨.responseHead r kind :: evs, some .close⟩) :
    ∃ c tr t, BodyEvents kind c tr evs ∧
      ClientOk cfg m fs input .open (.response { r with content := c, trailers := tr } t .close) := by
  obtain ⟨_, _, _, hb⟩ := h
  rcases hb with ⟨c, tr, a, hev, hs, t, hc⟩ | ⟨_, _, _, hs, _⟩ |
      ⟨_, _, _, hn⟩ | ⟨_, pre, _, _, _, hev, _⟩ | ⟨_, _, _, _, _, hn⟩
  · cases hs
    exact ⟨c, tr, t, hev, hc⟩
  · cases hs
  · exact False.elim (hn hk rfl)
  · exact False.elim (he pre hev)
  · rw [hk] at hn
    cases hn

#print axioms responseReport_fixed_implies_old
#print axioms closeDelimited_stop_is_complete

end Http1Spec.Interface
