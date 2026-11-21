import Http1Properties.ServerWitness

/-! # A well-formed request has one meaning

Under strict recipient choices (`StrictServer`: CRLF line ends, a bare CR
rejected, strict request-line parsing, obs-fold rejected, Content-Length and
Transfer-Encoding together rejected, a repeated Content-Length rejected; the
choices RFC 9112 2.2, 3, 5.2, 6.1 and RFC 9110 8.6 leave open taken the strict
way), the octets of a request decode to one request and one remainder
(`recvRequest_unique`). Lenient choices are alternatives the RFC allows a
recipient (for instance "replace each received obs-fold with one or more SP
octets", RFC 9112 5.2), under which the same octets can have several readings
by design.
-/

namespace Http1Spec.Properties

open Http1Spec.Ref

theorem trailerLines_unique {ch : Choices} (h : StrictLines ch) {s : Bytes} {tl tl' : List Bytes}
    (h1 : ChunkedTrailerLines ch s tl) (h2 : ChunkedTrailerLines ch s tl') : tl = tl' := by
  obtain ⟨d, sect, rest, hf, hl⟩ := (ChunkedFacts.ctl_framed h).mp h1
  obtain ⟨d', sect', rest', hf', hl'⟩ := (ChunkedFacts.ctl_framed h).mp h2
  obtain ⟨_, ht⟩ := ChunkedFacts.framed_unique h hf hf'
  exact (ChunkedFacts.complete_unique h hl hl' ht).2.1

theorem readBody_length_inv {ch : Choices} {af : Bool} {conn : ConnEnd} {n : Nat}
    {s c : Bytes} {t : List Field} {a : Option Bytes} {tl : Nat}
    (h : ReadBody ch af conn (.length n) s c t a tl) :
    ∃ rest, s = c ++ rest ∧ c.length = n ∧ t = [] ∧ a = some rest := by
  cases h with
  | length hb => exact ⟨_, rfl, hb, rfl, rfl⟩

theorem readBody_chunked_inv {ch : Choices} {af : Bool} {conn : ConnEnd} {o : List TransferCoding}
    {s c : Bytes} {t : List Field} {r : Bytes} {tl : Nat}
    (h : ReadBody ch af conn (.chunked o) s c t (some r) tl) :
    ∃ cb, RecvChunked ch af s cb r tl ∧ c = cb.content ∧ t = cb.trailers := by
  cases h with
  | chunked hc => exact ⟨_, hc, rfl, rfl⟩

/-- A body framed by its kind is read one way: the same content and the same
remainder, and the same trailer fields except for a chunked body (whose
trailer fields `RecvRequest` reads from the trailer lines). -/
theorem readBody_unique {ch : Choices} (hS : StrictLines ch) {af : Bool} {conn : ConnEnd}
    {kind : BodyKind} {s c c' : Bytes} {t t' : List Field} {r r' : Bytes} {tl tl' : Nat}
    (h1 : ReadBody ch af conn kind s c t (some r) tl)
    (h2 : ReadBody ch af conn kind s c' t' (some r') tl') :
    c = c' ∧ r = r' ∧ ((∀ o, kind ≠ .chunked o) → t = t') := by
  cases kind with
  | length n =>
    obtain ⟨rest, hs, hc, ht, ha⟩ := readBody_length_inv h1
    obtain ⟨rest', hs', hc', ht', ha'⟩ := readBody_length_inv h2
    have hl : c.length = c'.length := by rw [hc, hc']
    obtain ⟨rfl, rfl⟩ := List.append_inj (hs.symm.trans hs') hl
    cases ha; cases ha'
    exact ⟨rfl, rfl, fun _ => ht.trans ht'.symm⟩
  | chunked o =>
    obtain ⟨cb, hc, rfl, rfl⟩ := readBody_chunked_inv h1
    obtain ⟨cb', hc', rfl, rfl⟩ := readBody_chunked_inv h2
    obtain ⟨h1, h2, _⟩ := ChunkedFacts.recvChunked_unique hS hc hc'
    exact ⟨h1, h2, fun h => absurd rfl (h o)⟩
  | none => cases h1; cases h2; exact ⟨rfl, rfl, fun _ => rfl⟩
  | tunnel => cases h1; cases h2; exact ⟨rfl, rfl, fun _ => rfl⟩
  | switched => cases h1; cases h2; exact ⟨rfl, rfl, fun _ => rfl⟩
  | untilClose tcs => cases h1
  | untilCloseOpaque => cases h1

/-- RFC 9112 2.2, 3, 5, 6, 7: under strict choices the octets of a request
decode to one request and one remainder, and the connection-close duty is the
same. -/
theorem recvRequest_unique {lim : Limits} {ch : Choices} (hS : StrictServer ch) {input : Bytes}
    {conn : ConnEnd} {req req' : Request} {rest rest' : Bytes} {mc mc' : Prop}
    (h : RecvRequest lim ch input conn req rest mc)
    (h' : RecvRequest lim ch input conn req' rest' mc') :
    req = req' ∧ rest = rest' ∧ (mc ↔ mc') := by
  obtain ⟨start, fls, ah, rl, kind, tlen, hsplit, hrl, ⟨kept, logical, hfs, _⟩, hm, htg, hv, hhi,
    _, _, _, _, _, hfr, hrb, hcod, _, htr, hmc⟩ := h
  obtain ⟨start', fls', ah', rl', kind', tlen', hsplit', hrl', ⟨kept', logical', hfs', _⟩, hm', htg',
    hv', hhi', _, _, _, _, _, hfr', hrb', hcod', _, htr', hmc'⟩ := h'
  have e1 := (headOf_complete_iff ch hS.lf true input start fls ah).mpr hsplit.1
  have e2 := (headOf_complete_iff ch hS.lf true input start' fls' ah').mpr hsplit'.1
  rw [e1] at e2
  injection e2 with hs hf ha
  subst hs hf ha
  have p1 := (recvRequestLine_iff ch hS.cr hS.lenient start rl).mp hrl
  have p2 := (recvRequestLine_iff ch hS.cr hS.lenient start rl').mp hrl'
  rw [p1] at p2
  injection p2 with hrl_eq
  subst hrl_eq
  rw [ServerOkFacts.foldAllowed_false hS] at hfs hfs' hrb hrb' htr htr'
  have f1 := ((parseFieldsStrict_iff ch hS.toStrictLines true fls kept logical _).mp hfs).2.2
  have f2 := ((parseFieldsStrict_iff ch hS.toStrictLines true fls kept' logical' _).mp hfs').2.2
  rw [f1] at f2
  injection f2 with hhd
  have k1 := (framingF_iff _ _ _).mp hfr
  have k2 := (framingF_iff _ _ _).mp hfr'
  rw [hhd] at k1
  rw [← k1] at k2
  injection k2 with hk
  subst hk
  obtain ⟨hc, hr, ht⟩ := readBody_unique hS.toStrictLines hrb hrb'
  have htrl : req.trailers = req'.trailers := by
    cases kind' with
    | chunked o =>
      obtain ⟨tl1, k1, l1, c1, p1, _⟩ := htr o rfl
      obtain ⟨tl2, k2, l2, c2, p2, _⟩ := htr' o rfl
      have := trailerLines_unique hS.toStrictLines c1 c2
      subst this
      have q1 := ((parseFieldsStrict_iff ch hS.toStrictLines false tl1 k1 l1 _).mp p1).2.2
      have q2 := ((parseFieldsStrict_iff ch hS.toStrictLines false tl1 k2 l2 _).mp p2).2.2
      rw [q1] at q2
      injection q2
    | _ => exact ht (fun _ h => by cases h)
  refine ⟨?_, hr, ?_⟩
  · obtain ⟨m, tg, v, hd, c, cods, ts, hi⟩ := req
    obtain ⟨m', tg', v', hd', c', cods', ts', hi'⟩ := req'
    simp only at hm hm' htg htg' hv hv' hhi hhi' hcod hcod' hhd hc htrl
    subst hm hm' htg htg' hv hv' hcod hcod' hhd hc htrl
    rw [hhi, hhi']
  · rw [hmc, hmc', hhd]

/-- The premise holds: strict server choices, and a request that decodes under
them (`get_recv`). -/
theorem recvRequest_unique_premise :
    StrictServer serverChoices ∧
      ∃ req rest mc, RecvRequest serverLimits serverChoices getInput .open req rest mc :=
  ⟨serverChoices_strict, _, _, _, get_recv⟩

end Http1Spec.Properties
