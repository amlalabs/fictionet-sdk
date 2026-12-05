module
public import Http1Engine.Lemmas.LengthBody.ReceiveClient
public import Http1Engine.Lemmas.LengthBody.OwnWork
public import Http1DecoderBody
@[expose] public section

/-! # One reading step (`receive`), as the length-body reading sees it

`receive_step`: from a good state, a `receive` keeps the state good, queues
`es`, opens a message only as `Opens` says (a head declaring `n` octets puts
the engine in `Reads m n 0` or stops it at once as `Stops` allows), and a
message being read goes on as `ReadStepOut` says (no timeout: `receive`
runs only when the engine had no work of its own). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-! ## The decoder at the end of the stream: no head -/

/-- A request head cut short by the end of the stream is never a whole head. -/
theorem request_head_cut (bytes : Slice U8) (lines : fictionet_proto_http1.http1.lines.Scanner)
    (rows : Slice fictionet_proto_http1.http1.lines.Row)
    (config : fictionet_proto_http1.http1.head.Config)
    (read : fictionet_proto_http1.http1.head.RequestHead)
    {v : fictionet_proto_http1.http1.head.Verdict} {r : Slice fictionet_proto_http1.http1.lines.Row}
    {h : fictionet_proto_http1.http1.head.RequestHead}
    (e : fictionet_proto_http1.http1.head.request_head bytes lines rows config .Cut read =
      ok (v, r, h)) :
    v ≠ .Head := by
  unfold fictionet_proto_http1.http1.head.request_head at e
  ok_simp e
  obtain ⟨started, -, base, -, i, -, first, -, line, -, read1, -, b, rfl, e⟩ := e
  simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok, Prod.exists, uncurry_apply_pair,
    ok_eq_ok, exists_eq_left'] at e
  obtain ⟨sec, rows1, -, o, -, e⟩ := e
  split at e
  · ok_simp e
    obtain ⟨b2, rfl, e⟩ := e
    simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    simp
  · simp only [ok_eq_ok, Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    simp

/-- The events `end` reports: none, the end of a body, or a refused head. -/
theorem end_event {HEAD LINES : Usize} (d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    {st : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    (h : fictionet_proto_http1.http1.decoder.Decoder.end d = ok (st, d')) :
    st.event = none ∨ st.event = some .EndBody ∨
      ∃ e, st.event = some (.RejectedHead e) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.end at h
  ok_simp h
  obtain ⟨d1, o1, h1, h⟩ := h
  have k : o1.event = none ∨ o1.event = some .EndBody ∨
      ∃ e, o1.event = some (.RejectedHead e) := by
    split at h1
    · split at h1
      · ok_simp h1
        obtain ⟨sl, -, h1⟩ := h1
        unfold fictionet_proto_http1.http1.decoder.Decoder.request_done at h1
        ok_simp h1
        obtain ⟨ext, rfl, rh, a, verdict, ⟨bytes, -, sr, back, -, v, a6, b2, hv, hq⟩, h1⟩ := h1
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl, rfl⟩ := hq
        have hnv := request_head_cut _ _ _ _ _ hv
        split at h1
        · exact absurd rfl hnv
        · simp only [fictionet_proto_http1.http1.decoder.Decoder.stop, ok_eq_ok,
            Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simp
        · simp only [ok_eq_ok, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simp
      · ok_simp h1; obtain ⟨rfl, rfl⟩ := h1; simp
    all_goals first
      | (simp only [ok_eq_ok, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; simp)
      | (simp only [fictionet_proto_http1.http1.decoder.Decoder.finish,
          fictionet_proto_http1.http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at h1
         obtain ⟨rfl, rfl⟩ := h1; simp)
  split at h <;> (ok_simp h; obtain ⟨rfl, rfl⟩ := h; simpa using k)

/-! ## Events -/

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Not a request head. -/
def NoReq (e : Event B) : Prop := ∀ k, e ≠ Event.RequestHead k

theorem noreq_of_benign {e : Event B} (h : Benign e) : NoReq e := by
  intro k hk; subst hk; simp [Benign] at h

theorem noreq_of_nohead {e : Event B} (h : ∀ m, ¬ HeadOf m e) : NoReq e := by
  intro k hk; subst hk; exact h k (by simp [HeadOf])

theorem as_other_of_benign {e : Event B} (h : Benign e) (m : U64) : Other m e := by
  refine ⟨fun h' => ?_, fun ⟨o, ho⟩ => ?_, fun ⟨t, ht⟩ => ?_, fun hi => ?_⟩
  · cases e <;> simp_all [Benign, HeadOf]
  · subst ho; simp [Benign] at h
  · subst ht; simp [Benign] at h
  · rw [IncompleteOf] at hi; subst hi; simp [Benign] at h

/-- The events a call queued are determined by the two queues. -/
theorem as_pushed_unique {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {es1 es2 : List T} (h1 : Pushed q q' es1) (h2 : Pushed q q' es2) : es1 = es2 := by
  have hl : es1.length = es2.length := by have := h1.len; have := h2.len; omega
  apply List.ext_getElem hl
  intro j hj1 hj2
  have a1 := h1.slots j hj1
  have a2 := h2.slots j hj2
  rw [a1] at a2
  simpa using a2

/-! ## A tunnel queues no request head -/

theorem client_tunnel_noreq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (status : U16) :
    Ok (rules.Http1.client_tunnel aR aM cB hH kK cC s status) (ClQs NoReq s) := by
  unfold rules.Http1.client_tunnel
  intro s' h
  ok_simp h
  obtain ⟨number, -, r, -, s1, h1, s2, h2, h⟩ := h
  have q0 : Still s { s with rules := r } := by still_rfl
  have q1 := q0.trans (drop_oldest_quiet aR aM cB hH kK cC _ s1 h1)
  obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ s2 h2
  have n2 : ClQs NoReq { s1 with read := Read.Paused } s2 := by
    rcases hc with ⟨c, -⟩ | ⟨c, -⟩
    · refine ⟨cl_calm_fr c, _, c.user, ?_⟩
      simp only [List.mem_singleton]
      rintro e rfl k hk
      cases hk
    · exact ⟨cl_calm_fr c, _, c.user, by simp⟩
  obtain ⟨q3, -, -⟩ := hand_over_quiet aR aM cB hH kK cC _ _ s' h
  exact (q1.1.clqs.mono fun e he => noreq_of_benign he).trans
    ((ClQs.same (cl_fr_refl _) rfl).trans (n2.trans (q3.clqs.mono fun e he => noreq_of_benign he)))

/-- `response_head` on a response framed as a tunnel queues no request head. -/
theorem response_head_tunnel (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hk : s.decoder.response.kind = .Tunnel) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) (ClQs NoReq s) := by
  unfold rules.Http1.response_head
  intro s' h
  ok_simp h
  obtain ⟨head, hhead, o, -, h⟩ := h
  simp only [fictionet_proto_http1.http1.decoder.Decoder.response_head, ok_eq_ok] at hhead
  subst hhead
  split at h
  · ok_simp h; subst h; exact ClQs.refl _ _
  · ok_simp h
    obtain ⟨modern, -, faulty, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨b, -, h⟩ := h
      split at h
      · exact (cl_client_upgrade_spec aR aM cB hH kK cC s s' h).2.mono
          fun e he => noreq_of_benign he
      · exact (cl_client_invalid_upgrade_spec aR aM cB hH kK cC s s' h).2.mono
          fun e he => noreq_of_benign he
    · ok_simp h
      obtain ⟨b, hb, h⟩ := h
      split at h
      · exact (cl_client_interim_spec aR aM cB hH kK cC s _ _ _ _ _ s' h).2.mono
          fun e he => noreq_of_nohead he
      · ok_simp h
        obtain ⟨bk, b1, hbk, h⟩ := h
        rw [hk] at hbk
        simp only [ok_eq_ok, Prod.mk.injEq] at hbk
        obtain ⟨rfl, rfl⟩ := hbk
        simp only [↓reduceIte] at h
        exact client_tunnel_noreq aR aM cB hH kK cC s _ s' h

/-! ## Small calls -/

/-- `readable` says yes only with six free places in the application queue. -/
theorem readable_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.readable aR aM cB hH kK cC s) fun b =>
      b = true → s.user.len.val + 6 ≤ USER.val := by
  unfold rules.Http1.readable rules.Http1.read_room
  intro b h
  ok_simp h
  obtain ⟨b0, h0, h⟩ := h
  have hb0 : b0 = true → s.user.len.val + 6 ≤ USER.val := by
    split at h0
    · ok_simp h0; subst h0; simp
    · ok_simp h0
      obtain ⟨i, -, ends, -, events, hev, h0⟩ := h0
      have hev' : 6 ≤ events.val := by
        split at hev
        · rename_i hgt
          ok_simp hev; subst hev
          have := (UScalar.lt_equiv _ _).mp hgt
          simp [rules.HEAD_EVENTS] at this; omega
        · ok_simp hev; subst hev; simp [rules.HEAD_EVENTS]
      intro hb
      have := room_spec aR aM cB hH kK cC s _ _ b0 h0 hb
      omega
  split at h
  · intro _; exact hb0 ‹_›
  · ok_simp h; subst h; simp

theorem http1_request_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.request aR aM cB hH kK cC s = ok s.decoder.request := rfl

theorem http1_response_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.response aR aM cB hH kK cC s = ok s.decoder.response := rfl

theorem release_segment_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Bool) :
    Ok (rules.Http1.release_segment aR aM cB hH kK cC s w) fun r =>
      r.2 = s ∨
        r.2 = { s with segment := none, carry := none, reading.again := false } := by
  unfold rules.Http1.release_segment
  intro r h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h <;> (ok_simp h; subst h; simp)

theorem discard_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.discard aR aM cB hH kK cC s) fun s' =>
      s'.carry = none ∧ s'.user = s.user := by
  unfold rules.Http1.discard rules.Http1.active
  intro s' h
  ok_simp h
  obtain ⟨o, -, h⟩ := h
  subst h
  exact ⟨rfl, rfl⟩

theorem good_of_carry {s : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : s.carry = none) :
    Good s :=
  ⟨fun h' => absurd h h', fun _ => h⟩

/-! ## Stopping lists -/

/-- Events that are other or ends of `m`: none an end, or a first end. -/
theorem split_end (m : U64) :
    ∀ (l : List (Event B)), (∀ e ∈ l, Other m e ∨ EndOf m e) →
      (∀ e ∈ l, Other m e) ∨ ∃ a t b, l = a ++ Event.EndMessage m t :: b ∧
        (∀ e ∈ a, Other m e) ∧ ∀ e ∈ b, Other m e ∨ IncompleteOf m e ∨ EndOf m e
  | [], _ => Or.inl (by simp)
  | x :: l, h => by
    rcases h x (by simp) with hx | ⟨t, rfl⟩
    · rcases split_end m l (fun e he => h e (by simp [he])) with hl | ⟨a, t, b, rfl, ha, hb⟩
      · exact Or.inl (by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hx
          · exact hl e he)
      · refine Or.inr ⟨x :: a, t, b, rfl, ?_, hb⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hx
        · exact ha e he
    · refine Or.inr ⟨[], t, l, rfl, by simp, ?_⟩
      intro e he
      rcases h e (by simp [he]) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)

/-- After an empty message's head: its end at most, among other events. -/
theorem stops_of_ends {m : U64} {n : Nat} (l : List (Event B)) (hn : n = 0)
    (h : ∀ e ∈ l, Other m e ∨ EndOf m e) : Stops m n 0 False False l := by
  rcases split_end m l h with hl | ⟨a, t, b, rfl, ha, hb⟩
  · exact Or.inl ⟨id, id, hl⟩
  · exact Or.inr (Or.inr ⟨hn.symm, id, a, t, b, rfl, ha, hb⟩)

/-! ## What a step keeps: a good state, and heads that open as `Opens` says -/

/-- Every head of `m` declaring `len` octets opens `m` as `Opens` says. -/
def OpensAll (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) : Prop :=
  ∀ m (len : U64),
    ((Event.RequestHead m ∈ es ∧ s'.decoder.request.kind = .Length len) ∨
     (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ s'.decoder.response.kind = .Length len)) →
    Opens m len.val s' es

/-- From the queue `u`: a good state, and heads that open as `Opens` says. -/
def Go (u : fictionet_core.queue.Queue (Event B) USER)
    (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Good s' ∧ ∃ es, Pushed u s'.user es ∧ OpensAll s' es

theorem opensAll_nohead {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (h : NoHead es) : OpensAll s' es := by
  intro m len hp
  exfalso
  rcases hp with ⟨hm, -⟩ | ⟨st, ef, hm, -⟩
  · exact h _ hm m (by simp [HeadOf])
  · exact h _ hm m (by simp [HeadOf])

theorem go_nohead {u : fictionet_core.queue.Queue (Event B) USER}
    {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (g : Good s') (p : Pushed u s'.user es) (h : NoHead es) : Go u s' :=
  ⟨g, es, p, opensAll_nohead h⟩

theorem go_same {s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (g : s'.carry = none) : Go s'.user s' :=
  go_nohead (good_of_carry g) (Pushed.refl _) (by simp [NoHead])

theorem nohead_benign {es : List (Event B)} (h : ∀ e ∈ es, Benign e) : NoHead es :=
  fun e he m => benign_nohead (h e he) m

/-- `receive_data` keeps the held segment and `read`, and queues only content. -/
theorem receive_data_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      r.2.segment = s.segment ∧ r.2.read = s.read ∧
      ∃ es, Pushed s.user r.2.user es ∧ ∀ e ∈ es, ∃ o, e = Event.Content rd.number o := by
  unfold rules.Http1.receive_data
  intro r h
  split at h
  · ok_simp h; subst h; exact ⟨rfl, rfl, [], Pushed.refl _, by simp⟩
  ok_simp h
  obtain ⟨rr, rd1, hif, h⟩ := h
  have hrd1 : rd = rd1 := by
    split at hif
    · ok_simp hif; obtain ⟨r1, -, hif⟩ := hif; simp only [Prod.mk.injEq] at hif; exact hif.2
    · ok_simp hif; simp only [Prod.mk.injEq] at hif; exact hif.2
  subst hrd1
  split at h
  · ok_simp h
    obtain ⟨s1, h1, h⟩ := h
    subst h
    unfold rules.Http1.active at h1
    ok_simp h1; subst h1
    exact ⟨rfl, rfl, [], Pushed.refl _, by simp⟩
  split at h
  · ok_simp h; subst h; exact ⟨rfl, rfl, [], Pushed.refl _, by simp⟩
  ok_simp h
  obtain ⟨space, -, len, -, count, -, cut, -, h⟩ := h
  split at h
  · ok_simp h; subst h; exact ⟨rfl, rfl, [], Pushed.refl _, by simp⟩
  ok_simp h
  obtain ⟨bytes, -, o, -, s1, h1, s2, h2, h⟩ := h
  subst h
  unfold rules.Http1.active at h1
  ok_simp h1; subst h1
  obtain ⟨hc, hrd, -⟩ := emit_spec aR aM cB hH kK cC _ _ s2 h2
  rcases hc with ⟨c, -⟩ | ⟨c, -⟩
  · exact ⟨c.segment, hrd, _, c.user, by simp⟩
  · exact ⟨c.segment, hrd, [], c.user, by simp⟩

/-- A head with a body of `n > 0` octets read next: the decoder is in the
body, and the reading has started. -/
def BodyNext (k : fictionet_proto_http1.http1.head.BodyKind)
    (x : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∀ n : U64, k = .Length n → n.val ≠ 0 → x.decoder.state = .Length n ∧ x.reading.started = true

theorem prefix_one {α : Type _} {a : α} {es : List α} (h : es <+: [a]) (hne : es ≠ []) :
    es = [a] := by
  obtain ⟨t, ht⟩ := h
  rcases es with _ | ⟨e, _ | ⟨e2, r⟩⟩
  · exact absurd rfl hne
  · simp at ht; simp [ht.1]
  · simp at ht

theorem prefix_two {α : Type _} {a b : α} {es : List α} (h : es <+: [a, b]) (hne : es ≠ []) :
    es = [a] ∨ es = [a, b] := by
  obtain ⟨t, ht⟩ := h
  rcases es with _ | ⟨e, _ | ⟨e2, _ | ⟨e3, r⟩⟩⟩
  · exact absurd rfl hne
  · simp at ht; simp [ht.1]
  · simp at ht; simp [ht.1, ht.2.1]
  · simp at ht

/-- A state that reads the body of `m` from its start. -/
theorem reads_open {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {m len : U64} {rd : Receiving}
    (hrd : s'.read = Read.Body rd) (hn : rd.number = m) (ht : rd.to_close = false)
    (hd : rd.discard = false) (hst : s'.reading.started = true)
    (hs : s'.decoder.state = .Length len) (hc : s'.carry = none) :
    Reads m len.val 0 s' :=
  ⟨⟨rd, hrd, hn, ht, hd⟩, hst, fun _ => ⟨len.val, Or.inl ⟨len, hs, rfl⟩,
    by simp [carryLen, hc], fun sp hsp => by rw [hc] at hsp; cases hsp⟩⟩

theorem not_reading {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (m : U64)
    (h : ∀ r, s'.read ≠ Read.Body r) : ¬ ReadingM m s' := by
  rintro ⟨rd, hrd, -⟩
  exact h rd hrd

theorem len_zero {k : fictionet_proto_http1.http1.head.BodyKind} {len : U64}
    (hk : k = .Length len) (he : k = .None ∨ k = .Length 0#u64) : len.val = 0 := by
  subst hk
  rcases he with h | h
  · cases h
  · cases h; rfl

theorem len_ne_zero {k : fictionet_proto_http1.http1.head.BodyKind} {len : U64}
    (hk : k = .Length len) (he : ¬ (k = .None ∨ k = .Length 0#u64)) : len.val ≠ 0 := by
  intro h0
  apply he
  subst hk
  have : len = 0#u64 := UScalar.eq_of_val_eq (by simp [h0])
  subst this
  exact Or.inr rfl

/-- The rule for a decoder event: a good state, and heads that open as
`Opens` says, when the head's body (of known length) is read next. -/
theorem decoded_go (x : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_proto_http1.http1.decoder.Event) (base : Usize)
    (hc : x.carry = none) (hseg : x.segment ≠ none)
    (hreq : ev = .RequestHead → BodyNext x.decoder.request.kind x)
    (hresp : ev = .ResponseHead → BodyNext x.decoder.response.kind x) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC x ev base) (Go x.user) := by
  unfold rules.Http1.decoded
  intro s' h
  split at h
  · -- a request head
    obtain ⟨fr, -, hc2⟩ := server_head_spec aR aM cB hH kK cC _ s' h
    have hdec : s'.decoder = x.decoder := fr.2.2.2.2.1
    have g : Good s' := good_of_carry (fr.2.2.1.trans hc)
    rcases hc2 with ⟨-, p⟩ | ⟨es, p, hpre, hemp, hne⟩
    · exact go_nohead g p (by simp [NoHead])
    refine ⟨g, es, p, ?_⟩
    intro m len hp
    have hres : ∀ st ef, Event.ResponseHead m st ef ∉ es := by
      intro st ef hm
      rcases hpre with hpre | ⟨-, hpre⟩
      · have := hpre.subset hm; simp at this
      · have := hpre.subset hm; simp at this
    rcases hp with ⟨hm, hk⟩ | ⟨st, ef, hm, -⟩
    swap
    · exact absurd hm (hres st ef)
    rw [hdec] at hk
    have hne0 : es ≠ [] := by rintro rfl; simp at hm
    have hc' : s'.carry = none := fr.2.2.1.trans hc
    by_cases he : x.decoder.request.kind = .None ∨ x.decoder.request.kind = .Length 0#u64
    · have h0 := len_zero hk he
      have hrd := hemp he
      have nr : ¬ ReadingM m s' := by
        rintro ⟨rd, hrd', -⟩
        rcases hrd with h1 | h1 | h1 <;> rw [h1] at hrd' <;> cases hrd'
      have hes : es = [Event.RequestHead x.rules.next_number] ∨
          es = [Event.RequestHead x.rules.next_number, Event.EndMessage x.rules.next_number 0#usize] := by
        rcases hpre with hpre | ⟨-, hpre⟩
        · exact Or.inl (prefix_one hpre hne0)
        · exact prefix_two hpre hne0
      rcases hes with rfl | rfl
      · simp only [List.mem_cons, Event.RequestHead.injEq, List.not_mem_nil, or_false] at hm
        subst hm
        refine ⟨[], _, [], rfl, by simp [HeadOf], by simp, Or.inr ⟨nr, ?_⟩⟩
        exact stops_of_ends [] h0 (by simp)
      · simp only [List.mem_cons, Event.RequestHead.injEq, reduceCtorEq, List.not_mem_nil,
          or_false] at hm
        subst hm
        refine ⟨[], _, _, rfl, by simp [HeadOf], by simp, Or.inr ⟨nr, ?_⟩⟩
        exact stops_of_ends _ h0 (by simp [EndOf])
    · have hn0 := len_ne_zero hk he
      obtain ⟨hst, hstart⟩ := hreq rfl len hk hn0
      obtain ⟨rd, hrd, hnum, hto, hdis⟩ := hne he
      have hes : es = [Event.RequestHead x.rules.next_number] := by
        rcases hpre with hpre | ⟨hh, -⟩
        · exact prefix_one hpre hne0
        · exact absurd hh he
      subst hes
      simp only [List.mem_cons, Event.RequestHead.injEq, List.not_mem_nil, or_false] at hm
      subst hm
      refine ⟨[], _, [], rfl, by simp [HeadOf], by simp, Or.inl ⟨by omega, ?_, by simp⟩⟩
      have hrdg : s'.reading = x.reading := fr.2.2.2.2.2.1
      exact reads_open hrd hnum hto hdis (by rw [hrdg]; exact hstart) (by rw [hdec]; exact hst) hc'
  · -- a refused request head
    obtain ⟨fr, -, p⟩ := server_rejected_spec aR aM cB hH kK cC _ _ s' h
    exact go_nohead (good_of_carry (fr.2.2.1.trans hc)) p (by simp [NoHead])
  · -- a response head
    by_cases hT : x.decoder.response.kind = .Tunnel
    · obtain ⟨fr, es, p, hes⟩ := response_head_tunnel aR aM cB hH kK cC
        { x with head_at := base, visible_fields := none } hT s' h
      have hdec : s'.decoder = x.decoder := fr.2.2.2.2.1
      refine ⟨good_of_carry (fr.2.2.1.trans hc), es, p, ?_⟩
      intro m len hp
      exfalso
      rcases hp with ⟨hm, -⟩ | ⟨st, ef, -, hk⟩
      · exact hes _ hm m rfl
      · rw [hdec, hT] at hk; cases hk
    obtain ⟨fr, hc2⟩ := response_head_spec aR aM cB hH kK cC _ s' h
    have hdec : s'.decoder = x.decoder := fr.2.2.2.2.1
    have hc' : s'.carry = none := fr.2.2.1.trans hc
    have g := good_of_carry hc'
    rcases hc2 with ⟨-, p⟩ | ⟨-, -, -, es, p, hn⟩ | ⟨hk, -⟩ |
      ⟨-, -, a, eff, b, p, ha, hb, hemp, hne⟩
    · exact go_nohead g p (by simp [NoHead])
    · exact go_nohead g p hn
    · exact absurd hk hT
    refine ⟨g, a ++ b, p, ?_⟩
    have hma : ∀ m, ∀ e ∈ a, ¬ HeadOf m e := fun m e he => benign_nohead (ha e he) m
    intro m len hp
    rcases hp with ⟨hm, -⟩ | ⟨st, ef, hm, hk⟩
    · exfalso
      rcases List.mem_append.mp hm with hm | hm
      · exact hma m _ hm (by simp [HeadOf])
      · rcases hb with rfl | ⟨b', rfl, hb'⟩
        · simp at hm
        · rcases List.mem_cons.mp hm with hm | hm
          · cases hm
          · rcases hb' _ hm with h1 | h1
            · exact benign_nohead h1 m (by simp [HeadOf])
            · cases h1
    rw [hdec] at hk
    rcases hb with rfl | ⟨b', rfl, hb'⟩
    · exfalso
      rcases List.mem_append.mp hm with hm | hm
      · exact hma m _ hm (by simp [HeadOf])
      · simp at hm
    have hmf : m = x.rules.first := by
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd (by simp [HeadOf]) (hma m _ hm)
      · rcases List.mem_cons.mp hm with hm | hm
        · simp only [Event.ResponseHead.injEq] at hm
          exact hm.1
        · rcases hb' _ hm with h1 | h1
          · exact absurd (by simp [HeadOf]) (benign_nohead h1 m)
          · cases h1
    subst hmf
    by_cases he : x.decoder.response.kind = .None ∨ x.decoder.response.kind = .Length 0#u64
    · refine ⟨a, _, b', rfl, by simp [HeadOf], hma _, Or.inr ⟨not_reading _ (hemp he), ?_⟩⟩
      refine stops_of_ends b' (len_zero hk he) fun e he' => ?_
      rcases hb' e he' with h1 | h1
      · exact Or.inl (as_other_of_benign h1 _)
      · exact Or.inr ⟨_, h1⟩
    · obtain ⟨hnoend, rd, hrd, hnum, hto, hdis⟩ := hne he
      have hn0 := len_ne_zero hk he
      obtain ⟨hst, hstart⟩ := hresp rfl len hk hn0
      have hto' : rd.to_close = false := by
        cases h2 : rd.to_close
        · rfl
        · have := hto.mp h2
          rw [hk] at this
          cases this
      have hrdg : s'.reading = x.reading := fr.2.2.2.2.2.1
      refine ⟨a, _, b', rfl, by simp [HeadOf], hma _, Or.inl ⟨by omega,
        reads_open hrd hnum hto' hdis (by rw [hrdg]; exact hstart) (by rw [hdec]; exact hst) hc',
        ?_⟩⟩
      intro e he'
      rcases hb' e he' with h1 | h1
      · exact as_other_of_benign h1 _
      · exact absurd h1 (hnoend e (List.mem_cons_of_mem _ he') _)
  · -- a refused response head
    obtain ⟨fr, -, es, p, hb⟩ := client_rejected_spec aR aM cB hH kK cC _ _ s' h
    exact go_nohead (good_of_carry (fr.2.2.1.trans hc)) p (nohead_benign hb)
  · -- content
    split at h
    · ok_simp h; subst h; exact go_same hc
    · rename_i rd hrd
      ok_simp h
      obtain ⟨i0, -, i1, -, b0, s1, h1, rfl⟩ := h
      obtain ⟨hseg1, hrd1, es, p, hes⟩ := receive_data_go aR aM cB hH kK cC _ rd _ h1
      refine go_nohead ⟨fun _ => by rw [hseg1]; exact hseg, fun hh => ?_⟩ p ?_
      · rw [hrd1] at hh
        simp only [hrd] at hh
        rcases hh with hh | hh <;> cases hh
      · intro e he m hm
        obtain ⟨o, rfl⟩ := hes e he
        simp [HeadOf] at hm
    all_goals (ok_simp h; subst h; exact go_same hc)
  · -- the end of a body
    split at h
    · ok_simp h; subst h; exact go_same hc
    · rename_i rd hrd
      obtain ⟨fr, -, t, es0, es1, p, hb1, h0, -⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' h
      refine go_nohead (good_of_carry (fr.2.2.1.trans hc)) p ?_
      intro e he m hm
      rcases List.mem_append.mp he with he | he
      · rcases h0 with rfl | ⟨-, rfl⟩
        · simp at he
        · simp only [List.mem_singleton] at he
          subst he
          simp [HeadOf] at hm
      · exact benign_nohead (hb1 e he) m hm
    all_goals (ok_simp h; subst h; exact go_same hc)
  · -- a broken body
    split at h
    · ok_simp h; subst h; exact go_same hc
    · obtain ⟨fr, -, es, p, hn⟩ := body_failure_spec aR aM cB hH kK cC _ _ _ s' h
      exact go_nohead (good_of_carry (fr.2.2.1.trans hc)) p hn
    all_goals (ok_simp h; subst h; exact go_same hc)

theorem gave_up_go (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (hc : x.carry = none) :
    Ok (rules.Http1.gave_up aR aM cB hH kK cC x) (Go x.user) := by
  intro s' h
  obtain ⟨fr, hh⟩ := gave_up_spec aR aM cB hH kK cC x s' h
  have g := good_of_carry (fr.2.2.1.trans hc)
  rcases hh with ⟨-, p⟩ | ⟨-, es, p, hn⟩
  · exact go_nohead g p (by simp [NoHead])
  · exact go_nohead g p hn

/-! ## The end of the stream -/

/-- A state good by `s`'s carry and segment, reading neither a head nor nothing. -/
theorem good_of_kept {s r : Http1 B H K C HEAD LINES PENDING USER WIRE} (g : Good s)
    (hc : r.carry = s.carry) (hs : r.segment = s.segment)
    (hr : r.read = Read.Ended ∨ r.read = Read.Discard) : Good r :=
  ⟨fun h => by rw [hs]; exact g.carry_held (by rwa [← hc]),
   fun h => by rcases hr with hr | hr <;> rcases h with h | h <;> rw [hr] at h <;> cases h⟩

/-- The rule for the end of a body or a refused head keeps the reading fields
and queues no head. -/
theorem decoded_end_go (y : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_proto_http1.http1.decoder.Event) (base : Usize)
    (hev : ev = .EndBody ∨ ∃ e, ev = .RejectedHead e) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC y ev base) fun s' =>
      Fr y s' ∧ ∃ es, Pushed y.user s'.user es ∧ NoHead es := by
  intro s' h
  rcases hev with rfl | ⟨e, rfl⟩
  · unfold rules.Http1.decoded at h
    dsimp only at h
    split at h
    · ok_simp h; subst h; exact ⟨cl_fr_refl _, [], Pushed.refl _, by simp [NoHead]⟩
    · rename_i rd hrd
      obtain ⟨fr, -, t, es0, es1, p, hb1, h0, -⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' h
      refine ⟨fr, _, p, ?_⟩
      intro e he m hm
      rcases List.mem_append.mp he with he | he
      · rcases h0 with rfl | ⟨-, rfl⟩
        · simp at he
        · simp only [List.mem_singleton] at he
          subst he
          simp [HeadOf] at hm
      · exact benign_nohead (hb1 e he) m hm
    all_goals (ok_simp h; subst h; exact ⟨cl_fr_refl _, [], Pushed.refl _, by simp [NoHead]⟩)
  · unfold rules.Http1.decoded at h
    dsimp only at h
    obtain ⟨fr, -, p⟩ := server_rejected_spec aR aM cB hH kK cC _ _ s' h
    exact ⟨fr, [], p, by simp [NoHead]⟩

theorem nohead_append {a b : List (Event B)} (ha : NoHead a) (hb : NoHead b) : NoHead (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ha e he
  · exact hb e he

/-- `end_of_stream` keeps the state good and queues no head. -/
theorem eos_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (rules.Http1.end_of_stream aR aM cB hH kK cC s) fun r =>
      Good r.2 ∧ ∃ es, Pushed s.user r.2.user es ∧ NoHead es := by
  unfold rules.Http1.end_of_stream
  intro r h
  split at h
  · ok_simp h; subst h; exact ⟨g, [], Pushed.refl _, by simp [NoHead]⟩
  · split at h
    · ok_simp h; subst h; exact ⟨g, [], Pushed.refl _, by simp [NoHead]⟩
    ok_simp h
    obtain ⟨self1, h1, clean, -, h⟩ := h
    have k1 : self1.carry = s.carry ∧ self1.segment = s.segment ∧
        ∃ es1, Pushed s.user self1.user es1 ∧ NoHead es1 := by
      split at h1
      · ok_simp h1
        obtain ⟨st, d', hend, h1⟩ := h1
        have hev := end_event _ hend
        split at h1
        · ok_simp h1; subst h1; exact ⟨rfl, rfl, [], Pushed.refl _, by simp [NoHead]⟩
        · rename_i ev hevs
          rw [hevs] at hev
          have hev' : ev = .EndBody ∨ ∃ e, ev = .RejectedHead e := by
            rcases hev with hev | hev | ⟨e, hev⟩
            · cases hev
            · exact Or.inl (Option.some.inj hev)
            · exact Or.inr ⟨e, Option.some.inj hev⟩
          obtain ⟨fr, es1, p, hn⟩ := decoded_end_go aR aM cB hH kK cC _ ev _ hev' self1 h1
          exact ⟨fr.2.2.1, fr.2.2.2.1, es1, p, hn⟩
      · ok_simp h1; subst h1; exact ⟨rfl, rfl, [], Pushed.refl _, by simp [NoHead]⟩
    obtain ⟨kc, ks, es1, p1, n1⟩ := k1
    have fin : ∀ (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) es2, Fr self1 s2 →
        (s2.read = Read.Ended ∨ s2.read = Read.Discard) → Pushed self1.user s2.user es2 →
        NoHead es2 → Good s2 ∧ ∃ es, Pushed s.user s2.user es ∧ NoHead es :=
      fun s2 es2 fr hr p2 n2 =>
        ⟨good_of_kept g (fr.2.2.1.trans kc) (fr.2.2.2.1.trans ks) hr, _, p1.trans p2,
          nohead_append n1 n2⟩
    split at h
    · split at h
      · ok_simp h
        obtain ⟨s2, h2, rfl⟩ := h
        obtain ⟨fr, hr, p⟩ := server_eof_spec aR aM cB hH kK cC _ s2 h2
        exact fin s2 [] fr (Or.inl hr) p (by simp [NoHead])
      · ok_simp h
        obtain ⟨s2, h2, rfl⟩ := h
        obtain ⟨fr, hr, es2, p, hb⟩ := client_eof_spec aR aM cB hH kK cC _ s2 h2
        refine fin s2 es2 fr (Or.inl hr) p fun e he m hm => ?_
        rcases hb e he with hb | ⟨k, rfl⟩
        · exact benign_nohead hb m hm
        · simp [HeadOf] at hm
    · rename_i rd hrd
      split at h
      · split at h
        · ok_simp h
          obtain ⟨s2, h2, rfl⟩ := h
          obtain ⟨fr, hr, es2, p, hn⟩ := close_body_eof_spec aR aM cB hH kK cC _ rd s2 h2
          exact fin s2 es2 fr hr.symm p hn
        · ok_simp h
          obtain ⟨s2, h2, rfl⟩ := h
          obtain ⟨fr, hr, es2, p, hn⟩ := close_body_broken_spec aR aM cB hH kK cC _ rd s2 h2
          exact fin s2 es2 fr hr.symm p hn
      · ok_simp h
        obtain ⟨s2, h2, rfl⟩ := h
        obtain ⟨fr, hr, b, c, p, hc, hb, -⟩ := body_eof_spec aR aM cB hH kK cC _ rd s2 h2
        refine fin s2 _ fr (Or.inl hr) p (nohead_append ?_ (nohead_benign hc))
        rcases hb with rfl | rfl
        · simp [NoHead]
        · intro e he m hm; simp only [List.mem_singleton] at he; subst he; simp [HeadOf] at hm
    · ok_simp h
      obtain ⟨s2, h2, rfl⟩ := h
      obtain ⟨fr, hr, p⟩ := paused_eof_spec aR aM cB hH kK cC _ s2 h2
      exact fin s2 [] fr (Or.inl hr) p (by simp [NoHead])
    · ok_simp h
      obtain ⟨s2, h2, rfl⟩ := h
      obtain ⟨fr, hr, es2, p, hb⟩ := discard_eof_spec aR aM cB hH kK cC _ s2 h2
      exact fin s2 es2 fr (Or.inl hr) p (nohead_benign hb)
    · ok_simp h
      subst h
      rename_i hre
      exact fin self1 [] (cl_fr_refl _) (Or.inl hre) (Pushed.refl _) (by simp [NoHead])
  · ok_simp h; subst h; exact ⟨g, [], Pushed.refl _, by simp [NoHead]⟩

/-- A step that changed nothing keeps reading. -/
theorem stay_out {m : U64} {n e : Nat} {s : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Reads m n e s) : ReadStepOut m n e (Flip s s) False s [] :=
  Or.inl ⟨by simpa [contentLen] using h, by simp, by
    refine ⟨?_, id⟩
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    cases h2⟩

theorem incomplete_other (m k : U64) :
    Other m (Event.Error k Error.Incomplete : Event B) ∨
      IncompleteOf m (Event.Error k Error.Incomplete : Event B) := by
  by_cases hk : k = m
  · subst hk; exact Or.inr rfl
  · left
    refine ⟨by simp [HeadOf], ?_, ?_, ?_⟩
    · rintro ⟨o, ho⟩; cases ho
    · rintro ⟨t, ht⟩; cases ht
    · intro hi
      simp [IncompleteOf] at hi
      exact hk hi

/-- After the end of `m`: what the rest of a step may queue. -/
def After (m : U64) (e : Event B) : Prop := Other m e ∨ IncompleteOf m e ∨ EndOf m e

theorem after_benign {m : U64} {e : Event B} (h : Benign e) : After m e :=
  Or.inl (as_other_of_benign h m)

theorem after_eof {m : U64} {e : Event B} (h : Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) :
    After m e := by
  rcases h with h | ⟨k, rfl⟩
  · exact after_benign h
  · rcases incomplete_other m k with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A message's end, then benign events, then what a closing call queues. -/
theorem stops_end {m : U64} {n e : Nat} {flip : Prop} {t : Usize} {es1 es2 : List (Event B)}
    (hen : e = n) (h1 : ∀ ev ∈ es1, Benign ev) (h2 : ∀ ev ∈ es2, After m ev) :
    Stops m n e flip False ([Event.EndMessage m t] ++ es1 ++ es2) := by
  refine Or.inr (Or.inr ⟨hen, id, [], t, es1 ++ es2, by simp, by simp, fun ev hev => ?_⟩)
  rcases List.mem_append.mp hev with hev | hev
  · exact after_benign (h1 ev hev)
  · exact h2 ev hev

theorem not_reading_ended {s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (m : U64)
    (h : s'.read = Read.Ended) : ¬ ReadingM m s' :=
  not_reading m fun r hr => by rw [h] at hr; cases hr

/-- `end_of_stream` while reading `m`'s body of known length: the message
is reported incomplete, or it ends there. -/
theorem eos_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) {m : U64} {n e : Nat}
    (hR : Reads m n e s) (hc : s.carry = none) (hlive : s.connection.live = true)
    (hroom : s.user.len.val < USER.val) :
    Ok (rules.Http1.end_of_stream aR aM cB hH kK cC s) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  have hR' := hR
  obtain ⟨⟨rd, hrd, hnum, hto, hdis⟩, hst, hacct⟩ := hR'
  obtain ⟨left, hleft, hsum, -⟩ := hacct hlive
  have hcl : carryLen s = 0 := by simp [carryLen, hc]
  unfold rules.Http1.end_of_stream
  intro r h
  split at h
  · ok_simp h; subst h; exact ⟨[], Pushed.refl _, stay_out hR⟩
  · split at h
    · ok_simp h; subst h; exact ⟨[], Pushed.refl _, stay_out hR⟩
    ok_simp h
    obtain ⟨self1, h1, clean, -, h⟩ := h
    obtain ⟨st, d', hend, h1⟩ := h1
    rcases hleft with ⟨l, hl, rfl⟩ | ⟨hf, rfl⟩
    · obtain ⟨hev, -, -⟩ := Http1DecoderBody.end_length _ l hl hend
      simp only [hev] at h1
      ok_simp h1
      subst h1
      simp only [hrd, hto, Bool.false_eq_true, ↓reduceIte] at h
      ok_simp h
      obtain ⟨s2, h2, rfl⟩ := h
      obtain ⟨-, hre, b, c, p, hcb, -, hroom'⟩ := body_eof_spec aR aM cB hH kK cC _ rd s2 h2
      have hb := hroom' hroom
      subst hb
      refine ⟨_, p, Or.inr ⟨not_reading_ended m hre, Or.inr (Or.inl ⟨[], c, ?_, ?_⟩)⟩⟩
      · rw [hnum]; rfl
      · intro ev hev
        exact as_other_of_benign (hcb ev (by simpa using hev)) m
    · have hev := Http1DecoderBody.end_finish _ hf hend
      have hen : e = n := by omega
      simp only [hev] at h1
      unfold rules.Http1.decoded at h1
      dsimp only at h1
      simp only [hrd] at h1
      obtain ⟨-, hnb, t, es0, es1, p1, hb1, -, hroom'⟩ :=
        receive_end_spec aR aM cB hH kK cC _ rd self1 h1
      have h0 := hroom' hdis hroom
      subst h0
      have fin : ∀ (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) es2,
          s2.read = Read.Ended → Pushed self1.user s2.user es2 → (∀ ev ∈ es2, After m ev) →
          ∃ es, Pushed s.user s2.user es ∧ ReadStepOut m n e (Flip s s2) False s2 es :=
        fun s2 es2 hr p2 ha =>
          ⟨_, p1.trans p2, Or.inr ⟨not_reading_ended m hr,
            by rw [hnum]; exact stops_end hen hb1 ha⟩⟩
      split at h
      · split at h
        · ok_simp h
          obtain ⟨s2, h2, rfl⟩ := h
          obtain ⟨-, hr, p⟩ := server_eof_spec aR aM cB hH kK cC _ s2 h2
          exact fin s2 [] hr p (by simp)
        · ok_simp h
          obtain ⟨s2, h2, rfl⟩ := h
          obtain ⟨-, hr, es2, p, hb⟩ := client_eof_spec aR aM cB hH kK cC _ s2 h2
          exact fin s2 es2 hr p fun ev hev => after_eof (hb ev hev)
      · rename_i rd' hrd'
        exact absurd hrd' (hnb rd')
      · ok_simp h
        obtain ⟨s2, h2, rfl⟩ := h
        obtain ⟨-, hr, p⟩ := paused_eof_spec aR aM cB hH kK cC _ s2 h2
        exact fin s2 [] hr p (by simp)
      · ok_simp h
        obtain ⟨s2, h2, rfl⟩ := h
        obtain ⟨-, hr, es2, p, hb⟩ := discard_eof_spec aR aM cB hH kK cC _ s2 h2
        exact fin s2 es2 hr p fun ev hev => after_benign (hb ev hev)
      · ok_simp h
        subst h
        rename_i hre
        exact fin self1 [] hre (Pushed.refl _) (by simp)
  · ok_simp h; subst h; exact ⟨[], Pushed.refl _, stay_out hR⟩

/-! ## One message read: `read_message` -/

theorem b3_of {c st0 b3 : Bool} (h : (if c = true then ok false else ok st0) = ok b3) :
    c = false → b3 = st0 := by
  intro hc
  rw [hc] at h
  simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
  exact h.symm

/-- After a step that reported a request head of `n > 0` octets of known
length, with no stop: the body is read next. -/
theorem body_next_req (x : Http1 B H K C HEAD LINES PENDING USER WIRE) {t : Slice U8}
    {st : fictionet_proto_http1.http1.decoder.Step}
    {d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step d t = ok (st, x.decoder))
    {ev : fictionet_proto_http1.http1.decoder.Event} (hev : st.event = some ev)
    (hxs : st.stop = none → x.reading.started = true) :
    ev = .RequestHead → BodyNext x.decoder.request.kind x := by
  intro he n hk hn
  subst he
  obtain ⟨hs, hst⟩ := ((Http1DecoderBody.step_head_event d t hstep).1 hev).2 n hk hn
  exact ⟨hs, hxs hst⟩

theorem body_next_resp (x : Http1 B H K C HEAD LINES PENDING USER WIRE) {t : Slice U8}
    {st : fictionet_proto_http1.http1.decoder.Step}
    {d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step d t = ok (st, x.decoder))
    {ev : fictionet_proto_http1.http1.decoder.Event} (hev : st.event = some ev)
    (hxs : st.stop = none → x.reading.started = true) :
    ev = .ResponseHead → BodyNext x.decoder.response.kind x := by
  intro he n hk hn
  subst he
  obtain ⟨hs, hst⟩ := ((Http1DecoderBody.step_head_event d t hstep).2.1 hev).2 n hk hn
  exact ⟨hs, hxs hst⟩

set_option hygiene false in
/-- One decoder step of `read_message`, then its rule: `Go`. -/
macro "step_go" : tactic => `(tactic| (
  try ok_simp h
  obtain ⟨sl, -, t, -, st, d1, hstep, i, -, b3, hb3, h⟩ := h
  have hxs : st.stop = none → b3 = true := fun hs =>
    (b3_of hb3 (by simp [hs, core.option.Option.is_some])).trans (by first | rfl | assumption)
  split at h
  · ok_simp h
    obtain ⟨b4, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨s', hg, rfl⟩ := h
      have hgo := gave_up_go aR aM cB hH kK cC _ (by exact hc) s' hg
      exact hgo
    · ok_simp h; subst h; exact go_same (by exact hc)
  · rename_i ev hev
    ok_simp h
    obtain ⟨s', hd, rfl⟩ := h
    have hgo := decoded_go aR aM cB hH kK cC _ _ _ (by exact hc) (by exact Option.some_ne_none _)
      (by exact body_next_req _ hstep hev hxs) (by exact body_next_resp _ hstep hev hxs) s' hd
    exact hgo))

theorem read_message_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hc : s.carry = none) :
    Ok (rules.Http1.read_message aR aM cB hH kK cC s) fun r => Go s.user r.2 := by
  unfold rules.Http1.read_message
  intro r h
  split at h
  · obtain ⟨g, es, p, n⟩ := eos_go aR aM cB hH kK cC s (good_of_carry hc) r h
    exact go_nohead g p n
  rename_i held hheld
  ok_simp h
  obtain ⟨length, -, h⟩ := h
  split at h
  · split at h
    · split at h
      · step_go
      · split at h
        · ok_simp h
          obtain ⟨dd, -, h⟩ := h
          step_go
        · ok_simp h
          obtain ⟨o, -, h⟩ := h
          split at h
          · ok_simp h
            obtain ⟨s', he, rfl⟩ := h
            obtain ⟨fr, -, es, p, hb⟩ := extra_spec aR aM cB hH kK cC s s' he
            exact go_nohead (good_of_carry (fr.2.2.1.trans hc)) p (nohead_benign hb)
          · ok_simp h
            obtain ⟨dd, -, h⟩ := h
            step_go
    · rcases release_segment_spec aR aM cB hH kK cC s false r h with h' | h' <;> rw [h']
      · exact go_same hc
      · exact go_same rfl
  · split at h
    · step_go
    · split at h
      · ok_simp h
        obtain ⟨dd, -, h⟩ := h
        step_go
      · ok_simp h
        obtain ⟨o, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s', he, rfl⟩ := h
          obtain ⟨fr, -, es, p, hb⟩ := extra_spec aR aM cB hH kK cC s s' he
          exact go_nohead (good_of_carry (fr.2.2.1.trans hc)) p (nohead_benign hb)
        · ok_simp h
          obtain ⟨dd, -, h⟩ := h
          step_go

/-! ## Reading a body of known length: `read_message` -/

/-- A step that queued nothing and left the reading where `Reads` says. -/
theorem keep_out {m : U64} {n e : Nat} {s x : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Reads m n e x) (hse : x.reading.settled = s.reading.settled) :
    ReadStepOut m n e (Flip s x) False x [] :=
  Or.inl ⟨by simpa [contentLen] using h, by simp, by
    refine ⟨?_, id⟩
    rintro ⟨h1, h2⟩
    rw [hse, h1] at h2
    cases h2⟩

/-- Where the decoder is after taking `k` of the `l` octets left. -/
theorem left_after {HD LN : Usize} {d d1 : fictionet_proto_http1.http1.decoder.Decoder HD LN}
    {l l' : U64} {k : Nat} (hl' : l'.val = l.val - k)
    (hd1 : d1 = { d with state := if k = l.val then .Finish else .Length l' }) :
    (∃ l'' : U64, d1.state = .Length l'' ∧ l.val - k = l''.val) ∨
      (d1.state = .Finish ∧ l.val - k = 0) := by
  subst hd1
  by_cases hkl : k = l.val
  · right; simp [hkl]
  · left; exact ⟨l', by simp [hkl], hl'.symm⟩

/-- The content a step of the body reported, carried and queued. -/
theorem content_step_reads (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} (hrd : x.read = Read.Body rd) (hnum : rd.number = m)
    (hto : rd.to_close = false) (hdis : rd.discard = false) (hst : x.reading.started = true)
    (held' : Held B) (hseg : x.segment = some held') (base cnt : Usize)
    (hb : base.val + cnt.val ≤ olen held'.bytes) (left : Nat)
    (hleft : (∃ l : U64, x.decoder.state = .Length l ∧ left = l.val) ∨
      (x.decoder.state = .Finish ∧ left = 0))
    (hsum : e + cnt.val + left = n) (hroom : x.user.len.val < USER.val) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC x
        (.Content { start := 0#usize, «end» := cnt }) base) fun s' =>
      ∃ es, Pushed x.user s'.user es ∧ Reads m n (e + contentLen m es) s' ∧
        (∀ ev ∈ es, ¬ HeadOf m ev ∧ ¬ EndOf m ev ∧ ¬ IncompleteOf m ev) ∧
        s'.reading = x.reading := by
  intro s' h
  unfold rules.Http1.decoded at h
  dsimp only at h
  simp only [hrd] at h
  ok_simp h
  obtain ⟨i0, hi0, i1, hi1, b0, s1, h1, rfl⟩ := h
  have hi0v := uadd_ok hi0
  have hi1v := uadd_ok hi1
  have h0 : (0#usize : Usize).val = 0 := by simp
  have hd1 := receive_data_spec aR aM cB hH kK cC _ rd (by
    intro sp hsp
    simp only [Option.some.injEq] at hsp
    subst hsp
    exact ⟨held', hseg, by simp only; omega, by simp only; omega⟩) (b0, s1) h1
  obtain ⟨-, -, hseg1, hdec1, hrdg1, -, hrd1, -, hres⟩ := hd1
  simp only at hseg1 hdec1 hrdg1 hrd1 hres
  have hbody : ∃ rd', s1.read = Read.Body rd' ∧ rd'.number = m ∧ rd'.to_close = false ∧
      rd'.discard = false := ⟨rd, hrd1, hnum, hto, hdis⟩
  have hst1 : s1.reading.started = true := by rw [hrdg1]; exact hst
  have hleft1 : (∃ l : U64, s1.decoder.state = .Length l ∧ left = l.val) ∨
      (s1.decoder.state = .Finish ∧ left = 0) := by rw [hdec1]; exact hleft
  rcases hres with ⟨hcar, p⟩ | ⟨hd, -⟩ | ⟨-, sp, hsp, hsp', hroom' | ⟨hfull, -⟩⟩
  · refine ⟨[], p, ⟨hbody, hst1, fun _ => ⟨left, hleft1, ?_, ?_⟩⟩, by simp, hrdg1⟩
    · have hcl1 : carryLen s1 = cnt.val := by simp only [carryLen, hcar]; omega
      simp [contentLen]; omega
    · intro sp hsp
      rw [hcar] at hsp
      simp only [Option.some.injEq] at hsp
      subst hsp
      exact ⟨held', by rw [hseg1]; exact hseg, by simp only; omega, by simp only; omega⟩
  · rw [hdis] at hd; cases hd
  · obtain ⟨-, o, p, ho⟩ := hroom'
    simp only [Option.some.injEq] at hsp
    subst hsp
    refine ⟨_, p, ⟨hbody, hst1, fun _ => ⟨left, hleft1, ?_, ?_⟩⟩, ?_, hrdg1⟩
    · have ho' : olen o + carryLen s1 = cnt.val := by
        rw [ho]; simp only [carryLen]; omega
      simp [contentLen, hnum]; omega
    · intro sp' hsp''
      obtain ⟨h1', h2', -⟩ := hsp' sp' hsp''
      refine ⟨held', by rw [hseg1]; exact hseg, h1', ?_⟩
      rw [h2']; simp only; omega
    · intro ev hev
      simp only [List.mem_singleton] at hev
      subst hev
      refine ⟨by simp [HeadOf], ?_, ?_⟩
      · rintro ⟨t, ht⟩; cases ht
      · intro hi; cases hi
  · omega

/-- The end of a body read whole: the message ends. -/
theorem end_step_reads (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} {flip : Prop} (hrd : x.read = Read.Body rd) (hnum : rd.number = m)
    (hdis : rd.discard = false) (hen : e = n) (hroom : x.user.len.val < USER.val) (base : Usize) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC x .EndBody base) fun s' =>
      ∃ es, Pushed x.user s'.user es ∧ ¬ ReadingM m s' ∧ Stops m n e flip False es := by
  intro s' h
  unfold rules.Http1.decoded at h
  dsimp only at h
  simp only [hrd] at h
  obtain ⟨-, hnb, t, es0, es1, p, hb1, -, hroom'⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' h
  have h0 := hroom' hdis hroom
  subst h0
  refine ⟨_, p, not_reading m hnb, ?_⟩
  have := stops_end (m := m) (flip := flip) (t := t) (es2 := []) hen hb1 (by simp)
  rw [hnum]
  simpa using this

theorem noflip_of {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : s'.reading.settled = s.reading.settled) : ¬ Flip s s' := by
  rintro ⟨h1, h2⟩
  rw [h, h1] at h2
  cases h2

set_option hygiene false in
/-- One decoder step of `read_message` inside a body of known length. -/
macro "step_reads" : tactic => `(tactic| (
  ok_simp h
  obtain ⟨sl, hsl, t, ht, st, d1, hstep, i, hi, b3, hb3, h⟩ := h
  have hslv := octets_bytes aR held.bytes sl hsl
  have htv := tail_len sl held.at t ht
  rcases hleft with ⟨l, hl, rfl⟩ | ⟨hf, rfl⟩
  · obtain ⟨hcons, hstop, hev, l', hl', hd1⟩ := Http1DecoderBody.step_length _ t l hl hstep
    have hk1 := Nat.min_le_left t.length l.val
    have hk2 := Nat.min_le_right t.length l.val
    generalize hkdef : min t.length l.val = k at hcons hev hl' hd1 hk1 hk2
    have hb3t : b3 = true := (b3_of hb3 (by simp [hstop, core.option.Option.is_some])).trans hst
    have hla := left_after hl' hd1
    split at h
    · rename_i hnone
      have hmin : k = 0 := by
        by_contra hm
        rw [hev] at hnone
        simp [hm] at hnone
      ok_simp h
      obtain ⟨b4, hb4, h⟩ := h
      simp only [hstop, ok_eq_ok] at hb4
      subst hb4
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      subst h
      refine ⟨[], Pushed.refl _, keep_out ⟨⟨rd, hrd, hnum, hto, hdis⟩, hb3t,
        fun _ => ⟨l.val - k, hla, ?_, ?_⟩⟩ rfl⟩
      · simp only [carryLen, hc]
        rw [hmin, Nat.sub_zero]
        rw [hcl] at hsum
        exact hsum
      · intro sp hsp; simp only [hc] at hsp; cases hsp
    · rename_i ev hev'
      have hm0 : k ≠ 0 := by
        intro hm
        rw [hev] at hev'
        simp [hm] at hev'
      rw [hev] at hev'
      simp only [hm0, ↓reduceIte, Option.some.injEq] at hev'
      subst hev'
      ok_simp h
      obtain ⟨s', hd, rfl⟩ := h
      have hbnd : held.at.val + st.consumed.val ≤ olen held.bytes := by
        rcases hslv with hs | hs <;> omega
      have hsum' : e + st.consumed.val + (l.val - k) = n := by
        rw [hcons, Nat.add_assoc, Nat.add_sub_cancel' hk2]
        rw [hcl, Nat.add_zero] at hsum
        exact hsum
      have hgo := content_step_reads aR aM cB hH kK cC _ rd (by exact hrd) hnum hto hdis
        (by exact hb3t) _ (by exact rfl) _ _ (by exact hbnd) (l.val - k)
        (by exact hla) (by exact hsum') (by exact hroom) s' hd
      obtain ⟨es, p, hr, hn, hrg⟩ := hgo
      exact ⟨es, p, Or.inl ⟨hr, hn, noflip_of (by rw [hrg]), id⟩⟩
  · obtain ⟨hevE, -, -, -, -⟩ := Http1DecoderBody.step_finish _ t hf hstep
    split at h
    · rename_i hnone
      rw [hevE] at hnone
      cases hnone
    · rename_i ev hev'
      rw [hevE] at hev'
      simp only [Option.some.injEq] at hev'
      subst hev'
      ok_simp h
      obtain ⟨s', hd, rfl⟩ := h
      have hgo := end_step_reads aR aM cB hH kK cC (m := m) (n := n) (e := e)
        (flip := Flip s s') _ rd (by exact hrd) hnum hdis (by omega) (by exact hroom) _ s' hd
      obtain ⟨es, p, nr, hs⟩ := hgo
      exact ⟨es, p, Or.inr ⟨nr, hs⟩⟩))

/-- `read_message` inside a body of known length: the reading goes on, or
the message ends. -/
theorem read_message_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) {m : U64} {n e : Nat}
    (hR : Reads m n e s) (hc : s.carry = none) (hlive : s.connection.live = true)
    (hroom : s.user.len.val < USER.val) :
    Ok (rules.Http1.read_message aR aM cB hH kK cC s) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  have hR' := hR
  obtain ⟨⟨rd, hrd, hnum, hto, hdis⟩, hst, hacct⟩ := hR'
  obtain ⟨left, hleft, hsum, -⟩ := hacct hlive
  have hcl : carryLen s = 0 := by simp [carryLen, hc]
  unfold rules.Http1.read_message
  intro r h
  split at h
  · exact eos_reads aR aM cB hH kK cC s hR hc hlive hroom r h
  rename_i held hheld
  ok_simp h
  obtain ⟨length, -, h⟩ := h
  split at h
  · split at h
    · step_reads
    · rcases release_segment_spec aR aM cB hH kK cC s false r h with h' | h' <;> rw [h']
      · exact ⟨[], Pushed.refl _, stay_out hR⟩
      · refine ⟨[], Pushed.refl _, keep_out ⟨⟨rd, hrd, hnum, hto, hdis⟩, hst,
          fun _ => ⟨left, hleft, ?_, ?_⟩⟩ rfl⟩
        · simp only [carryLen]; omega
        · intro sp hsp; cases hsp
  · step_reads

/-! ## `receive` -/

theorem release_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) (w : Bool) :
    Ok (rules.Http1.release_segment aR aM cB hH kK cC s w) fun r => Go s.user r.2 := by
  intro r h
  rcases release_segment_spec aR aM cB hH kK cC s w r h with h' | h' <;> rw [h']
  · exact ⟨g, [], Pushed.refl _, opensAll_nohead (by simp [NoHead])⟩
  · exact go_same rfl

/-- `receive` keeps the state good, and heads open as `Opens` says. -/
theorem receive_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (rules.Http1.receive aR aM cB hH kK cC s) fun r => Go s.user r.2 := by
  unfold rules.Http1.receive
  intro r h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  have g0 : Go s.user s := ⟨g, [], Pushed.refl _, opensAll_nohead (by simp [NoHead])⟩
  split at h
  · split at h
    · rename_i hrd
      exact read_message_go aR aM cB hH kK cC s (g.carry_body (Or.inl hrd)) r h
    · rename_i rd hrd
      split at h
      · rename_i hc
        exact read_message_go aR aM cB hH kK cC s hc r h
      · rename_i sp hc
        obtain ⟨hseg1, hrd1, es, p, hes⟩ := receive_data_go aR aM cB hH kK cC s rd r h
        refine go_nohead ⟨fun _ => ?_, fun hh => ?_⟩ p ?_
        · rw [hseg1]; exact g.carry_held (by rw [hc]; simp)
        · rw [hrd1, hrd] at hh; rcases hh with hh | hh <;> cases hh
        · intro e he m hm
          obtain ⟨o, rfl⟩ := hes e he
          simp [HeadOf] at hm
    · obtain ⟨g', es, p, n⟩ := eos_go aR aM cB hH kK cC s g r h
      exact go_nohead g' p n
    · split at h
      · obtain ⟨g', es, p, n⟩ := eos_go aR aM cB hH kK cC s g r h
        exact go_nohead g' p n
      · ok_simp h
        obtain ⟨b2, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, h1, rfl⟩ := h
          obtain ⟨hc1, hu1⟩ := discard_spec aR aM cB hH kK cC s s1 h1
          exact go_nohead (good_of_carry hc1) (Pushed.of_eq hu1) (by simp [NoHead])
        · exact release_go aR aM cB hH kK cC s g true r h
    · exact release_go aR aM cB hH kK cC s g true r h
  · ok_simp h; subst h; exact g0

/-- `receive_data` on carried content of a body being read. -/
theorem data_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} (hR : Reads m n e s) (hrd : s.read = Read.Body rd)
    (hlive : s.connection.live = true) (hroom : s.user.len.val < USER.val) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  obtain ⟨⟨rd', hrd', hnum, hto, hdis⟩, hst, hacct⟩ := hR
  rw [hrd] at hrd'
  cases hrd'
  obtain ⟨left, hleft, hsum, hcb⟩ := hacct hlive
  intro r h
  obtain ⟨-, -, hseg1, hdec1, hrdg1, -, hrd1, -, hres⟩ :=
    receive_data_spec aR aM cB hH kK cC s rd hcb r h
  have hbody : ∃ rd', r.2.read = Read.Body rd' ∧ rd'.number = m ∧ rd'.to_close = false ∧
      rd'.discard = false := ⟨rd, hrd1.trans hrd, hnum, hto, hdis⟩
  have hst1 : r.2.reading.started = true := by rw [hrdg1]; exact hst
  have hleft1 : (∃ l : U64, r.2.decoder.state = .Length l ∧ left = l.val) ∨
      (r.2.decoder.state = .Finish ∧ left = 0) := by rw [hdec1]; exact hleft
  rcases hres with ⟨hcar, p⟩ | ⟨hd, -⟩ | ⟨-, sp, hsp, hsp', hroom' | ⟨hfull, -⟩⟩
  · refine ⟨[], p, keep_out ⟨hbody, hst1, fun _ => ⟨left, hleft1, ?_, ?_⟩⟩ (by rw [hrdg1])⟩
    · rw [carryLen_eq, hcar, ← carryLen_eq]; exact hsum
    · intro sp' hsp''
      rw [hcar] at hsp''
      obtain ⟨held, hh, h1, h2⟩ := hcb sp' hsp''
      exact ⟨held, by rw [hseg1]; exact hh, h1, h2⟩
  · rw [hdis] at hd; cases hd
  · obtain ⟨-, o, p, ho⟩ := hroom'
    obtain ⟨held, hh, -, hle⟩ := hcb sp hsp
    refine ⟨_, p, Or.inl ⟨⟨hbody, hst1, fun _ => ⟨left, hleft1, ?_, ?_⟩⟩, ?_,
      noflip_of (by rw [hrdg1]), id⟩⟩
    · simp [contentLen, hnum]; omega
    · intro sp' hsp''
      obtain ⟨h1, h2, -⟩ := hsp' sp' hsp''
      exact ⟨held, by rw [hseg1]; exact hh, h1, by rw [h2]; exact hle⟩
    · intro ev hev
      simp only [List.mem_singleton] at hev
      subst hev
      refine ⟨by simp [HeadOf], ?_, ?_⟩
      · rintro ⟨t, ht⟩; cases ht
      · intro hi; cases hi
  · omega

/-- `receive` while reading `m`'s body of known length. -/
theorem receive_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) {m : U64} {n e : Nat}
    (hR : Reads m n e s) (hlive : s.connection.live = true) :
    Ok (rules.Http1.receive aR aM cB hH kK cC s) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  obtain ⟨rd, hrd, -⟩ := hR.body
  unfold rules.Http1.receive
  intro r h
  ok_simp h
  obtain ⟨b, hb, h⟩ := h
  have hroom := readable_room aR aM cB hH kK cC s b hb
  split at h
  · rename_i hbt
    have hroom' : s.user.len.val < USER.val := by have := hroom hbt; omega
    rw [hrd] at h
    dsimp only at h
    split at h
    · rename_i hc
      exact read_message_reads aR aM cB hH kK cC s hR hc hlive hroom' r h
    · exact data_reads aR aM cB hH kK cC s rd hR hrd hlive hroom' r h
  · ok_simp h; subst h; exact ⟨[], Pushed.refl _, stay_out hR⟩

theorem receive_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s)
    (hlive : s.connection.live = true) :
    Ok (rules.Http1.receive aR aM cB hH kK cC s) fun r =>
      Good r.2 ∧ ∃ es, Pushed s.user r.2.user es ∧
        (∀ m (len : U64),
          ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC r.2 = ok h ∧
              h.kind = .Length len) ∨
           (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC r.2 = ok h ∧
              h.kind = .Length len)) →
          Opens m len.val r.2 es) ∧
        ∀ m n e, Reads m n e s → ReadStepOut m n e (Flip s r.2) False r.2 es := by
  intro r hr
  obtain ⟨g', es, p, ho⟩ := receive_go aR aM cB hH kK cC s g r hr
  refine ⟨g', es, p, ?_, ?_⟩
  · intro m len hp
    apply ho m len
    rcases hp with ⟨hm, h, hh, hk⟩ | ⟨st, ef, hm, h, hh, hk⟩
    · rw [http1_request_eq, ok_eq_ok] at hh
      subst hh
      exact Or.inl ⟨hm, hk⟩
    · rw [http1_response_eq, ok_eq_ok] at hh
      subst hh
      exact Or.inr ⟨st, ef, hm, hk⟩
  · intro m n e hR
    obtain ⟨es', p', hout⟩ := receive_reads aR aM cB hH kK cC s hR hlive r hr
    rw [as_pushed_unique p p']
    exact hout

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.receive_step
