module
public import Http1Engine.Lemmas.LengthBody.ReceiveSteps
@[expose] public section

/-! # Reading assembly part 2: `read_message` and `receive` (`receive_step`)

Proved directly from the pure effect lemmas in `Effect/Http1/{ReadDispatch,ReadReceive}`
and `Lemmas/LengthBody/ReceiveSteps`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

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
abbrev After (m : U64) (e : Event B) : Prop := AfterEvent m e

theorem after_benign {m : U64} {e : Event B} (h : Benign e) : After m e :=
  .other (as_other_of_benign h m)

theorem after_eof {m : U64} {e : Event B} (h : Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) :
    After m e := by
  rcases h with h | ⟨k, rfl⟩
  · exact after_benign h
  · rcases incomplete_other m k with h | h
    · exact .other h
    · exact .incomplete h

/-- A message's end, then benign events, then what a closing call queues. -/
theorem stops_end {m : U64} {n e : Nat} {flip : Prop} {t : Usize} {es1 es2 : List (Event B)}
    (hen : e = n) (h1 : ∀ ev ∈ es1, Benign ev) (h2 : ∀ ev ∈ es2, After m ev) :
    Stops m n e flip False ([Event.EndMessage m t] ++ es1 ++ es2) := by
  refine .ended [] t (es1 ++ es2) {
    complete := hen, no_tmo := id, split := by simp, before_other := by simp
    after_ok := fun ev hev => ?_
  }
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
  obtain ⟨rd, hrb⟩ := hR.body
  have hrd := hrb.read
  have hnum := hrb.number
  have hto := hrb.to_close
  have hdis := hrb.discard
  have hst := hR.started
  obtain ⟨left, hleft, hsum, -⟩ := hR.acct hlive
  have hcl : carryLen s = 0 := by simp [carryLen, hc]
  intro r h
  cases Http1EngineRuns.end_of_stream_effect aR aM cB hH kK cC s r.2 r.1 h with
  | noop eq => rw [eq]; exact ⟨[], Pushed.refl _, stay_out hR⟩
  | ran _ _ _ self1 hdec htail =>
    cases hdec with
    | notStarted hsf _ => rw [hst] at hsf; cases hsf
    | decNone _ step d' hend hev eq =>
      rcases hleft with ⟨l, hl, rfl⟩ | ⟨hf, rfl⟩
      · subst eq
        cases htail with
        | bodyEof rd' hr' _ h2 =>
          dsimp only at hr'; rw [hrd] at hr'; cases hr'
          obtain ⟨b, c, hbe⟩ := body_eof_spec aR aM cB hH kK cC _ rd r.2 h2
          have hb := hbe.when_room hroom
          subst hb
          refine ⟨_, hbe.user, Or.inr ⟨not_reading_ended m hbe.read, .incomplete [] c ?_ ?_⟩⟩
          · rw [hnum]; rfl
          · intro ev hev'; exact as_other_of_benign (hbe.benign ev (by simpa using hev')) m
        | closeBodyClean rd' hr' htc _ _ | closeBodyBroken rd' hr' htc _ _ =>
          dsimp only at hr'; rw [hrd] at hr'; cases hr'; rw [hto] at htc; cases htc
        | serverHead _ hr' _ | clientHead _ hr' _ | pausedEof hr' _
        | discardEof hr' _ | endedEof hr' _ =>
          dsimp only at hr'; rw [hrd] at hr'; cases hr'
      · have hevF := Http1DecoderBody.end_finish _ hf hend
        rw [hevF] at hev; cases hev
    | decEvent _ step d' hend ev hev hdec_call =>
      rcases hleft with ⟨l, hl, rfl⟩ | ⟨hf, rfl⟩
      · obtain ⟨hevN, -, -⟩ := Http1DecoderBody.end_length _ l hl hend
        rw [hevN] at hev; cases hev
      · have hevF := Http1DecoderBody.end_finish _ hf hend
        rw [hevF] at hev
        have heq_ev : ev = .EndBody := (Option.some.inj hev).symm
        subst heq_ev
        have hen : e = n := by omega
        have hre : rules.Http1.receive_end aR aM cB hH kK cC
            { s with decoder := d', head_at := 0#usize, visible_fields := none,
                     reading := { s.reading with started := false, settled := true } } rd =
            ok self1 := by
          match Http1EngineRuns.decoded_effect aR aM cB hH kK cC _ self1 .EndBody 0#usize hdec_call with
          | .endBody _ rd' hr' hre' =>
            dsimp only at hr'; rw [hrd] at hr'; cases hr'; exact hre'
          | .endOther _ hnb _ => exact absurd hrd (hnb rd)
          | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _
          | .contentBody _ hc .. | .contentOther _ hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. =>
            cases hc
        obtain ⟨t, es0, es1, hf1⟩ := receive_end_spec aR aM cB hH kK cC _ rd self1 hre
        have h0 := hf1.when_room hdis hroom
        subst h0
        have fin : ∀ (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) es2,
            s2.read = Read.Ended → Pushed self1.user s2.user es2 → (∀ ev ∈ es2, After m ev) →
            ∃ es, Pushed s.user s2.user es ∧ ReadStepOut m n e (Flip s s2) False s2 es :=
          fun s2 es2 hr p2 ha =>
            ⟨_, hf1.user.trans p2, Or.inr ⟨not_reading_ended m hr,
              by rw [hnum]; exact stops_end hen hf1.benign ha⟩⟩
        cases htail with
        | serverHead _ _ h2 =>
          obtain ⟨-, hr, p⟩ := server_eof_spec aR aM cB hH kK cC self1 r.2 h2
          exact fin r.2 [] hr p (by simp)
        | clientHead _ _ h2 =>
          obtain ⟨es2, hce⟩ := client_eof_spec aR aM cB hH kK cC self1 r.2 h2
          exact fin r.2 es2 hce.read hce.user fun ev hev => after_eof (hce.events ev hev)
        | closeBodyClean rd' hr' _ _ _ | closeBodyBroken rd' hr' _ _ _ | bodyEof rd' hr' _ _ =>
          exact absurd hr' (hf1.not_body rd')
        | pausedEof _ h2 =>
          obtain ⟨-, hr, p⟩ := paused_eof_spec aR aM cB hH kK cC self1 r.2 h2
          exact fin r.2 [] hr p (by simp)
        | discardEof _ h2 =>
          obtain ⟨es2, hde⟩ := discard_eof_spec aR aM cB hH kK cC self1 r.2 h2
          exact fin r.2 es2 hde.read hde.user fun ev hev => after_benign (hde.events ev hev)
        | endedEof hre' eq =>
          rw [eq]; exact fin self1 [] hre' (Pushed.refl _) (by simp)

/-! ## One message read: `read_message` -/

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

private theorem step_post_go {s s_step s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {held : Held B} {s0 s1 : Slice U8} {step : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES} {i : Usize} {b3 : Bool}
    (hp : Http1EngineRuns.ReadMsgStepPost aR aM cB hH kK cC s s_step s' held s0 s1 step d' i b3)
    (hc : s_step.carry = none) (hu : s_step.user = s.user) :
    Go s.user s' := by
  have hxs : step.stop = none → b3 = true := fun hs => by
    rw [hp.b3_eq, hs]; rfl
  let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
    { s_step with
      decoder := d', segment := some { held with «at» := i }
      reading := { s_step.reading with
        started := b3
        again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
  cases hp.disp with
  | noneStay _ _ eq =>
    subst eq; rw [← hu]; exact go_same hc
  | noneGaveUp _ _ hgu =>
    rw [← hu]
    exact gave_up_go aR aM cB hH kK cC s_mid hc s' hgu
  | someEvent ev hev hdec =>
    rw [← hu]
    exact decoded_go aR aM cB hH kK cC s_mid ev held.at hc (Option.some_ne_none _)
      (body_next_req s_mid hp.dec_step hev hxs) (body_next_resp s_mid hp.dec_step hev hxs) s' hdec

theorem read_message_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hc : s.carry = none) :
    Ok (rules.Http1.read_message aR aM cB hH kK cC s) fun r => Go s.user r.2 := by
  intro r h
  cases Http1EngineRuns.read_message_effect aR aM cB hH kK cC s r.2 r.1 h with
  | eos _ heos =>
    obtain ⟨g, es, p, n⟩ := eos_go aR aM cB hH kK cC s (good_of_carry hc) r heos
    exact go_nohead g p n
  | released hrel =>
    cases hrel with
    | kept eq => rw [eq]; exact go_same hc
    | cleared eq => rw [eq]; exact go_same rfl
  | extra _ _ hcl =>
    obtain ⟨q, -, -⟩ := close_quiet aR aM cB hH kK cC s r.2 hcl
    obtain ⟨f, es, p, hb⟩ := q.clqs
    exact go_nohead (good_of_carry (f.carry.trans hc)) p (nohead_benign hb)
  | stepped _ _ _ _ _ _ _ _ hp =>
    exact step_post_go aR aM cB hH kK cC hp hc rfl
  | startedServer _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    exact step_post_go aR aM cB hH kK cC hp hc rfl
  | startedClient _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    exact step_post_go aR aM cB hH kK cC hp hc rfl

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

/-- Postcondition of `content_step_reads`. -/
structure ContentStepPost (x s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (m : U64) (n e : Nat) (es : List (Event B)) : Prop where
  user : Pushed x.user s'.user es
  reads : Reads m n (e + contentLen m es) s'
  events : ∀ ev ∈ es, ¬ HeadOf m ev ∧ ¬ EndOf m ev ∧ ¬ IncompleteOf m ev
  reading : s'.reading = x.reading

/-- The content a step of the body reported, carried and queued. -/
theorem content_step_reads (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} (hrd : x.read = Read.Body rd) (hnum : rd.number = m)
    (hto : rd.to_close = false) (hdis : rd.discard = false) (hst : x.reading.started = true)
    (held' : Held B) (hseg : x.segment = some held') (base cnt : Usize)
    (sp : fictionet_codec.parse.Span) (hsp0 : sp.start = 0#usize) (hsp1 : sp.«end» = cnt)
    (hb : base.val + cnt.val ≤ olen held'.bytes) (left : Nat)
    (hleft : (∃ l : U64, x.decoder.state = .Length l ∧ left = l.val) ∨
      (x.decoder.state = .Finish ∧ left = 0))
    (hsum : e + cnt.val + left = n) (hroom : x.user.len.val < USER.val) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC x (.Content sp) base) fun s' =>
      ∃ es, ContentStepPost x s' m n e es := by
  intro s' h
  match Http1EngineRuns.decoded_effect aR aM cB hH kK cC x s' (.Content sp) base h with
  | .contentBody _ hc rd' hrd' i0 i1 hi0 hi1 c hcs hce b0 h1 =>
    cases hc; rw [hrd] at hrd'; cases hrd'
    rw [hsp0] at hi0; rw [hsp1] at hi1
    have hi0v := uadd_ok hi0
    have hi1v := uadd_ok hi1
    have h0 : (0#usize : Usize).val = 0 := by simp
    have hd1 := receive_data_spec aR aM cB hH kK cC _ rd (by
      intro sp' hsp
      simp only [Option.some.injEq] at hsp; subst hsp
      exact ⟨held', hseg, by rw [hcs, hce]; omega, by rw [hce]; omega⟩) (b0, s') h1
    have hseg1 : s'.segment = x.segment := hd1.segment
    have hdec1 : s'.decoder = x.decoder := hd1.decoder
    have hrdg1 : s'.reading = x.reading := hd1.reading
    have hrd1 : s'.read = Read.Body rd := hd1.read
    have hbody : ∃ rd', ReadsBody m s' rd' :=
      ⟨rd, { read := hrd1, number := hnum, to_close := hto, discard := hdis }⟩
    have hst1 : s'.reading.started = true := by rw [hrdg1]; exact hst
    have hleft1 : (∃ l : U64, s'.decoder.state = .Length l ∧ left = l.val) ∨
        (s'.decoder.state = .Finish ∧ left = 0) := by rw [hdec1]; exact hleft
    cases hd1.outcome with
    | idle hcar p =>
      refine ⟨[], {
        user := p
        reads := { body := hbody, started := hst1, acct := fun _ => ⟨left, hleft1, ?_, ?_⟩ }
        events := by simp, reading := hrdg1
      }⟩
      · have hcl1 : carryLen s' = cnt.val := by
          dsimp only at hcar; unfold carryLen; rw [hcar]; dsimp only; rw [hcs, hce]; omega
        simp [contentLen]; omega
      · intro sp' hsp
        rw [hcar] at hsp; simp only [Option.some.injEq] at hsp; subst hsp
        exact ⟨held', by rw [hseg1]; exact hseg, by rw [hcs, hce]; omega, by rw [hce]; omega⟩
    | discarded hd _ _ => rw [hdis] at hd; cases hd
    | delivered sp0 hdel =>
      rcases hdel.queued with ⟨-, o, p, ho⟩ | ⟨hfull, -⟩
      · have hsp := hdel.carry_was
        simp only [Option.some.injEq] at hsp; subst hsp
        refine ⟨_, {
          user := p
          reads := { body := hbody, started := hst1, acct := fun _ => ⟨left, hleft1, ?_, ?_⟩ }
          events := ?_, reading := hrdg1
        }⟩
        · have ho' : olen o + carryLen s' = cnt.val := by
            rw [ho]; unfold carryLen; dsimp only; rw [hcs, hce]; omega
          simp [contentLen, hnum]; omega
        · intro sp' hsp''
          obtain ⟨h1', h2', -⟩ := hdel.carry_sub sp' hsp''
          refine ⟨held', by rw [hseg1]; exact hseg, h1', ?_⟩
          rw [h2', hce]; omega
        · intro ev hev
          simp only [List.mem_singleton] at hev; subst hev
          refine ⟨by simp [HeadOf], ?_, ?_⟩
          · rintro ⟨t, ht⟩; cases ht
          · intro hi; cases hi
      · dsimp only at hfull; omega
  | .contentOther _ _ hnb _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _
  | .endBody hc .. | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

/-- The end of a body read whole: the message ends. -/
theorem end_step_reads (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} {flip : Prop} (hrd : x.read = Read.Body rd) (hnum : rd.number = m)
    (hdis : rd.discard = false) (hen : e = n) (hroom : x.user.len.val < USER.val) (base : Usize) :
    Ok (rules.Http1.decoded aR aM cB hH kK cC x .EndBody base) fun s' =>
      ∃ es, Pushed x.user s'.user es ∧ ¬ ReadingM m s' ∧ Stops m n e flip False es := by
  intro s' h
  match Http1EngineRuns.decoded_effect aR aM cB hH kK cC x s' .EndBody base h with
  | .endBody _ rd' hrd' hre =>
    rw [hrd] at hrd'; cases hrd'
    obtain ⟨t, es0, es1, hf⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' hre
    have h0 := hf.when_room hdis hroom
    subst h0
    refine ⟨_, hf.user, not_reading m hf.not_body, ?_⟩
    have := stops_end (m := m) (flip := flip) (t := t) (es2 := []) hen hf.benign (by simp)
    rw [hnum]; simpa using this
  | .endOther _ hnb _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _
  | .contentBody _ hc .. | .contentOther _ hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem noflip_of {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : s'.reading.settled = s.reading.settled) : ¬ Flip s s' := by
  rintro ⟨h1, h2⟩
  rw [h, h1] at h2
  cases h2

private theorem step_post_reads (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {m : U64} {n e : Nat} (rd : Receiving)
    (hrd : s.read = Read.Body rd) (hnum : rd.number = m)
    (hto : rd.to_close = false) (hdis : rd.discard = false)
    (hc : s.carry = none) (hroom : s.user.len.val < USER.val)
    (left : Nat)
    (hleft : (∃ l : U64, s.decoder.state = .Length l ∧ left = l.val) ∨
      (s.decoder.state = .Finish ∧ left = 0))
    (hsum : e + left = n)
    {held : Held B} {s0 s1 : Slice U8} {step : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES} {i : Usize} {b3 : Bool}
    (hp : Http1EngineRuns.ReadMsgStepPost aR aM cB hH kK cC s s s' held s0 s1 step d' i b3) :
    ∃ es, Pushed s.user s'.user es ∧ ReadStepOut m n e (Flip s s') False s' es := by
  have hslv := octets_bytes aR held.bytes s0 hp.bytes0
  have htv := tail_len s0 held.at s1 hp.tail
  rcases hleft with ⟨l, hl, rfl⟩ | ⟨hf, rfl⟩
  · have hstep := Http1DecoderBody.step_length _ s1 l hl hp.dec_step
    revert hstep
    simp only [forall_exists_index, and_imp]
    intro hcons hstop hev l' hl' hd1
    have hk1 := Nat.min_le_left s1.length l.val
    have hk2 := Nat.min_le_right s1.length l.val
    generalize hkdef : min s1.length l.val = k at hcons hev hl' hd1 hk1 hk2
    have hb3t : b3 = true := by rw [hp.b3_eq, hstop]; rfl
    have hla := left_after hl' hd1
    cases hp.disp with
    | noneStay hnone _ eq =>
      subst eq
      have hmin : k = 0 := by
        by_contra hm; rw [hev] at hnone; simp [hm] at hnone
      refine ⟨[], Pushed.refl _, keep_out {
        body := ⟨rd, { read := hrd, number := hnum, to_close := hto, discard := hdis }⟩
        started := hb3t
        acct := fun _ => ⟨l.val - k, hla, ?_, ?_⟩
      } rfl⟩
      · simp only [carryLen, hc]; rw [hmin, Nat.sub_zero]; simpa using hsum
      · intro sp hsp; simp only [hc] at hsp; cases hsp
    | noneGaveUp _ hcl _ => rw [hstop] at hcl; cases hcl
    | someEvent ev hev' hdec =>
      have hm0 : k ≠ 0 := by intro hm; rw [hev] at hev'; simp [hm] at hev'
      rw [hev] at hev'; simp only [hm0, ↓reduceIte, Option.some.injEq] at hev'; subst hev'
      have hbnd : held.at.val + step.consumed.val ≤ olen held.bytes := by
        rcases hslv with hs | hs <;> omega
      have hsum' : e + step.consumed.val + (l.val - k) = n := by
        rw [hcons, Nat.add_assoc, Nat.add_sub_cancel' hk2]; exact hsum
      let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
        { s with
          decoder := d', segment := some { held with «at» := i }
          reading := { s.reading with
            started := b3
            again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
      obtain ⟨es, hcp⟩ := content_step_reads aR aM cB hH kK cC s_mid rd hrd hnum hto hdis
        hb3t _ rfl _ _ _ rfl rfl hbnd (l.val - k) hla hsum' hroom s' hdec
      exact ⟨es, hcp.user, Or.inl ⟨hcp.reads, hcp.events, noflip_of (by rw [hcp.reading]), id⟩⟩
  · have hevE := (Http1DecoderBody.step_finish _ s1 hf hp.dec_step).1
    match hp.disp with
    | .noneStay hnone .. | .noneGaveUp hnone .. => rw [hevE] at hnone; cases hnone
    | .someEvent ev hev' hdec =>
      rw [hevE] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
      let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
        { s with
          decoder := d', segment := some { held with «at» := i }
          reading := { s.reading with
            started := b3
            again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
      obtain ⟨es, p, nr, hs⟩ := end_step_reads aR aM cB hH kK cC (m := m) (n := n) (e := e)
        (flip := Flip s s') s_mid rd hrd hnum hdis (by omega) hroom _ s' hdec
      exact ⟨es, p, Or.inr ⟨nr, hs⟩⟩

/-- `read_message` inside a body of known length: the reading goes on, or
the message ends. -/
theorem read_message_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) {m : U64} {n e : Nat}
    (hR : Reads m n e s) (hc : s.carry = none) (hlive : s.connection.live = true)
    (hroom : s.user.len.val < USER.val) :
    Ok (rules.Http1.read_message aR aM cB hH kK cC s) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  obtain ⟨rd, hrb⟩ := hR.body
  have hrd := hrb.read
  have hnum := hrb.number
  have hto := hrb.to_close
  have hdis := hrb.discard
  have hst := hR.started
  obtain ⟨left, hleft, hsum, -⟩ := hR.acct hlive
  have hcl : carryLen s = 0 := by simp [carryLen, hc]
  intro r h
  match Http1EngineRuns.read_message_effect aR aM cB hH kK cC s r.2 r.1 h with
  | .eos _ heos => exact eos_reads aR aM cB hH kK cC s hR hc hlive hroom r heos
  | .released hrel =>
    cases hrel with
    | kept eq => rw [eq]; exact ⟨[], Pushed.refl _, stay_out hR⟩
    | cleared eq =>
      rw [eq]
      refine ⟨[], Pushed.refl _, keep_out {
        body := ⟨rd, { read := hrd, number := hnum, to_close := hto, discard := hdis }⟩
        started := hst
        acct := fun _ => ⟨left, hleft, ?_, ?_⟩
      } rfl⟩
      · simp only [carryLen]; omega
      · intro sp hsp; cases hsp
  | .extra _ hsf _ | .startedServer _ hsf .. | .startedClient _ hsf .. =>
    rw [hst] at hsf; cases hsf
  | .stepped _ _ _ _ _ _ _ _ hp =>
    exact step_post_reads aR aM cB hH kK cC s r.2 rd hrd hnum hto hdis hc hroom left hleft
      (by omega) hp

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
  intro r h
  have g0 : Go s.user s := ⟨g, [], Pushed.refl _, opensAll_nohead (by simp [NoHead])⟩
  cases Http1EngineRuns.receive_effect aR aM cB hH kK cC s r.2 r.1 h with
  | noop _ eq => rw [eq]; exact g0
  | readHead hr _ _ _ hrm =>
    exact read_message_go aR aM cB hH kK cC s (g.carry_body (Or.inl hr)) r hrm
  | readBody _ _ hca _ hrm =>
    exact read_message_go aR aM cB hH kK cC s hca r hrm
  | receiveData rd hrd hca _ hdata =>
    obtain ⟨es, hdg⟩ := receive_data_go aR aM cB hH kK cC s rd r hdata
    refine go_nohead ⟨fun _ => ?_, fun hh => ?_⟩ hdg.user ?_
    · rw [hdg.segment]; exact g.carry_held hca
    · rw [hdg.read, hrd] at hh; rcases hh with hh | hh <;> cases hh
    · intro e he m hm; obtain ⟨o, rfl⟩ := hdg.content e he; simp [HeadOf] at hm
  | pausedEos _ _ heos =>
    obtain ⟨g', es, p, n⟩ := eos_go aR aM cB hH kK cC s g r heos
    exact go_nohead g' p n
  | discardEos _ _ _ heos =>
    obtain ⟨g', es, p, n⟩ := eos_go aR aM cB hH kK cC s g r heos
    exact go_nohead g' p n
  | discardDrop _ _ _ sc hu =>
    exact go_nohead (good_of_carry sc.carry) (Pushed.of_eq hu) (by simp [NoHead])
  | released _ hrel =>
    cases hrel with
    | kept eq => rw [eq]; exact g0
    | cleared eq => rw [eq]; exact go_same rfl

/-- `receive_data` on carried content of a body being read. -/
theorem data_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    {m : U64} {n e : Nat} (hR : Reads m n e s) (hrd : s.read = Read.Body rd)
    (hlive : s.connection.live = true) (hroom : s.user.len.val < USER.val) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  obtain ⟨rd', hrb⟩ := hR.body
  have hrd' := hrb.read
  rw [hrd] at hrd'
  cases hrd'
  have hnum := hrb.number
  have hto := hrb.to_close
  have hdis := hrb.discard
  have hst := hR.started
  obtain ⟨left, hleft, hsum, hcb⟩ := hR.acct hlive
  intro r h
  have hd := receive_data_spec aR aM cB hH kK cC s rd hcb r h
  have hseg1 := hd.segment
  have hdec1 := hd.decoder
  have hrdg1 := hd.reading
  have hrd1 := hd.read
  have hbody : ∃ rd', ReadsBody m r.2 rd' :=
    ⟨rd, { read := hrd1.trans hrd, number := hnum, to_close := hto, discard := hdis }⟩
  have hst1 : r.2.reading.started = true := by rw [hrdg1]; exact hst
  have hleft1 : (∃ l : U64, r.2.decoder.state = .Length l ∧ left = l.val) ∨
      (r.2.decoder.state = .Finish ∧ left = 0) := by rw [hdec1]; exact hleft
  cases hd.outcome with
  | idle hcar p =>
    refine ⟨[], p, keep_out { body := hbody, started := hst1, acct := fun _ => ⟨left, hleft1, ?_, ?_⟩ }
      (by rw [hrdg1])⟩
    · rw [carryLen_eq, hcar, ← carryLen_eq]; exact hsum
    · intro sp' hsp''
      rw [hcar] at hsp''
      obtain ⟨held, hh, h1, h2⟩ := hcb sp' hsp''
      exact ⟨held, by rw [hseg1]; exact hh, h1, h2⟩
  | discarded hd' _ _ => rw [hdis] at hd'; cases hd'
  | delivered sp hdel =>
    rcases hdel.queued with ⟨-, o, p, ho⟩ | ⟨hfull, -⟩
    · obtain ⟨held, hh, -, hle⟩ := hcb sp hdel.carry_was
      refine ⟨_, p, Or.inl ⟨{ body := hbody, started := hst1, acct := fun _ => ⟨left, hleft1, ?_, ?_⟩ }, ?_,
        noflip_of (by rw [hrdg1]), id⟩⟩
      · simp [contentLen, hnum]; omega
      · intro sp' hsp''
        obtain ⟨h1, h2, -⟩ := hdel.carry_sub sp' hsp''
        exact ⟨held, by rw [hseg1]; exact hh, h1, by rw [h2]; exact hle⟩
      · intro ev hev
        simp only [List.mem_singleton] at hev; subst hev
        refine ⟨by simp [HeadOf], ?_, ?_⟩
        · rintro ⟨t, ht⟩; cases ht
        · intro hi; cases hi
    · omega

/-- `receive` while reading `m`'s body of known length. -/
theorem receive_reads (s : Http1 B H K C HEAD LINES PENDING USER WIRE) {m : U64} {n e : Nat}
    (hR : Reads m n e s) (hlive : s.connection.live = true) :
    Ok (rules.Http1.receive aR aM cB hH kK cC s) fun r =>
      ∃ es, Pushed s.user r.2.user es ∧ ReadStepOut m n e (Flip s r.2) False r.2 es := by
  obtain ⟨rd, hrb⟩ := hR.body
  have hrd := hrb.read
  intro r h
  match Http1EngineRuns.receive_effect aR aM cB hH kK cC s r.2 r.1 h with
  | .noop _ eq => rw [eq]; exact ⟨[], Pushed.refl _, stay_out hR⟩
  | .readBody rd' hr' hca hroom hrm =>
    exact read_message_reads aR aM cB hH kK cC s hR hca hlive (by omega) r hrm
  | .receiveData rd' hr' _ hroom hdata =>
    exact data_reads aR aM cB hH kK cC s rd' hR hr' hlive (by omega) r hdata
  | .readHead hr' .. | .pausedEos hr' .. | .discardEos hr' .. | .discardDrop hr' .. =>
    rw [hrd] at hr'; cases hr'
  | .released hr' _ =>
    rcases hr' with hr' | hr' <;> (rw [hrd] at hr'; cases hr')

/-- Postcondition of `receive_step`. -/
structure ReceiveStepPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  good : Good s'
  user : Pushed s.user s'.user es
  opens : ∀ m (len : U64),
    ((Event.RequestHead m ∈ es ∧ ∃ h, Http1.request aR aM cB hH kK cC s' = ok h ∧
        h.kind = .Length len) ∨
     (∃ st ef, Event.ResponseHead m st ef ∈ es ∧ ∃ h, Http1.response aR aM cB hH kK cC s' = ok h ∧
        h.kind = .Length len)) →
    Opens m len.val s' es
  reads : ∀ m n e, Reads m n e s → ReadStepOut m n e (Flip s s') False s' es

theorem receive_step (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s)
    (hlive : s.connection.live = true) :
    Ok (rules.Http1.receive aR aM cB hH kK cC s) fun r =>
      ∃ es, ReceiveStepPost aR aM cB hH kK cC s r.2 es := by
  intro r hr
  obtain ⟨g', es, p, ho⟩ := receive_go aR aM cB hH kK cC s g r hr
  refine ⟨es, { good := g', user := p, opens := ?_, reads := ?_ }⟩
  · intro m len hp
    apply ho m len
    rcases hp with ⟨hm, h, hh_k⟩ | ⟨st, ef, hm, hrest⟩
    · obtain ⟨hh, hk⟩ := hh_k
      rw [http1_request_eq, ok_eq_ok] at hh
      subst hh
      exact Or.inl ⟨hm, hk⟩
    · obtain ⟨h, hh, hk⟩ := hrest
      rw [http1_response_eq, ok_eq_ok] at hh
      subst hh
      exact Or.inr ⟨st, ef, hm, hk⟩
  · intro m n e hR
    obtain ⟨es', p', hout⟩ := receive_reads aR aM cB hH kK cC s hR hlive r hr
    rw [as_pushed_unique p p']
    exact hout

end Http1EngineLengthBody
