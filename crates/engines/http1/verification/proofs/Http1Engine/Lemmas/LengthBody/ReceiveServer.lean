module
public import Http1Engine.Lemmas.LengthBody.Reading
public import Http1Engine.Effect.Rules.Content
public import Http1Engine.Effect.Rules.ContentEnd
public import Http1Engine.Effect.Rules.ContentFailed
public import Http1Engine.Effect.Rules.Process
public import Http1Engine.Effect.Rules.Processed
public import Http1Engine.Effect.Rules.InterimSent
public import Http1Engine.Effect.Rules.FinalAllowed
public import Http1Engine.Effect.Rules.FinalSent
public import Http1Engine.Effect.Rules.UpgradeAllowed
public import Http1Engine.Effect.Rules.TunnelAllowed
public import Http1Engine.Effect.Rules.Owed
public import Http1Engine.Effect.Rules.EmptyBody
public import Http1Engine.Effect.Http1.ServerHead
public import Http1Engine.Effect.Http1.ServerRejected
public import Http1Engine.Effect.Http1.ServerEof
public import Http1Engine.Effect.Http1.ResponseHead
public import Http1Engine.Effect.Http1.ClientRejected
public import Http1Engine.Effect.Http1.ClientEof
public import Http1Engine.Effect.Http1.Extra
public import Http1Engine.Effect.Http1.ReceiveData
public import Http1Engine.Effect.Http1.FailBody
public import Http1Engine.Effect.Http1.FinishReceive
public import Http1Engine.Effect.Http1.ReceiveEnd
public import Http1Engine.Effect.Http1.BodyFailure
public import Http1Engine.Effect.Http1.GaveUp
public import Http1Engine.Effect.Http1.BodyEof
public import Http1Engine.Effect.Http1.CloseBodyEof
public import Http1Engine.Effect.Http1.CloseBodyBroken
public import Http1Engine.Effect.Http1.PausedEof
public import Http1Engine.Effect.Http1.DiscardEof
@[expose] public section

/-! # The rules that read (server side and shared)

Reading-state preservation (`Fr`, `NoHead`, `FinishReceivePost`, `FailBodyPost`,
`ServerHeadQueued`, `ReceiveDataPost`) proved from the pure effect lemmas in
`Effect/Http1/{Bookkeeping,ReadServer,ReadBody}` and `Effect/Rules/`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The fields of the reading state a call kept: all but `read`, the
connection's status and the application queue. -/
structure Fr (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  config : s'.config = s.config
  server : s'.server = s.server
  carry : s'.carry = s.carry
  segment : s'.segment = s.segment
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  below : s'.below = s.below

/-- No head of any message. -/
def NoHead (es : List (Event B)) : Prop := ∀ e ∈ es, ∀ m, ¬ HeadOf m e

theorem Fr.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Fr s s where
  config := rfl
  server := rfl
  carry := rfl
  segment := rfl
  decoder := rfl
  reading := rfl
  below := rfl

theorem Fr.of_rfl {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : s'.config = s.config := by rfl) (h2 : s'.server = s.server := by rfl)
    (h3 : s'.carry = s.carry := by rfl) (h4 : s'.segment = s.segment := by rfl)
    (h5 : s'.decoder = s.decoder := by rfl) (h6 : s'.reading = s.reading := by rfl)
    (h7 : s'.below = s.below := by rfl) : Fr s s' where
  config := h1
  server := h2
  carry := h3
  segment := h4
  decoder := h5
  reading := h6
  below := h7

theorem Fr.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE} (h1 : Fr s s1)
    (h2 : Fr s1 s2) : Fr s s2 where
  config := h2.config.trans h1.config
  server := h2.server.trans h1.server
  carry := h2.carry.trans h1.carry
  segment := h2.segment.trans h1.segment
  decoder := h2.decoder.trans h1.decoder
  reading := h2.reading.trans h1.reading
  below := h2.below.trans h1.below

theorem Calm.fr {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (h : Calm s s' es) : Fr s s' where
  config := h.config
  server := h.server
  carry := h.carry
  segment := h.segment
  decoder := h.decoder
  reading := h.reading
  below := h.below

theorem fr_of_sameCore {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1EngineRuns.SameCore s s') : Fr s s' where
  config := h.config
  server := h.server
  carry := h.carry
  segment := h.segment
  decoder := h.decoder
  reading := h.reading
  below := h.below

/-- `Fr` across a step that starts from a record built from `s`. -/
theorem Fr.pre {s x y : Http1 B H K C HEAD LINES PENDING USER WIRE} (h2 : Fr x y) (h1 : Fr s x) :
    Fr s y := h1.trans h2

theorem Pushed.of_eq {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    (h : q' = q) : Pushed q q' [] := h ▸ Pushed.refl q

theorem benign_nohead {e : Event B} (h : Benign e) (m : U64) : ¬ HeadOf m e := by
  cases e <;> simp_all [Benign, HeadOf]

theorem incomplete_nohead (k m : U64) : ¬ HeadOf m (Event.Error k Error.Incomplete : Event B) := by
  simp [HeadOf]

theorem benign_error {k : U64} {e : fictionet_engine_http1.Error} (h : e ≠ Error.Incomplete) :
    Benign (Event.Error k e : Event B) := by
  cases e <;> simp_all [Benign]

theorem after_request_not_body {c k : Bool} {r : Read} (h : rules.after_request c k = ok r) :
    ∀ x, r ≠ Read.Body x := by
  intro x
  cases Http1EngineRules.after_request_effect c k r h with
  | discard _ hr | paused _ _ hr | head _ _ hr => rw [hr]; simp

theorem empty_body_iff {k : fictionet_proto_http1.http1.head.BodyKind} {e : Bool}
    (h : rules.empty_body k = ok e) : e = true ↔ (k = .None ∨ k = .Length 0#u64) :=
  Http1EngineRules.empty_body_iff k e h

/-- The fields `insert` keeps. -/
structure InsertKeeps (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  fr : Fr s s'
  read : s'.read = s.read
  user : s'.user = s.user
  connection : s'.connection = s.connection

theorem insert_keeps (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s number head) fun p =>
      InsertKeeps s p.2 := by
  intro p h
  obtain ⟨sc, hu⟩ := Http1EngineRuns.http1_insert_sameCore aR aM cB hH kK cC s p.2 number head p.1 h
  exact { fr := (Fr.of_rfl).trans (fr_of_sameCore sc), read := sc.read, user := hu, connection := sc.connection }

/-- The octets a carried span holds. -/
def spanLen : Option fictionet_codec.parse.Span → Nat := Http1EngineRuns.spanLen

theorem carryLen_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    carryLen s = spanLen s.carry := by
  unfold carryLen spanLen Http1EngineRuns.spanLen; cases s.carry <;> rfl

/-- Postcondition of `finish_receive` and `receive_end`. -/
structure FinishReceivePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (trailers : Usize) (es0 es1 : List (Event B)) : Prop where
  fr : Fr s s'
  not_body : ∀ r, s'.read ≠ Read.Body r
  user : Pushed s.user s'.user (es0 ++ es1)
  benign : ∀ e ∈ es1, Benign e
  events : es0 = [] ∨ (rd.discard = false ∧ es0 = [Event.EndMessage rd.number trailers])
  when_room : rd.discard = false → s.user.len.val < USER.val →
    es0 = [Event.EndMessage rd.number trailers]

/-- `finishReceive`: the message is complete, its end queued (unless it is
a discarded one), and `read` moves off the body. -/
theorem finish_receive_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (trailers : Usize) :
    Ok (rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers) fun s' =>
      ∃ es0 es1, FinishReceivePost s s' rd trailers es0 es1 := by
  intro s' h
  obtain ⟨hf⟩ := Http1EngineRuns.finish_receive_effect aR aM cB hH kK cC s s' rd trailers h
  have hr : ∀ x, hf.r_next ≠ Read.Body x := by
    rcases hf.rules_step with ⟨-, -, ⟨heq, -⟩ | ⟨-, heq | har⟩⟩ | ⟨-, -, ⟨-, heq⟩ | ⟨-, heq⟩⟩
    · rw [heq]; simp
    · rw [heq]; simp
    · exact after_request_not_body har
    · rw [heq]; simp
    · rw [heq]; simp
  have hev : hf.es = [] ∨ (rd.discard = false ∧ hf.es = [Event.EndMessage rd.number trailers]) := by
    rcases hf.es_cases with ⟨-, heq⟩ | ⟨hd, ⟨-, heq⟩ | ⟨-, heq⟩⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hd, heq⟩
    · exact Or.inl heq
  have hroom : rd.discard = false → s.user.len.val < USER.val →
      hf.es = [Event.EndMessage rd.number trailers] := by
    intro hd hlt
    rcases hf.es_cases with ⟨hbad, -⟩ | ⟨-, ⟨-, heq⟩ | ⟨hge, -⟩⟩
    · rw [hd] at hbad; cases hbad
    · exact heq
    · omega
  rcases hf.after with ⟨-, -, hcl⟩ | ⟨-, hs'⟩
  · obtain ⟨⟨es1, c, hb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC hf.s1 s' hcl
    exact ⟨hf.es, es1, {
      fr := (Fr.of_rfl).trans ((fr_of_sameCore hf.core1).trans (Calm.fr c))
      not_body := by rw [hre]; simp
      user := hf.push1.trans c.user
      benign := hb
      events := hev
      when_room := hroom
    }⟩
  · rw [hs']
    exact ⟨hf.es, [], {
      fr := (Fr.of_rfl).trans (fr_of_sameCore hf.core1)
      not_body := by rw [hf.core1.read]; exact hr
      user := by simpa using hf.push1
      benign := by simp
      events := hev
      when_room := hroom
    }⟩

theorem receive_end_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.receive_end aR aM cB hH kK cC s rd) fun s' =>
      ∃ t es0 es1, FinishReceivePost s s' rd t es0 es1 := by
  intro s' h
  obtain ⟨s_act, tr, hact, hfr⟩ := Http1EngineRuns.receive_end_effect aR aM cB hH kK cC s s' rd h
  obtain ⟨sc, hu⟩ := Http1EngineRuns.active_core aR aM cB hH kK cC s s_act hact
  obtain ⟨es0, es1, hf⟩ := finish_receive_spec aR aM cB hH kK cC s_act rd tr s' hfr
  exact ⟨tr, es0, es1, {
    fr := (fr_of_sameCore sc).trans hf.fr
    not_body := hf.not_body
    user := hu ▸ hf.user
    benign := hf.benign
    events := hf.events
    when_room := fun hd hlt => hf.when_room hd (hu ▸ hlt)
  }⟩

/-- Postcondition of `fail_body`. -/
structure FailBodyPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (reason : fictionet_engine_http1.Error)
    (a b c : List (Event B)) : Prop where
  fr : Fr s s'
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended
  user : Pushed s.user s'.user (a ++ b ++ c)
  benign : ∀ e ∈ a ++ c, Benign e
  incomplete : b = [] ∨ b = [Event.Error rd.number Error.Incomplete]
  on_incomplete : reason = fictionet_engine_http1.Error.Incomplete → a = [] ∧
    (s.user.len.val < USER.val → b = [Event.Error rd.number Error.Incomplete])

/-- `failBody`: the body cannot be read on; `read` stops, and on `Incomplete`
no benign event comes before the report. -/
theorem fail_body_full (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (reason : fictionet_engine_http1.Error) (status : U16) :
    Ok (rules.Http1.fail_body aR aM cB hH kK cC s rd reason status) fun s' =>
      ∃ a b c, FailBodyPost s s' rd reason a b c := by
  intro s' h
  cases Http1EngineRuns.fail_body_effect aR aM cB hH kK cC s s' rd reason status h with
  | server _ r _ hem =>
    obtain ⟨hc, hrd, -⟩ := emit_spec aR aM cB hH kK cC _ _ s' hem
    rcases hc with ⟨c, -⟩ | ⟨c, hl⟩
    · have f : Fr s s' := (Fr.of_rfl).trans (Calm.fr c)
      by_cases hre : reason = Error.Incomplete
      · subst hre
        exact ⟨[], _, [], {
          fr := f, stopped := Or.inl hrd, user := by simpa using c.user
          benign := by simp, incomplete := Or.inr rfl
          on_incomplete := fun _ => ⟨rfl, fun _ => rfl⟩
        }⟩
      · exact ⟨_, [], [], {
          fr := f, stopped := Or.inl hrd, user := by simpa using c.user
          benign := by simpa using benign_error hre, incomplete := Or.inl rfl
          on_incomplete := fun h => absurd h hre
        }⟩
    · have f : Fr s s' := (Fr.of_rfl).trans (Calm.fr c)
      exact ⟨[], [], [], {
        fr := f, stopped := Or.inl hrd, user := by simpa using c.user
        benign := by simp, incomplete := Or.inl rfl
        on_incomplete := fun _ => ⟨rfl, fun hlt => by simp at hl; omega⟩
      }⟩
  | client _ hc =>
    obtain ⟨⟨cs, cc, cb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC hc.s2 s' hc.close
    have hben_a : ∀ e ∈ hc.es1, Benign e := fun e he => by
      rcases hc.es1_cases with ⟨-, heq⟩ | ⟨hne, ⟨-, heq⟩ | ⟨-, heq⟩⟩
      · rw [heq] at he; simp at he
      · rw [heq] at he; simp only [List.mem_singleton] at he; subst he; exact benign_error hne
      · rw [heq] at he; simp at he
    have hinc_b : hc.es2 = [] ∨ hc.es2 = [Event.Error rd.number Error.Incomplete] := by
      rcases hc.es2_cases with ⟨-, heq⟩ | ⟨-, heq⟩
      · exact Or.inr heq
      · exact Or.inl heq
    have hon : reason = Error.Incomplete → hc.es1 = [] ∧
        (s.user.len.val < USER.val → hc.es2 = [Event.Error rd.number Error.Incomplete]) := by
      intro hri
      have ha : hc.es1 = [] := by
        rcases hc.es1_cases with ⟨-, heq⟩ | ⟨hne, -⟩
        · exact heq
        · exact absurd hri hne
      refine ⟨ha, fun hlt => ?_⟩
      have hu1 : hc.s1.user = s.user := (ha ▸ hc.push1).nil
      rcases hc.es2_cases with ⟨-, heq⟩ | ⟨hge, -⟩
      · exact heq
      · rw [hu1] at hge; omega
    refine ⟨hc.es1, hc.es2, cs, {
      fr := (fr_of_sameCore hc.core1).trans ((fr_of_sameCore hc.core2).trans (Calm.fr cc))
      stopped := Or.inr hre
      user := (hc.push1.trans hc.push2).trans cc.user
      benign := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hben_a e h1
        · exact cb e h2
      incomplete := hinc_b
      on_incomplete := hon
    }⟩

/-- `failBody`: the body cannot be read on; `read` stops, and the message is
reported `Incomplete` (when the reason is that, or on a client), after
benign events at most. -/
theorem fail_body_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (reason : fictionet_engine_http1.Error) (status : U16) :
    Ok (rules.Http1.fail_body aR aM cB hH kK cC s rd reason status) fun s' =>
      ∃ a b c, FailBodyPost s s' rd reason a b c :=
  fail_body_full aR aM cB hH kK cC s rd reason status

/-- Postcondition for a receive step that stops reading and queues no head. -/
structure ReceiveStopNoHead (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  fr : Fr s s'
  stopped : s'.read = Read.Discard ∨ s'.read = Read.Ended
  user : Pushed s.user s'.user es
  no_head : NoHead es

theorem body_failure_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.body_failure aR aM cB hH kK cC s rd error) fun s' =>
      ∃ es, ReceiveStopNoHead s s' es := by
  intro s' h
  obtain ⟨hbf⟩ := Http1EngineRuns.body_failure_effect aR aM cB hH kK cC s s' rd error h
  obtain ⟨a, b, c, hf⟩ := fail_body_full aR aM cB hH kK cC s rd hbf.reason hbf.status s' hbf.fail_body
  refine ⟨a ++ b ++ c, {
    fr := hf.fr, stopped := hf.stopped, user := hf.user, no_head := ?_
  }⟩
  intro e he m
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact benign_nohead (hf.benign e (List.mem_append_left _ he)) m
  · rcases hf.incomplete with rfl | rfl
    · simp at he
    · simp only [List.mem_singleton] at he; subst he; exact incomplete_nohead _ _
  · exact benign_nohead (hf.benign e (List.mem_append_right _ he)) m

/-- Postcondition of `body_eof`. -/
structure BodyEofPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (b c : List (Event B)) : Prop where
  fr : Fr s s'
  read : s'.read = Read.Ended
  user : Pushed s.user s'.user (b ++ c)
  benign : ∀ e ∈ c, Benign e
  incomplete : b = [] ∨ b = [Event.Error rd.number Error.Incomplete]
  when_room : s.user.len.val < USER.val → b = [Event.Error rd.number Error.Incomplete]

/-- `bodyEof`: the stream ended inside a body of a known end. -/
theorem body_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.body_eof aR aM cB hH kK cC s rd) fun s' =>
      ∃ b c, BodyEofPost s s' rd b c := by
  intro s' h
  obtain ⟨s1, h1, hs'⟩ := Http1EngineRuns.body_eof_effect aR aM cB hH kK cC s s' rd h
  subst hs'
  obtain ⟨a, b, c, hf⟩ :=
    fail_body_full aR aM cB hH kK cC s rd Error.Incomplete 400#u16 s1 h1
  obtain ⟨ha, hroom⟩ := hf.on_incomplete rfl
  subst ha
  exact ⟨b, c, {
    fr := hf.fr.trans Fr.of_rfl, read := rfl, user := by simpa using hf.user
    benign := fun e he => hf.benign e (by simpa using he)
    incomplete := hf.incomplete, when_room := hroom
  }⟩

theorem close_body_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.close_body_eof aR aM cB hH kK cC s rd) fun s' =>
      ∃ es, ReceiveStopNoHead s s' es := by
  intro s' h
  obtain ⟨s1, h1, hcl⟩ := Http1EngineRuns.close_body_eof_effect aR aM cB hH kK cC s s' rd h
  obtain ⟨⟨cs, cc, cb⟩, hre, -⟩ := close_quiet aR aM cB hH kK cC s1 s' hcl
  obtain ⟨hc, -, -⟩ := emit_spec aR aM cB hH kK cC _ _ s1 h1
  have hn : ∀ e ∈ cs, ∀ m, ¬ HeadOf m e := fun e he m => benign_nohead (cb e he) m
  rcases hc with ⟨c, -⟩ | ⟨c, -⟩
  · refine ⟨_, {
      fr := (Calm.fr cc).pre ((Calm.fr c).pre Fr.of_rfl)
      stopped := Or.inr hre, user := c.user.trans cc.user, no_head := ?_
    }⟩
    intro e he m
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_singleton] at he; subst he; simp [HeadOf]
    · exact hn e he m
  · refine ⟨_, {
      fr := (Calm.fr cc).pre ((Calm.fr c).pre Fr.of_rfl)
      stopped := Or.inr hre, user := c.user.trans cc.user, no_head := ?_
    }⟩
    intro e he m
    exact hn e (by simpa using he) m

theorem close_body_broken_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.close_body_broken aR aM cB hH kK cC s rd) fun s' =>
      ∃ es, ReceiveStopNoHead s s' es := by
  intro s' h
  have hfb := Http1EngineRuns.close_body_broken_effect aR aM cB hH kK cC s s' rd h
  obtain ⟨a, b, c, hf⟩ := fail_body_full aR aM cB hH kK cC _ rd _ _ s' hfb
  refine ⟨a ++ b ++ c, {
    fr := hf.fr.pre Fr.of_rfl, stopped := hf.stopped, user := hf.user, no_head := ?_
  }⟩
  intro e he m
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact benign_nohead (hf.benign e (List.mem_append_left _ he)) m
  · rcases hf.incomplete with rfl | rfl
    · simp at he
    · simp only [List.mem_singleton] at he; subst he; exact incomplete_nohead _ _
  · exact benign_nohead (hf.benign e (List.mem_append_right _ he)) m

theorem server_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ Pushed s.user s'.user [] := by
  intro s' h
  obtain ⟨r2, -, hs'⟩ := Http1EngineRuns.server_eof_effect aR aM cB hH kK cC s s' h
  subst hs'
  exact ⟨Fr.of_rfl, rfl, Pushed.refl _⟩

theorem paused_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.paused_eof aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.read = Read.Ended ∧ Pushed s.user s'.user [] := by
  intro s' h
  obtain ⟨r2, -, hs'⟩ := Http1EngineRuns.paused_eof_effect aR aM cB hH kK cC s s' h
  subst hs'
  exact ⟨Fr.of_rfl, rfl, Pushed.refl _⟩

/-- Postcondition for a close that ends reading with events satisfying `P`. -/
structure EndedPost (P : Event B → Prop)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) : Prop where
  fr : Fr s s'
  read : s'.read = Read.Ended
  user : Pushed s.user s'.user es
  events : ∀ e ∈ es, P e

theorem discard_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.discard_eof aR aM cB hH kK cC s) fun s' =>
      ∃ es, EndedPost Benign s s' es := by
  intro s' h
  have hfc := Http1EngineRuns.discard_eof_effect aR aM cB hH kK cC s s' h
  obtain ⟨⟨es, c, hb⟩, hr⟩ := finish_closure_quiet aR aM cB hH kK cC _ s' hfc
  refine ⟨es, {
    fr := (Calm.fr c).pre Fr.of_rfl
    read := by rcases hr with ⟨hr, -⟩ | ⟨hr, -⟩ <;> exact hr
    user := c.user, events := hb
  }⟩

theorem server_rejected_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.server_rejected aR aM cB hH kK cC s error) fun s' =>
      Fr s s' ∧ s'.read = Read.Discard ∧
        ∃ es, Pushed s.user s'.user es ∧ NoHead es := by
  intro s' h
  obtain ⟨d, hp⟩ := Http1EngineRuns.server_rejected_full_effect aR aM cB hH kK cC s s' error h
  cases ho : d.o with
  | none =>
    obtain ⟨r_end, -, hs'⟩ := hp.on_none ho
    subst hs'
    refine ⟨Fr.of_rfl, rfl, ?_⟩
    exact ⟨[], Pushed.refl _, by simp [NoHead]⟩
  | some number =>
    obtain ⟨ht⟩ := hp.on_some number ho
    have hk := insert_keeps aR aM cB hH kK cC { s with rules := d.rr } number none
      (ht.o1, ht.s_ins) ht.insert_call
    have keep : Fr ht.s_ins { ht.s_before with read := .Discard } ∧
        ht.s_before.user = ht.s_ins.user := by
      cases ho1 : ht.o1 with
      | none => rw [ht.on_none ho1]; exact ⟨Fr.of_rfl, rfl⟩
      | some row =>
        obtain ⟨hgm⟩ := ht.on_some row ho1
        rw [hgm.eq]
        exact ⟨Fr.of_rfl, rfl⟩
    obtain ⟨sc, es, push, events⟩ := ht.emitted aR aM cB hH kK cC
    have last : Fr { ht.s_before with read := .Discard } s' :=
      Fr.of_rfl sc.config sc.server sc.carry sc.segment sc.decoder sc.reading sc.below
    have user_eq := keep.2.trans hk.user
    refine ⟨((Fr.of_rfl).trans hk.fr).trans (keep.1.trans last), sc.read, ?_⟩
    exact ⟨es, user_eq ▸ push, by rcases events with rfl | rfl <;> simp [NoHead, HeadOf]⟩

/-- A request body opened by `server_head`. -/
structure ServerOpenedBody (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (rd : Receiving) : Prop where
  read : s'.read = Read.Body rd
  number_eq : rd.number = number
  not_to_close : rd.to_close = false
  not_discard : rd.discard = false

/-- Postcondition when `server_head` queues a request head. -/
structure ServerHeadQueued (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es : List (Event B)) : Prop where
  user : Pushed s.user s'.user es
  prefix_events : es <+: [Event.RequestHead s.rules.next_number] ∨
    ((s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) ∧
      es <+: [Event.RequestHead s.rules.next_number,
        Event.EndMessage s.rules.next_number 0#usize])
  when_empty : (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) →
    ∀ r, s'.read ≠ Read.Body r
  when_body : ¬ (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) →
    ∃ rd, ServerOpenedBody s' s.rules.next_number rd

/-- `serverHead`: a request head. Unless the exchange table had no room
(then nothing changes but the table's bookkeeping), the head of request
`next_number` is queued, and its end too when it has no body; `read` opens
the body, or moves to what follows the request. -/
theorem server_head_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ s'.connection.live = s.connection.live ∧
      ((s'.read = s.read ∧ Pushed s.user s'.user []) ∨
       ∃ es, ServerHeadQueued s s' es) := by
  intro s' h
  obtain ⟨d, hp⟩ := Http1EngineRuns.server_head_full_effect aR aM cB hH kK cC s s' h
  have hnum := Http1EngineRules.receive_request_number s.rules d.info (d.o, d.rr) hp.receive_req
  cases ho : d.o with
  | none =>
    have hs' := hp.rules_after_eq.1 ho
    subst hs'
    exact ⟨Fr.of_rfl, rfl, Or.inl ⟨rfl, Pushed.refl _⟩⟩
  | some number =>
    have hn : number = s.rules.next_number := hnum number ho
    subst hn
    obtain ⟨ht⟩ := hp.rules_after_eq.2 _ ho
    have he := empty_body_iff hp.empty_body
    cases ho1 : ht.o1 with
    | none =>
      have hs' := ht.on_none ho1
      rw [hs']
      have hk := insert_keeps aR aM cB hH kK cC { s with rules := d.rr }
        s.rules.next_number none (ht.o1, ht.s_ins) ht.insert_call
      exact ⟨(Fr.of_rfl).trans hk.fr, by rw [hk.connection], Or.inl ⟨hk.read, Pushed.of_eq hk.user⟩⟩
    | some row =>
      obtain ⟨tr⟩ := ht.on_some row ho1
      have hfr : Fr s s' := {
        config := tr.config, server := tr.server, carry := tr.carry, segment := tr.segment
        decoder := tr.decoder, reading := tr.reading, below := tr.below
      }
      have hlive : s'.connection.live = s.connection.live := by rw [tr.connection]
      cases hemp : d.empty with
      | false =>
        have ne : ¬ (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) :=
          fun hh => by have := he.mpr hh; simp_all
        have hes2 : tr.es2 = [] := by
          rcases tr.es2_cases with ⟨hbad, -⟩ | ⟨-, h2⟩
          · rw [hemp] at hbad; cases hbad
          · exact h2
        obtain ⟨hb⟩ := tr.read_body hemp
        refine ⟨hfr, hlive, Or.inr ⟨tr.es1 ++ tr.es2, {
          user := tr.push1.trans tr.push2
          prefix_events := Or.inl (by
            rw [hes2, List.append_nil]
            rcases tr.es1_cases with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [h1])
          when_empty := fun hh => absurd hh ne
          when_body := fun _ => ⟨hb.rd, {
            read := hb.read_eq, number_eq := hb.number_eq
            not_to_close := hb.to_close_eq, not_discard := hb.discard_eq
          }⟩
        }⟩⟩
      | true =>
        have ye : s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64 :=
          he.mp hemp
        have hread : ∀ r, s'.read ≠ Read.Body r := by
          intro r
          cases tr.read_empty hemp with
          | discard _ hr | paused _ _ hr | head _ _ hr => rw [hr]; simp
        refine ⟨hfr, hlive, Or.inr ⟨tr.es1 ++ tr.es2, {
          user := tr.push1.trans tr.push2
          prefix_events := ?_
          when_empty := fun _ => hread
          when_body := fun hh => absurd ye hh
        }⟩⟩
        rcases tr.es2_cases with ⟨-, ⟨hlt4, h2⟩ | ⟨-, h2⟩⟩ | ⟨hbad, -⟩
        · rcases tr.es1_cases with ⟨-, h1⟩ | ⟨hge, h1⟩
          · rw [h1, h2]; exact Or.inr ⟨ye, by simp⟩
          · exfalso
            have hu4 : tr.s4_user = s.user := (h1 ▸ tr.push1).nil
            rw [hu4] at hlt4; omega
        · rcases tr.es1_cases with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1, h2] <;> simp
        · rw [hemp] at hbad; cases hbad

/-- Postcondition of `receive_data` when delivering carried octets. -/
structure ReceiveDataDelivered (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (sp : fictionet_codec.parse.Span) : Prop where
  not_discard : rd.discard = false
  carry_was : s.carry = some sp
  carry_sub : ∀ sp', s'.carry = some sp' → sp'.start.val ≤ sp'.«end».val ∧
    sp'.«end».val = sp.«end».val ∧ sp.start.val ≤ sp'.start.val
  queued : (s.user.len.val < USER.val ∧ ∃ o, Pushed s.user s'.user [Event.Content rd.number o] ∧
      olen o + carryLen s' = carryLen s) ∨
    (USER.val ≤ s.user.len.val ∧ Pushed s.user s'.user [])

/-- Outcome of `receive_data` on the carried span and user queue. -/
inductive ReceiveDataResult (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) : Prop where
  | idle (hcarry : s'.carry = s.carry) (huser : Pushed s.user s'.user [])
  | discarded (hd : rd.discard = true) (hcarry : s'.carry = none) (huser : Pushed s.user s'.user [])
  | delivered (sp : fictionet_codec.parse.Span) (hdel : ReceiveDataDelivered s s' rd sp)

/-- Postcondition of `receive_data`. -/
structure ReceiveDataPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) : Prop where
  config : s'.config = s.config
  server : s'.server = s.server
  segment : s'.segment = s.segment
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  below : s'.below = s.below
  read : s'.read = s.read
  connection : s'.connection = s.connection
  outcome : ReceiveDataResult s s' rd

/-- `receiveData`: the carried content, in the cut that fits the application
queue. -/
theorem receive_data_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (hc : ∀ sp, s.carry = some sp → ∃ held, s.segment = some held ∧
      sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ olen held.bytes) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      ReceiveDataPost s r.2 rd := by
  intro r h
  cases Http1EngineRuns.receive_data_effect aR aM cB hH kK cC s r.2 rd r.1 h with
  | noop eq =>
    rw [eq]
    exact {
      config := rfl, server := rfl, segment := rfl, decoder := rfl
      reading := rfl, below := rfl, read := rfl, connection := rfl
      outcome := .idle rfl (Pushed.refl _)
    }
  | rulesOnly r1 _ eq =>
    rw [eq]
    exact {
      config := rfl, server := rfl, segment := rfl, decoder := rfl
      reading := rfl, below := rfl, read := rfl, connection := rfl
      outcome := .idle rfl (Pushed.refl _)
    }
  | noSegment span hca hseg _ _ _ =>
    obtain ⟨held, hsh, -⟩ := hc span hca
    rw [hseg] at hsh; cases hsh
  | discarded hd r1 _ sc hu =>
    exact {
      config := sc.config, server := sc.server, segment := sc.segment, decoder := sc.decoder
      reading := sc.reading, below := sc.below, read := sc.read, connection := sc.connection
      outcome := .discarded hd sc.carry (Pushed.of_eq hu)
    }
  | delivered span r1 hdel =>
    have hlen_s : carryLen s = span.«end».val - span.start.val := by
      rw [carryLen_eq, hdel.carry_was]; rfl
    refine {
      config := hdel.core_no_carry.config, server := hdel.core_no_carry.server
      segment := hdel.core_no_carry.segment, decoder := hdel.core_no_carry.decoder
      reading := hdel.core_no_carry.reading, below := hdel.core_no_carry.below
      read := hdel.core_no_carry.read, connection := hdel.core_no_carry.connection
      outcome := .delivered span {
        not_discard := hdel.not_discard
        carry_was := hdel.carry_was
        carry_sub := hdel.carry_sub
        queued := ?_
      }
    }
    rcases hdel.user_cases with ⟨hlt, bytes, hp, hlen_eq⟩ | ⟨hge, hp⟩
    · obtain ⟨held, hseg, hse, hel⟩ := hc span hdel.carry_was
      refine Or.inl ⟨hlt, bytes, hp, ?_⟩
      rw [hlen_s, carryLen_eq]
      exact hlen_eq held hseg hse hel
    · exact Or.inr ⟨hge, hp⟩

end Http1EngineLengthBody
