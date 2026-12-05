module
public import Http1Engine.Lemmas.LengthBody.ReceiveServer
public import Http1Engine.Lemmas.LengthBody.Commands
@[expose] public section

/-! # The rules that read (client side)

Client-side reading postconditions (`ClQs`, `ClientEndedPost`, `ClientFinalPost`,
`ResponseHeadOutcome`, `client_eof_spec`, `client_rejected_spec`, `extra_spec`,
`gave_up_spec`, `response_head_spec`) proved from the pure effect lemmas in
`Effect/Http1/{ReadClient,ReadBody}`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## Kept fields and queued events -/

theorem cl_fr_refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Fr s s :=
  Fr.refl s

theorem cl_fr_trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Fr s s1) (h2 : Fr s1 s2) : Fr s s2 :=
  h1.trans h2

theorem cl_calm_fr {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {es : List (Event B)}
    (h : Calm s s' es) : Fr s s' :=
  Calm.fr h

/-- A call kept the fields `Fr` names and queued only events meeting `P`. -/
def ClQs (P : Event B → Prop) (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  Fr s s' ∧ ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, P e

theorem ClQs.refl (P : Event B → Prop) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    ClQs P s s :=
  ⟨cl_fr_refl s, [], Pushed.refl _, by simp⟩

theorem ClQs.trans {P : Event B → Prop} {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : ClQs P s s1) (h2 : ClQs P s1 s2) : ClQs P s s2 := by
  obtain ⟨f1, e1, p1, b1⟩ := h1
  obtain ⟨f2, e2, p2, b2⟩ := h2
  refine ⟨cl_fr_trans f1 f2, e1 ++ e2, p1.trans p2, ?_⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact b1 e h
  · exact b2 e h

theorem ClQs.mono {P P' : Event B → Prop} {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : ClQs P s s') (w : ∀ e, P e → P' e) : ClQs P' s s' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1, fun e he => w e (h.2.choose_spec.2 e he)⟩

theorem Quiet.clqs {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : Quiet s s') :
    ClQs Benign s s' := by
  obtain ⟨es, c, b⟩ := h
  exact ⟨cl_calm_fr c, es, c.user, b⟩

/-- A record update that keeps the fields `Fr` names and the application queue. -/
theorem ClQs.same {P : Event B → Prop} {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hf : Fr s s') (hu : s'.user = s.user) : ClQs P s s' :=
  ⟨hf, [], hu ▸ Pushed.refl _, by simp⟩

theorem cl_benign_nohead {e : Event B} (hb : Benign e) : ∀ m, ¬ HeadOf m e := by
  intro m hh
  cases e <;> simp_all [HeadOf, Benign]

/-- A push onto a full queue queues nothing. -/
theorem Pushed.cl_full {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    {es : List T} (h : Pushed q q' es) (hf : N.val ≤ q.len.val) : es = [] := by
  rcases h.fits with h | ⟨-, h⟩
  · exact h
  · cases es with
    | nil => rfl
    | cons e es => simp at h; omega

/-! ## The end of the stream and the calls that close -/

/-- Postcondition for a client close that ends reading with events satisfying `P`. -/
structure ClientEndedPost (P : Event B → Prop)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) : Prop where
  fr : Fr s s'
  read : s'.read = Read.Ended
  user : Pushed s.user s'.user es
  events : ∀ e ∈ es, P e

/-- `clientEof`: the requests still waiting are reported incomplete, then
the client closes. -/
theorem client_eof_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.client_eof aR aM cB hH kK cC s) fun s' =>
      ∃ es, ClientEndedPost (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s s' es := by
  intro s' h
  obtain ⟨heof⟩ := Http1EngineRuns.client_eof_effect aR aM cB hH kK cC s s' h
  obtain ⟨es1, hp1, hb1⟩ := heof.user_push
  obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC heof.mid s' heof.close
  have q1 : ClQs (fun e => Benign e ∨ ∃ k, e = Event.Error k Error.Incomplete) s heof.mid :=
    ⟨(Fr.of_rfl).trans (fr_of_sameCore heof.core), es1, hp1, fun e he => Or.inr (hb1 e he)⟩
  obtain ⟨f, es, p, b⟩ := q1.trans (q2.clqs.mono fun e he => Or.inl he)
  exact ⟨es, { fr := f, read := hr, user := p, events := b }⟩

theorem client_rejected_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (framing : Option fictionet_proto_http1.http1.head.FramingError) :
    Ok (rules.Http1.client_rejected aR aM cB hH kK cC s framing) fun s' =>
      ∃ es, ClientEndedPost Benign s s' es := by
  intro s' h
  obtain ⟨hcr⟩ := Http1EngineRuns.client_rejected_effect aR aM cB hH kK cC s s' framing h
  obtain ⟨es1, hp1, hb1⟩ := hcr.user_benign
  obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC hcr.pre.mid s' hcr.pre.close
  have q1 : ClQs Benign s hcr.pre.mid := ⟨fr_of_sameCore hcr.pre.core, es1, hp1, hb1⟩
  obtain ⟨f, es, p, b⟩ := q1.trans q2.clqs
  exact ⟨es, { fr := f, read := hr, user := p, events := b }⟩

theorem extra_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.extra aR aM cB hH kK cC s) fun s' =>
      ∃ es, ClientEndedPost Benign s s' es := by
  intro s' h
  have hcl := Http1EngineRuns.extra_effect aR aM cB hH kK cC s s' h
  obtain ⟨q, hr, -⟩ := close_quiet aR aM cB hH kK cC s s' hcl
  obtain ⟨f, es, p, b⟩ := q.clqs
  exact ⟨es, { fr := f, read := hr, user := p, events := b }⟩

theorem gave_up_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.gave_up aR aM cB hH kK cC s) fun s' =>
      (Fr s s' ∧ s'.read = s.read ∧ Pushed s.user s'.user []) ∨
      ∃ es, ReceiveStopNoHead s s' es := by
  intro s' h
  cases Http1EngineRuns.gave_up_effect aR aM cB hH kK cC s s' h with
  | serverNoop _ eq =>
    subst eq
    exact Or.inl ⟨{ config := rfl, server := rfl, carry := rfl, segment := rfl,
                    decoder := rfl, reading := rfl, below := rfl }, rfl, Pushed.refl _⟩
  | clientOther _ _ eq => subst eq; exact Or.inl ⟨cl_fr_refl _, rfl, Pushed.refl _⟩
  | clientHead _ _ hrej =>
    obtain ⟨es, hcr⟩ := client_rejected_spec aR aM cB hH kK cC s none s' hrej
    exact Or.inr ⟨es, {
      fr := hcr.fr, stopped := Or.inr hcr.read, user := hcr.user
      no_head := fun e he => cl_benign_nohead (hcr.events e he)
    }⟩
  | clientBody _ rd _ hfb =>
    obtain ⟨a, b, c, hf⟩ := fail_body_spec aR aM cB hH kK cC s rd _ _ s' hfb
    refine Or.inr ⟨a ++ b ++ c, {
      fr := hf.fr, stopped := hf.stopped, user := hf.user, no_head := ?_
    }⟩
    intro e he m hh
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact cl_benign_nohead (hf.benign e (List.mem_append_left _ he)) m hh
    · rcases hf.incomplete with rfl | rfl
      · simp at he
      · simp at he; subst he; simp [HeadOf] at hh
    · exact cl_benign_nohead (hf.benign e (List.mem_append_right _ he)) m hh

/-! ## Response heads -/

/-- A response body opened by `client_final`. -/
structure ClientOpenedBody (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (rd : Receiving) : Prop where
  read : s'.read = Read.Body rd
  number_eq : rd.number = number
  to_close_iff : rd.to_close = true ↔ kind = .UntilClose
  not_discard : rd.discard = false

/-- Postcondition of `client_final` (and the final-response branch of `response_head`). -/
structure ClientFinalPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (status : U16) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (a : List (Event B)) (eff : U16) (b : List (Event B)) : Prop where
  fr : Fr s s'
  user : Pushed s.user s'.user (a ++ b)
  before_benign : ∀ e ∈ a, Benign e
  head_and_after : b = [] ∨ ∃ b', b = Event.ResponseHead s.rules.first status eff :: b' ∧
    ∀ e ∈ b', Benign e ∨ e = Event.EndMessage s.rules.first 0#usize
  when_empty : (kind = .None ∨ kind = .Length 0#u64) → ∀ r, s'.read ≠ Read.Body r
  when_body : ¬ (kind = .None ∨ kind = .Length 0#u64) →
    (∀ e ∈ b, ∀ t, e ≠ Event.EndMessage s.rules.first t) ∧
    ∃ rd, ClientOpenedBody s' s.rules.first kind rd

/-- Postcondition of the tail branch of `client_final`. -/
private structure ClientFinalTail (s5 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (first : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (b : Bool)
    (c6 : List (Event B)) : Prop where
  fr : Fr s5 s'
  user : Pushed s5.user s'.user c6
  events : ∀ e ∈ c6, Benign e ∨ e = Event.EndMessage first 0#usize
  when_true : b = true → ∀ r, s'.read ≠ Read.Body r
  when_false : b = false → c6 = [] ∧ ∃ rd, ClientOpenedBody s' first kind rd

/-- Read state produced by an interim or upgrade response head. -/
inductive InterimRead (a b : Read) : Prop where
  | same (h : b = a)
  | paused (h : b = Read.Paused)
  | ended (h : b = Read.Ended)

/-- Outcomes of `response_head`. -/
inductive ResponseHeadOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | idle (hr : s'.read = s.read) (hp : Pushed s.user s'.user [])
  | interim (hlo : 100 ≤ s.decoder.response.status.val)
      (hhi : s.decoder.response.status.val ≤ 199)
      (hr : InterimRead s.read s'.read)
      (es : List (Event B)) (hp : Pushed s.user s'.user es) (hn : NoHead es)
  | tunnel (hk : s.decoder.response.kind = .Tunnel)
      (hr : s'.read = Read.Paused)
      (es : List (Event B)) (hp : Pushed s.user s'.user es)
      (hhead : ∀ e ∈ es, ∀ m, HeadOf m e → m = s.rules.first)
      (hnoreq : ∀ e ∈ es, ∀ k, e ≠ Event.RequestHead k)
  | final (hnt : s.decoder.response.kind ≠ .Tunnel)
      (hni : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199))
      (a : List (Event B)) (eff : U16) (b : List (Event B))
      (hpost : ClientFinalPost s s' s.decoder.response.status s.decoder.response.kind a eff b)

/-- The rule for a response head (`response_head`): the branches the reading
cares about. -/
theorem response_head_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ ResponseHeadOutcome s s' := by
  intro s' h
  cases Http1EngineRuns.client_response_head_general aR aM cB hH kK cC s s' h with
  | idle _ eq => subst eq; exact ⟨cl_fr_refl _, .idle rfl (Pushed.refl _)⟩
  | handled info _ out =>
    cases out with
    | upgrade hu =>
      have hst : s.decoder.response.status.val = 101 := by rw [hu.status_101]; rfl
      have hdm := Http1EngineRuns.drop_oldest_meta aR aM cB hH kK cC _ hu.s1 hu.drop
      have hq1 : ClQs Benign s hu.s2 :=
        ⟨(Fr.refl s).trans (({
          config := hdm.config, server := hdm.server, carry := hdm.carry,
          segment := hdm.segment, decoder := hdm.decoder, reading := hdm.reading,
          below := hdm.below
        } : Fr s hu.s1).trans (fr_of_sameCore hu.core12)),
         hu.push12.es, hdm.user ▸ hu.push12.pushed, hu.push12_benign⟩
      cases hu.tail with
      | handOver hand hho =>
        obtain ⟨q3, hr, -⟩ := hand_over_quiet aR aM cB hH kK cC _ hand s' hho
        obtain ⟨f, es, p, be⟩ := hq1.trans (ClQs.trans (ClQs.same (Fr.of_rfl (s' := { hu.s2 with read := .Paused })) rfl) q3.clqs)
        exact ⟨f, .interim (by omega) (by omega) (.paused hr) es p
          (fun e he => cl_benign_nohead (be e he))⟩
      | pending hand eq =>
        rw [eq]
        obtain ⟨f, es, p, be⟩ := hq1.trans (ClQs.same (Fr.of_rfl (s' := { hu.s2 with read := .Paused, pending_handoff := some hand })) rfl)
        exact ⟨f, .interim (by omega) (by omega) (.paused rfl) es p
          (fun e he => cl_benign_nohead (be e he))⟩
    | invalidUpgrade h101 s1 sc1 hcl hup =>
      have hst : s.decoder.response.status.val = 101 := by rw [h101]; rfl
      obtain ⟨es1, hp1, hb1⟩ := hup
      obtain ⟨q2, hr, -⟩ := close_quiet aR aM cB hH kK cC s1 s' hcl
      have q1 : ClQs Benign s s1 := ⟨fr_of_sameCore sc1, es1, hp1, fun e he => (hb1 e he).2⟩
      obtain ⟨f, es, p, be⟩ := q1.trans q2.clqs
      exact ⟨f, .interim (by omega) (by omega) (.ended hr) es p
        (fun e he => cl_benign_nohead (be e he))⟩
    | interim hi =>
      have q3 : ClQs (fun e => ∀ m, ¬ HeadOf m e) s hi.s3 :=
        ⟨(Fr.of_rfl).trans (fr_of_sameCore hi.core_s3), hi.push_s3.es, hi.push_s3.pushed,
         fun e he => cl_benign_nohead (hi.push_s3_benign e he)⟩
      cases hfc : (hi.faulty || s.decoder.response.connection_close) with
      | true =>
        obtain ⟨hpre⟩ := hi.on_close hfc
        obtain ⟨es4, hp4, hnh4⟩ := hpre.user_non_head
        obtain ⟨q5, hr, -⟩ := close_quiet aR aM cB hH kK cC hpre.mid s' hpre.close
        have q4 : ClQs (fun e => ∀ m, ¬ HeadOf m e) hi.s3 hpre.mid :=
          ⟨fr_of_sameCore hpre.core, es4, hp4, fun e he m => by
            rcases hnh4 e he with hb | ⟨n, rfl⟩
            · exact cl_benign_nohead hb m
            · exact incomplete_nohead n m⟩
        obtain ⟨f, es, p, hn⟩ := q3.trans (q4.trans (q5.clqs.mono fun e he => cl_benign_nohead he))
        exact ⟨f, .interim hi.status_1xx.1 hi.status_1xx.2 (.ended hr) es p hn⟩
      | false =>
        have eq := hi.on_stay hfc
        rw [eq]
        obtain ⟨f, es, p, hn⟩ := q3
        exact ⟨f, .interim hi.status_1xx.1 hi.status_1xx.2 (.same hi.core_s3.read) es p hn⟩
    | tunnel ht =>
      have hdm := Http1EngineRuns.drop_oldest_meta aR aM cB hH kK cC _ ht.s1 ht.drop
      have fr1 : Fr s ht.s1 := {
        config := hdm.config, server := hdm.server, carry := hdm.carry
        segment := hdm.segment, decoder := hdm.decoder, reading := hdm.reading, below := hdm.below
      }
      have q2 : ClQs (fun e => (∀ m, HeadOf m e → m = s.rules.first) ∧
          (∀ k, e ≠ Event.RequestHead k)) s ht.s2 := by
        refine ⟨fr1.trans ((Fr.of_rfl).trans (fr_of_sameCore ht.core12)), ht.push12.es, hdm.user ▸ ht.push12.pushed, ?_⟩
        intro e he
        rcases ht.push12_exact with hnil | hsing
        · rw [hnil] at he; simp at he
        · rw [hsing] at he; simp only [List.mem_singleton] at he; subst he
          exact ⟨fun m hm => by simp only [HeadOf] at hm; exact hm.symm, fun _ hk => by cases hk⟩
      obtain ⟨q3, hr, -⟩ := hand_over_quiet aR aM cB hH kK cC ht.s2 ht.hand s' ht.hand_over
      obtain ⟨f, es, p, hh⟩ := q2.trans (q3.clqs.mono fun e he =>
        ⟨fun m hm => absurd hm (cl_benign_nohead he m),
         fun k hk => by subst hk; simp [Benign] at he⟩)
      exact ⟨f, .tunnel ht.kind_tunnel (hr.trans ht.core12.read) es p
        (fun e he => (hh e he).1) (fun e he => (hh e he).2)⟩
    | final hfin =>
      have hdm := Http1EngineRuns.drop_oldest_meta aR aM cB hH kK cC _ hfin.s1 hfin.drop
      have fr15 : Fr s hfin.s5 := {
        config := hfin.core15.config.trans hdm.config
        server := hfin.core15.server.trans hdm.server
        carry := hfin.core15.carry.trans hdm.carry
        segment := hfin.core15.segment.trans hdm.segment
        decoder := hfin.core15.decoder.trans hdm.decoder
        reading := hfin.core15.reading.trans hdm.reading
        below := hfin.core15.below.trans hdm.below
      }
      have hbk := empty_body_iff hfin.empty_body
      have hto' : hfin.to_cl = true ↔ s.decoder.response.kind = .UntilClose := by
        rw [hfin.to_cl_eq]; cases s.decoder.response.kind <;> simp
      obtain ⟨c6, htail⟩ : ∃ c6, ClientFinalTail hfin.s5 s' s.rules.first
          s.decoder.response.kind hfin.emp c6 := by
        cases hemp : hfin.emp with
        | true =>
          obtain ⟨he⟩ := hfin.on_empty hemp
          obtain ⟨es0, es1, hf⟩ := finish_receive_spec aR aM cB hH kK cC hfin.s5 he.rd 0#usize s' he.finish
          refine ⟨es0 ++ es1, {
            fr := hf.fr, user := hf.user, when_true := fun _ => hf.not_body
            when_false := fun h => by simp at h, events := ?_
          }⟩
          intro e hev
          rcases List.mem_append.mp hev with h1 | h2
          · rcases hf.events with rfl | ⟨-, rfl⟩
            · simp at h1
            · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr (by rw [he.number_eq])
          · exact Or.inl (hf.benign e h2)
        | false =>
          obtain ⟨hb⟩ := hfin.on_body hemp
          have hs' := hb.eq
          exact ⟨[], {
            fr := Eq.subst (motive := fun x => Fr hfin.s5 x) hs'.symm Fr.of_rfl
            user := Eq.subst (motive := fun x => Pushed hfin.s5.user x.user []) hs'.symm
              (Pushed.refl hfin.s5.user)
            events := by simp
            when_true := fun h => by simp at h
            when_false := fun _ => ⟨rfl, hb.rd, {
              read := congrArg Http1.read hs', number_eq := hb.number_eq
              to_close_iff := by rw [hb.to_close_eq]; exact hto', not_discard := hb.discard_eq
            }⟩
          }⟩
      have hpush_all : Pushed s.user s'.user (hfin.es_pre ++ (hfin.es_head ++ hfin.es_post ++ c6)) := by
        have h1 := hdm.user ▸ hfin.push15.pushed
        rw [hfin.push15_split] at h1
        have h2 := h1.trans htail.user
        simpa [List.append_assoc] using h2
      refine ⟨fr15.trans htail.fr, .final hfin.kind_ne_tunnel hfin.not_1xx hfin.es_pre hfin.eff
        (hfin.es_head ++ hfin.es_post ++ c6) {
          fr := fr15.trans htail.fr
          user := hpush_all
          before_benign := fun e he => (hfin.pre_quiet e he).1
          head_and_after := ?_
          when_empty := fun hk => htail.when_true (hbk.mpr hk)
          when_body := ?_
        }⟩
      · rcases hfin.head_cases with ⟨-, hhd⟩ | ⟨hge, hhd⟩
        · rw [hhd]
          exact Or.inr ⟨hfin.es_post ++ c6, by simp, fun e he => by
            rcases List.mem_append.mp he with he | he
            · exact Or.inl (hfin.post_quiet e he).1
            · exact htail.events e he⟩
        · left
          rw [hhd, List.nil_append]
          rcases hpush_all.fits with hnil | ⟨-, hlen⟩
          · rw [hhd, List.nil_append, List.append_eq_nil_iff] at hnil
            exact hnil.2
          · rw [hhd, List.nil_append, List.length_append] at hlen
            have h0 : (hfin.es_post ++ c6).length = 0 := by omega
            exact List.eq_nil_of_length_eq_zero h0
      · intro hk
        have hbf : hfin.emp = false := by
          cases h : hfin.emp
          · rfl
          · exact absurd (hbk.mp h) hk
        obtain ⟨hc6, hrd⟩ := htail.when_false hbf
        subst hc6
        refine ⟨?_, hrd⟩
        intro e he t het
        subst het
        simp only [List.append_nil, List.mem_append] at he
        rcases he with he | he
        · rcases hfin.head_cases with ⟨-, hhd⟩ | ⟨-, hhd⟩ <;> rw [hhd] at he <;> simp at he
        · exact (hfin.post_quiet _ he).1

/-- `response_head` on a client: the statement of `response_head_spec` for
a state with `server = false`; `response_head_spec` holds on every state. -/
theorem cl_response_head_client_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (_hs : s.server = false) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) fun s' =>
      Fr s s' ∧ ResponseHeadOutcome s s' :=
  fun s' h => response_head_spec aR aM cB hH kK cC s s' h

/-- `response_head` never queues a `RequestHead`. -/
theorem response_head_noreq_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s)
      (ClQs (fun e => ∀ k, e ≠ Event.RequestHead k) s) := by
  intro s' h
  obtain ⟨fr, hout⟩ := response_head_spec aR aM cB hH kK cC s s' h
  cases hout with
  | idle _ hp => exact ⟨fr, [], hp, by simp⟩
  | interim _ _ _ es hp hn =>
    exact ⟨fr, es, hp, fun e he k hk => by subst hk; exact hn _ he k (by simp [HeadOf])⟩
  | tunnel _ _ es hp _ hnoreq => exact ⟨fr, es, hp, hnoreq⟩
  | final _ _ a eff b hpost =>
    refine ⟨hpost.fr, a ++ b, hpost.user, fun e he k hk => ?_⟩
    subst hk
    rcases List.mem_append.mp he with ha | hb
    · exact cl_benign_nohead (hpost.before_benign _ ha) k (by simp [HeadOf])
    · rcases hpost.head_and_after with rfl | ⟨b', rfl, hb'⟩
      · simp at hb
      · rcases List.mem_cons.mp hb with h1 | h2
        · cases h1
        · rcases hb' _ h2 with hben | hend
          · exact cl_benign_nohead hben k (by simp [HeadOf])
          · cases hend

end Http1EngineLengthBody
