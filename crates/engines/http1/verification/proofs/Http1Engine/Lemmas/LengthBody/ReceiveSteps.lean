module
public import Http1Engine.Lemmas.LengthBody.ReceiveClient
public import Http1Engine.Lemmas.LengthBody.OwnWork
public import Http1Engine.Effect.Http1.Decoded
public import Http1Engine.Effect.Http1.EndOfStream
public import Http1Engine.Effect.Http1.Discard
public import Http1Engine.Effect.Http1.MessageReady
public import Http1Engine.Effect.Http1.Readable
public import Http1Engine.Effect.Http1.ReadMessage
public import Http1Engine.Effect.Http1.Receive
public import Http1DecoderBody
import all FictionetEngineHttp1.Groups.Http1_request
import all FictionetEngineHttp1.Groups.Http1_response
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_head
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_response_head
@[expose] public section

/-! # Reading assembly part 1: `decoded`, `gave_up`, and `end_of_stream` (`Go` preservation)

Proved directly from the pure effect lemmas in `Effect/Proto/DecoderHead` and
`Effect/Http1/{ReadBody,ReadDispatch,ReadReceive,ServerLifecycle}`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## Events -/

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

/-- `response_head` on a response framed as a tunnel queues no request head. -/
theorem response_head_tunnel (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (_hk : s.decoder.response.kind = .Tunnel) :
    Ok (rules.Http1.response_head aR aM cB hH kK cC s) (ClQs NoReq s) :=
  response_head_noreq_spec aR aM cB hH kK cC s

/-! ## Small calls -/

/-- `readable` says yes only with six free places in the application queue. -/
theorem readable_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.readable aR aM cB hH kK cC s) fun b =>
      b = true → s.user.len.val + 6 ≤ USER.val := fun _ h hb =>
  Http1EngineRuns.readable_room aR aM cB hH kK cC s (hb ▸ h)

theorem http1_request_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.request aR aM cB hH kK cC s = ok s.decoder.request := by rfl

theorem http1_response_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.response aR aM cB hH kK cC s = ok s.decoder.response := by rfl

theorem release_segment_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Bool) :
    Ok (rules.Http1.release_segment aR aM cB hH kK cC s w) fun r =>
      r.2 = s ∨
        r.2 = { s with segment := none, carry := none, reading.again := false } := fun r h => by
  cases Http1EngineRuns.http1_release_segment_effect aR aM cB hH kK cC s r.2 w r.1 h with
  | kept eq => exact Or.inl eq
  | cleared eq => exact Or.inr eq

theorem discard_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.discard aR aM cB hH kK cC s) fun s' =>
      s'.carry = none ∧ s'.user = s.user := fun s' h => by
  obtain ⟨_, -, sc, hu⟩ := Http1EngineRuns.discard_effect aR aM cB hH kK cC s s' h
  exact ⟨sc.carry, hu⟩

theorem good_of_carry {s : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : s.carry = none) :
    Good s :=
  ⟨fun h' => absurd h h', fun _ => h⟩

/-! ## Stopping lists -/

/-- A first `EndMessage` split of an event list. -/
structure SplitEndPost (m : U64) (l a : List (Event B)) (t : Usize) (b : List (Event B)) : Prop where
  split : l = a ++ Event.EndMessage m t :: b
  before_other : ∀ e ∈ a, Other m e
  after_ok : ∀ e ∈ b, AfterEvent m e

/-- Events that are other or ends of `m`: none an end, or a first end. -/
theorem split_end (m : U64) :
    ∀ (l : List (Event B)), (∀ e ∈ l, Other m e ∨ EndOf m e) →
      (∀ e ∈ l, Other m e) ∨ ∃ a t b, SplitEndPost m l a t b
  | [], _ => Or.inl (by simp)
  | x :: l, h => by
    rcases h x (by simp) with hx | ⟨t, rfl⟩
    · rcases split_end m l (fun e he => h e (by simp [he])) with hl | ⟨a, t, b, hsp⟩
      · exact Or.inl (by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hx
          · exact hl e he)
      · refine Or.inr ⟨x :: a, t, b, {
          split := by rw [hsp.split]; rfl
          before_other := ?_
          after_ok := hsp.after_ok
        }⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hx
        · exact hsp.before_other e he
    · refine Or.inr ⟨[], t, l, { split := rfl, before_other := by simp, after_ok := ?_ }⟩
      intro e he
      rcases h e (by simp [he]) with h1 | h1
      · exact .other h1
      · exact .endMsg h1

/-- After an empty message's head: its end at most, among other events. -/
theorem stops_of_ends {m : U64} {n : Nat} (l : List (Event B)) (hn : n = 0)
    (h : ∀ e ∈ l, Other m e ∨ EndOf m e) : Stops m n 0 False False l := by
  rcases split_end m l h with hl | ⟨a, t, b, hsp⟩
  · exact .other id id hl
  · exact .ended a t b {
      complete := hn.symm
      no_tmo := id
      split := hsp.split
      before_other := hsp.before_other
      after_ok := hsp.after_ok
    }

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

/-- Postcondition of `receive_data` for `Go` preservation. -/
structure ReceiveDataGoPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (es : List (Event B)) : Prop where
  segment : s'.segment = s.segment
  read : s'.read = s.read
  user : Pushed s.user s'.user es
  content : ∀ e ∈ es, ∃ o, e = Event.Content rd.number o

/-- `receive_data` keeps the held segment and `read`, and queues only content. -/
theorem receive_data_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    Ok (rules.Http1.receive_data aR aM cB hH kK cC s rd) fun r =>
      ∃ es, ReceiveDataGoPost s r.2 rd es := by
  intro r h
  cases Http1EngineRuns.receive_data_effect aR aM cB hH kK cC s r.2 rd r.1 h with
  | noop eq =>
    rw [eq]; exact ⟨[], { segment := rfl, read := rfl, user := Pushed.refl _, content := by simp }⟩
  | rulesOnly _ _ eq =>
    rw [eq]; exact ⟨[], { segment := rfl, read := rfl, user := Pushed.refl _, content := by simp }⟩
  | noSegment _ _ hseg _ _ eq =>
    rw [eq]; exact ⟨[], { segment := hseg.symm, read := rfl, user := Pushed.refl _, content := by simp }⟩
  | discarded _ _ _ sc hu =>
    exact ⟨[], { segment := sc.segment, read := sc.read, user := Pushed.of_eq hu, content := by simp }⟩
  | delivered _ _ hd =>
    rcases hd.user_cases with ⟨-, bytes, hp, -⟩ | ⟨-, hp⟩
    · exact ⟨[Event.Content rd.number bytes], {
        segment := hd.core_no_carry.segment, read := hd.core_no_carry.read
        user := hp, content := by simp
      }⟩
    · exact ⟨[], {
        segment := hd.core_no_carry.segment, read := hd.core_no_carry.read
        user := hp, content := by simp
      }⟩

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
    Reads m len.val 0 s' where
  body := ⟨rd, { read := hrd, number := hn, to_close := ht, discard := hd }⟩
  started := hst
  acct := fun _ => ⟨len.val, Or.inl ⟨len, hs, rfl⟩,
    by simp [carryLen, hc], fun sp hsp => by rw [hc] at hsp; cases hsp⟩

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
  intro s' h
  cases Http1EngineRuns.decoded_effect aR aM cB hH kK cC x s' ev base h with
  | reqHead hev hsh =>
    obtain ⟨fr, -, hc2⟩ := server_head_spec aR aM cB hH kK cC _ s' hsh
    have hdec : s'.decoder = x.decoder := fr.decoder
    have g : Good s' := good_of_carry (fr.carry.trans hc)
    rcases hc2 with ⟨-, p⟩ | ⟨es, hq⟩
    · exact go_nohead g p (by simp [NoHead])
    refine ⟨g, es, hq.user, ?_⟩
    intro m len hp
    have hres : ∀ st ef, Event.ResponseHead m st ef ∉ es := by
      intro st ef hm
      rcases hq.prefix_events with hpre | ⟨-, hpre⟩
      · have := hpre.subset hm; simp at this
      · have := hpre.subset hm; simp at this
    rcases hp with ⟨hm, hk⟩ | ⟨st, ef, hm, -⟩
    swap
    · exact absurd hm (hres st ef)
    rw [hdec] at hk
    have hne0 : es ≠ [] := by rintro rfl; simp at hm
    have hc' : s'.carry = none := fr.carry.trans hc
    by_cases he : x.decoder.request.kind = .None ∨ x.decoder.request.kind = .Length 0#u64
    · have h0 := len_zero hk he
      have nr : ¬ ReadingM m s' := not_reading _ (hq.when_empty he)
      have hes : es = [Event.RequestHead x.rules.next_number] ∨
          es = [Event.RequestHead x.rules.next_number, Event.EndMessage x.rules.next_number 0#usize] := by
        rcases hq.prefix_events with hpre | ⟨-, hpre⟩
        · exact Or.inl (prefix_one hpre hne0)
        · exact prefix_two hpre hne0
      rcases hes with rfl | rfl
      · simp only [List.mem_cons, Event.RequestHead.injEq, List.not_mem_nil, or_false] at hm
        subst hm
        exact ⟨[], _, [], {
          split := rfl, is_head := by simp [HeadOf], before_no_head := by simp
          after := Or.inr ⟨nr, stops_of_ends [] h0 (by simp)⟩
        }⟩
      · simp only [List.mem_cons, Event.RequestHead.injEq, reduceCtorEq, List.not_mem_nil,
          or_false] at hm
        subst hm
        exact ⟨[], _, _, {
          split := rfl, is_head := by simp [HeadOf], before_no_head := by simp
          after := Or.inr ⟨nr, stops_of_ends _ h0 (by simp [EndOf])⟩
        }⟩
    · have hn0 := len_ne_zero hk he
      obtain ⟨hst, hstart⟩ := hreq hev len hk hn0
      obtain ⟨rd, hob⟩ := hq.when_body he
      have hes : es = [Event.RequestHead x.rules.next_number] := by
        rcases hq.prefix_events with hpre | ⟨hh, -⟩
        · exact prefix_one hpre hne0
        · exact absurd hh he
      subst hes
      simp only [List.mem_cons, Event.RequestHead.injEq, List.not_mem_nil, or_false] at hm
      subst hm
      exact ⟨[], _, [], {
        split := rfl, is_head := by simp [HeadOf], before_no_head := by simp
        after := Or.inl ⟨by omega,
          reads_open hob.read hob.number_eq hob.not_to_close hob.not_discard
            (by rw [fr.reading]; exact hstart) (by rw [hdec]; exact hst) hc',
          by simp⟩
      }⟩
  | rejHead _ _ hsr =>
    obtain ⟨fr, -, report⟩ := server_rejected_spec aR aM cB hH kK cC _ _ s' hsr
    obtain ⟨_, p, hn⟩ := report
    exact go_nohead (good_of_carry (fr.carry.trans hc)) p hn
  | respHead hev hrh =>
    by_cases hT : x.decoder.response.kind = .Tunnel
    · obtain ⟨fr, es, p, hes⟩ := response_head_tunnel aR aM cB hH kK cC
        { x with head_at := base, visible_fields := none } hT s' hrh
      have hdec : s'.decoder = x.decoder := fr.decoder
      refine ⟨good_of_carry (fr.carry.trans hc), es, p, ?_⟩
      intro m len hp
      exfalso
      rcases hp with ⟨hm, -⟩ | ⟨st, ef, -, hk⟩
      · exact hes _ hm m rfl
      · rw [hdec, hT] at hk; cases hk
    obtain ⟨fr, hc2⟩ := response_head_spec aR aM cB hH kK cC _ s' hrh
    have hdec : s'.decoder = x.decoder := fr.decoder
    have hc' : s'.carry = none := fr.carry.trans hc
    have g := good_of_carry hc'
    match hc2 with
    | .idle _ p => exact go_nohead g p (by simp [NoHead])
    | .interim _ _ _ es p hn => exact go_nohead g p hn
    | .tunnel hk .. => exact absurd hk hT
    | .final _ _ a eff b hpost =>
      refine ⟨g, a ++ b, hpost.user, ?_⟩
      have hma : ∀ m, ∀ e ∈ a, ¬ HeadOf m e := fun m e he => benign_nohead (hpost.before_benign e he) m
      intro m len hp
      rcases hp with ⟨hm, -⟩ | ⟨st, ef, hm, hk⟩
      · exfalso
        rcases List.mem_append.mp hm with hm | hm
        · exact hma m _ hm (by simp [HeadOf])
        · rcases hpost.head_and_after with rfl | ⟨b', rfl, hb'⟩
          · simp at hm
          · rcases List.mem_cons.mp hm with hm | hm
            · cases hm
            · rcases hb' _ hm with h1 | h1
              · exact benign_nohead h1 m (by simp [HeadOf])
              · cases h1
      rw [hdec] at hk
      rcases hpost.head_and_after with rfl | ⟨b', rfl, hb'⟩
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
      · refine ⟨a, _, b', {
          split := rfl, is_head := by simp [HeadOf], before_no_head := hma _
          after := Or.inr ⟨not_reading _ (hpost.when_empty he), ?_⟩
        }⟩
        refine stops_of_ends b' (len_zero hk he) fun e he' => ?_
        rcases hb' e he' with h1 | h1
        · exact Or.inl (as_other_of_benign h1 _)
        · exact Or.inr ⟨_, h1⟩
      · obtain ⟨hnoend, rd, hob⟩ := hpost.when_body he
        have hn0 := len_ne_zero hk he
        obtain ⟨hst, hstart⟩ := hresp hev len hk hn0
        have hto' : rd.to_close = false := by
          cases h2 : rd.to_close
          · rfl
          · have := hob.to_close_iff.mp h2; rw [hk] at this; cases this
        refine ⟨a, _, b', {
          split := rfl, is_head := by simp [HeadOf], before_no_head := hma _
          after := Or.inl ⟨by omega,
            reads_open hob.read hob.number_eq hto' hob.not_discard
              (by rw [fr.reading]; exact hstart) (by rw [hdec]; exact hst) hc',
            ?_⟩
        }⟩
        intro e he'
        rcases hb' e he' with h1 | h1
        · exact as_other_of_benign h1 _
        · exact absurd h1 (hnoend e (List.mem_cons_of_mem _ he') _)
  | rejResp _ _ hcr_call =>
    obtain ⟨es, hcr⟩ := client_rejected_spec aR aM cB hH kK cC _ _ s' hcr_call
    exact go_nohead (good_of_carry (hcr.fr.carry.trans hc)) hcr.user (nohead_benign hcr.events)
  | contentBody _ _ rd hrd _ _ _ _ _ _ _ b h1 =>
    obtain ⟨es, hdg⟩ := receive_data_go aR aM cB hH kK cC _ rd (b, s') h1
    refine go_nohead ⟨fun _ => by rw [hdg.segment]; exact hseg, fun hh => ?_⟩ hdg.user ?_
    · rw [hdg.read] at hh
      rcases hh with hh | hh <;> cases hh
    · intro e he m hm
      obtain ⟨o, rfl⟩ := hdg.content e he
      simp [HeadOf] at hm
  | contentOther _ _ _ eq => subst eq; exact go_same hc
  | endBody _ rd _ hre =>
    obtain ⟨t, es0, es1, hf⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' hre
    refine go_nohead (good_of_carry (hf.fr.carry.trans hc)) hf.user ?_
    intro e he m hm
    rcases List.mem_append.mp he with he | he
    · rcases hf.events with rfl | ⟨-, rfl⟩
      · simp at he
      · simp only [List.mem_singleton] at he; subst he; simp [HeadOf] at hm
    · exact benign_nohead (hf.benign e he) m hm
  | endOther _ _ eq => subst eq; exact go_nohead (good_of_carry hc) (Pushed.refl _) (by simp [NoHead])
  | brokenBody _ _ rd _ hbf_call =>
    obtain ⟨es, hbf⟩ := body_failure_spec aR aM cB hH kK cC _ rd _ s' hbf_call
    exact go_nohead (good_of_carry (hbf.fr.carry.trans hc)) hbf.user hbf.no_head
  | brokenOther _ _ _ eq => subst eq; exact go_same hc

theorem gave_up_go (x : Http1 B H K C HEAD LINES PENDING USER WIRE) (hc : x.carry = none) :
    Ok (rules.Http1.gave_up aR aM cB hH kK cC x) (Go x.user) := by
  intro s' h
  rcases gave_up_spec aR aM cB hH kK cC x s' h with ⟨fr, -, p⟩ | ⟨es, hst⟩
  · exact go_nohead (good_of_carry (fr.carry.trans hc)) p (by simp [NoHead])
  · exact go_nohead (good_of_carry (hst.fr.carry.trans hc)) hst.user hst.no_head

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
  match Http1EngineRuns.decoded_effect aR aM cB hH kK cC y s' ev base h with
  | .endBody _ rd _ hre =>
    obtain ⟨t, es0, es1, hf⟩ := receive_end_spec aR aM cB hH kK cC _ rd s' hre
    refine ⟨(Fr.of_rfl).trans hf.fr, _, hf.user, ?_⟩
    intro e he m hm
    rcases List.mem_append.mp he with he | he
    · rcases hf.events with rfl | ⟨-, rfl⟩
      · simp at he
      · simp only [List.mem_singleton] at he; subst he; simp [HeadOf] at hm
    · exact benign_nohead (hf.benign e he) m hm
  | .endOther _ _ eq => subst eq; exact ⟨Fr.of_rfl, [], Pushed.refl _, by simp [NoHead]⟩
  | .rejHead _ _ hsr =>
    obtain ⟨fr, -, report⟩ := server_rejected_spec aR aM cB hH kK cC _ _ s' hsr
    obtain ⟨es, p, hn⟩ := report
    exact ⟨(Fr.of_rfl).trans fr, es, p, hn⟩
  | .reqHead hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc .. | .contentOther _ hc ..
  | .brokenBody _ hc .. | .brokenOther _ hc .. =>
    rcases hev with hev | ⟨_, hev⟩ <;> rw [hc] at hev <;> cases hev

theorem nohead_append {a b : List (Event B)} (ha : NoHead a) (hb : NoHead b) : NoHead (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ha e he
  · exact hb e he

/-- Intermediate state of `end_of_stream` after flushing the decoder. -/
private structure EosPre (s self1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (es1 : List (Event B)) : Prop where
  carry : self1.carry = s.carry
  segment : self1.segment = s.segment
  user : Pushed s.user self1.user es1
  no_head : NoHead es1

/-- `end_of_stream` keeps the state good and queues no head. -/
theorem eos_go (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (g : Good s) :
    Ok (rules.Http1.end_of_stream aR aM cB hH kK cC s) fun r =>
      Good r.2 ∧ ∃ es, Pushed s.user r.2.user es ∧ NoHead es := by
  intro r h
  cases Http1EngineRuns.end_of_stream_effect aR aM cB hH kK cC s r.2 r.1 h with
  | noop eq => rw [eq]; exact ⟨g, [], Pushed.refl _, by simp [NoHead]⟩
  | ran _ _ _ self1 hdec htail =>
    have k1 : ∃ es1, EosPre s self1 es1 := by
      cases hdec with
      | notStarted _ eq =>
        subst eq
        exact ⟨[], { carry := rfl, segment := rfl, user := Pushed.refl _, no_head := by simp [NoHead] }⟩
      | decNone _ _ _ _ _ eq =>
        subst eq
        exact ⟨[], { carry := rfl, segment := rfl, user := Pushed.refl _, no_head := by simp [NoHead] }⟩
      | decEvent _ step d' hend ev hevs hdec_call =>
        have hev' : ev = .EndBody ∨ ∃ e, ev = .RejectedHead e := by
          cases Http1EngineRuns.end_event s.decoder hend with
          | none h0 => rw [hevs] at h0; cases h0
          | endBody h0 => rw [hevs] at h0; exact Or.inl (Option.some.inj h0)
          | rejectedHead e h0 => rw [hevs] at h0; exact Or.inr ⟨e, Option.some.inj h0⟩
        obtain ⟨fr, es1, p, hn⟩ := decoded_end_go aR aM cB hH kK cC _ ev _ hev' self1 hdec_call
        exact ⟨es1, { carry := fr.carry, segment := fr.segment, user := p, no_head := hn }⟩
    obtain ⟨es1, hpre⟩ := k1
    have fin : ∀ (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) es2, Fr self1 s2 →
        (s2.read = Read.Ended ∨ s2.read = Read.Discard) → Pushed self1.user s2.user es2 →
        NoHead es2 → Good s2 ∧ ∃ es, Pushed s.user s2.user es ∧ NoHead es :=
      fun s2 es2 fr hr p2 n2 =>
        ⟨good_of_kept g (fr.carry.trans hpre.carry) (fr.segment.trans hpre.segment) hr, _,
          hpre.user.trans p2, nohead_append hpre.no_head n2⟩
    cases htail with
    | serverHead _ _ h2 =>
      obtain ⟨fr, hr, p⟩ := server_eof_spec aR aM cB hH kK cC self1 r.2 h2
      exact fin r.2 [] fr (Or.inl hr) p (by simp [NoHead])
    | clientHead _ _ h2 =>
      obtain ⟨es2, hce⟩ := client_eof_spec aR aM cB hH kK cC self1 r.2 h2
      refine fin r.2 es2 hce.fr (Or.inl hce.read) hce.user fun e he m hm => ?_
      rcases hce.events e he with hb | ⟨k, rfl⟩
      · exact benign_nohead hb m hm
      · simp [HeadOf] at hm
    | closeBodyClean rd _ _ _ h2 =>
      obtain ⟨es2, hcb⟩ := close_body_eof_spec aR aM cB hH kK cC self1 rd r.2 h2
      exact fin r.2 es2 hcb.fr hcb.stopped.symm hcb.user hcb.no_head
    | closeBodyBroken rd _ _ _ h2 =>
      obtain ⟨es2, hcb⟩ := close_body_broken_spec aR aM cB hH kK cC self1 rd r.2 h2
      exact fin r.2 es2 hcb.fr hcb.stopped.symm hcb.user hcb.no_head
    | bodyEof rd _ _ h2 =>
      obtain ⟨b, c, hbe⟩ := body_eof_spec aR aM cB hH kK cC self1 rd r.2 h2
      refine fin r.2 _ hbe.fr (Or.inl hbe.read) hbe.user (nohead_append ?_ (nohead_benign hbe.benign))
      rcases hbe.incomplete with rfl | rfl
      · simp [NoHead]
      · intro e he m hm; simp only [List.mem_singleton] at he; subst he; simp [HeadOf] at hm
    | pausedEof _ h2 =>
      obtain ⟨fr, hr, p⟩ := paused_eof_spec aR aM cB hH kK cC self1 r.2 h2
      exact fin r.2 [] fr (Or.inl hr) p (by simp [NoHead])
    | discardEof _ h2 =>
      obtain ⟨es2, hde⟩ := discard_eof_spec aR aM cB hH kK cC self1 r.2 h2
      exact fin r.2 es2 hde.fr (Or.inl hde.read) hde.user (nohead_benign hde.events)
    | endedEof hre eq =>
      rw [eq]
      exact fin self1 [] (cl_fr_refl _) (Or.inl hre) (Pushed.refl _) (by simp [NoHead])

end Http1EngineLengthBody
