import Http1Engine.Top.RetryFinishWith
import Http1Engine.Effect.Rules.RequestAllowed
import Http1Engine.Effect.Rules.EmptyBody

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok uadd_ok)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- Insertion indexes one slot past all pending requests. Reading an
existing request only needs the smaller bound in `PendingFits`. -/
private theorem send_request_iff_fits {r : connection.Rules PENDING}
    (allowed : connection.Rules.request_allowed r = ok true)
    (info : connection.Info) (clean : info.error = none) :
    (∃ number next, connection.Rules.send_request r info = ok (number, next)) ↔
      r.start.val + r.pending.val ≤ Usize.max := by
  obtain ⟨_, _, last, capacity⟩ := request_allowed_true allowed
  have room : ¬ r.pending ≥ PENDING := by scalar_tac
  constructor
  · rintro ⟨_, _, sent⟩
    unfold connection.Rules.send_request at sent
    obtain ⟨_, ran, _⟩ := bind_eq_ok.mp sent
    simp only [connection.Rules.insert, room, ↓reduceIte] at ran
    obtain ⟨_, slot, _⟩ := bind_eq_ok.mp ran
    unfold connection.Rules.slot at slot
    obtain ⟨_, add, _⟩ := bind_eq_ok.mp slot
    have := uadd_ok add
    scalar_tac
  · intro fits
    obtain ⟨sum, add, eq⟩ := Http1Bridge.usize_add_ok r.start r.pending fits
    have index : ∃ i, connection.Rules.slot r r.pending = ok i := by
      unfold connection.Rules.slot
      rw [add, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨_, sub, _⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := sum) (y := PENDING) (by scalar_tac))
        exact ⟨_, sub⟩
    obtain ⟨i, index⟩ := index
    by_cases outside : i ≥ PENDING
    · have ran := (insert_iff _ _ _ _).mpr
        (InsertRun.badSlot (r := r) (info := info) room i index outside rfl rfl)
      exact ⟨none, r, (send_request_iff _ _ _ _).mpr (.none r ran rfl rfl)⟩
    have inside : i.val < r.rows.val.length := by simp; scalar_tac
    obtain ⟨p, inc, _⟩ := Http1Bridge.usize_add_ok r.pending 1#usize (by scalar_tac)
    have lastRead : ∃ j, (if isLast info then r.last + 1#usize else ok r.last) = ok j := by
      split
      · obtain ⟨_, added, _⟩ := Http1Bridge.usize_add_ok r.last 1#usize (by scalar_tac)
        exact ⟨_, added⟩
      · exact ⟨_, rfl⟩
    obtain ⟨_, lastAdd⟩ := lastRead
    have ran := (insert_iff _ _ _ _).mpr
      (InsertRun.noError room i index outside _ (List.getElem?_eq_getElem inside)
        p inc _ lastAdd (by simp [clean]) rfl rfl)
    refine ⟨some r.next_number, _, (send_request_iff _ _ _ _).mpr (.some _ _ ran rfl rfl)⟩

private theorem insert_returns (s : Engine) (number : U64) (head : Option H) :
    ∃ row next, rules.Http1.insert aR aM cB hH kK cC s number head = ok (row, next) := by
  have insert (ex : Exchange H) : ∃ r t,
      fictionet_core.table.Table.insert s.exchanges number ex = ok (r, t) := by
    obtain ⟨r, t, read, _⟩ := TableProofs.insert_spec s.exchanges number ex
    exact ⟨r, t, read⟩
  unfold rules.Http1.insert
  generalize inner : fictionet_core.table.Table.insert s.exchanges number _ = call
  obtain ⟨r, t, read⟩ := insert _
  rw [inner] at read
  rw [read, bind_ok]
  cases r <;> simp only [uncurry_apply_pair, connection.Rules.impl.pending, bind_ok]
  · split <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

private theorem encode_keeps {h line buffer kind wait ctx payload next}
    (ran : rules.Http1.encode_request aR aM cB hH kK cC s h line buffer kind wait ctx =
      ok (payload, next)) : next.rules = s.rules ∧ (RetryQueues s → RetryQueues next) := by
  cases (encode_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp ran
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact ⟨rfl, id⟩

private theorem start_returns (s : Engine) (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait expects empty : Bool) (held : RetryQueues s) :
    ∃ next, (if empty then ok s
      else rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects) = ok next ∧
      RetryQueues next := by
  split
  · exact ⟨_, rfl, held⟩
  · cases wait <;> cases kind <;>
      simp only [rules.Http1.start_request_body, rules.later, Bool.false_eq_true,
        ↓reduceIte, bind_ok, uncurry_apply_pair] <;> exact ⟨_, rfl, held⟩

/-- An encoder refusal returns immediately. A produced request also
needs the addition used to index its pending slot to fit. -/
def RequestEncodingReturns (s : Engine) (h : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext) : Prop :=
  ∃ payload next, rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx =
    ok (payload, next) ∧ (payload ≠ none → s.rules.start.val + s.rules.pending.val ≤ Usize.max)

theorem request_iff_encoded {h line room kind wait ctx facts} (held : RetryQueues s)
    (client : s.server = false) (ready : s.write = .Ready) (read : clientRequestReadOk s.read = true)
    (allow : connection.Rules.request_allowed s.rules = ok true)
    (good : clientRequestBadKind kind = false)
    (found : fields.facts_of hH h = ok facts)
    (can : clientRequestCanSend s facts (emptyBodyVal kind) wait = true) :
    (∃ done next, rules.Http1.client_request aR aM cB hH kK cC s h line room kind wait ctx =
      ok (done, next)) ↔ RequestEncodingReturns aR aM cB hH kK cC s h line room kind wait ctx := by
  constructor
  · rintro ⟨_, _, run⟩
    have encoded {bytes asked traits next info number updated}
        (enc : rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx =
          ok (some (bytes, asked, traits), next))
        (clean : info.error = none)
        (send : connection.Rules.send_request next.rules info = ok (number, updated)) :
        RequestEncodingReturns aR aM cB hH kK cC s h line room kind wait ctx := by
      rw [(encode_keeps aR aM cB hH kK cC enc).1] at send
      exact ⟨_, _, enc, fun _ => (send_request_iff_fits allow info clean).mp ⟨_, _, send⟩⟩
    cases (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run with
    | notReady bad _ => simp [client, ready] at bad
    | badRead _ _ bad _ => simp [read] at bad
    | notAllowed _ _ _ bad _ => simp [allow] at bad
    | badKind _ _ _ _ bad _ => simp [good] at bad
    | guardRefused _ _ _ _ _ _ _ hf he bad _ =>
      rw [found, ok.injEq] at hf
      rw [empty_body_eq, ok.injEq] at he
      simp [← hf, ← he, can] at bad
    | encodeNone =>
      rename_i enc _
      exact ⟨_, _, enc, fun h => False.elim (h rfl)⟩
    | overrun =>
      rename_i enc _ post send _
      exact encoded enc post.error_eq send
    | insertNone =>
      rename_i enc _ post send _ _
      exact encoded enc post.error_eq send
    | sent =>
      rename_i enc _ post send _ _ _ _ _
      exact encoded enc post.error_eq send
  · rintro ⟨payload, next, enc, bound⟩
    have empty := empty_body_eq kind
    cases payload with
    | none =>
      exact ⟨_, _, (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mpr
        (.encodeNone client ready read allow good facts _ next found empty can enc rfl)⟩
    | some payload =>
      obtain ⟨bytes, asked, traits⟩ := payload
      let info := { connection.Info.IDLE with
        asked := asked
        close := facts.connection.close
        received := emptyBodyVal kind
        upgrade := facts.connection.upgrade
        traits := traits
        expect := { connection.Info.IDLE.expect with expects := facts.expects } }
      have post : ClientRequestInfoPost asked facts (emptyBodyVal kind) traits info := by
        constructor <;> simp [info, connection.Info.IDLE]
      obtain ⟨rulesEq, keep⟩ := encode_keeps aR aM cB hH kK cC enc
      obtain ⟨number, rules, send⟩ :=
        (send_request_iff_fits allow info post.error_eq).mpr (bound (by simp))
      rw [← rulesEq] at send
      cases number with
      | none =>
        exact ⟨_, _, (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mpr
          (.overrun client ready read allow good facts _ bytes asked traits next _ info rules
            found empty can enc rfl post send rfl)⟩
      | some n =>
        obtain ⟨row, inserted, ins⟩ := insert_returns aR aM cB hH kK cC { next with rules := rules }
          n (if facts.connection.upgrade then some h else none)
        cases row with
        | none =>
          exact ⟨_, _, (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mpr
            (.insertNone client ready read allow good facts _ bytes asked traits next inserted _ n
              info rules found empty can enc rfl post send ins rfl)⟩
        | some row =>
          have queued := insert_retryQueues aR aM cB hH kK cC (by exact keep held) ins
          let piped := (next.rules.pending != 0#usize) ||
            (match next.read with | .Body _ => true | _ => false)
          let recorded := { inserted with
            history := { inserted.history with pipelined := inserted.history.pipelined || piped } }
          let active := { recorded with last_activity := recorded.now }
          obtain ⟨started, start, valid⟩ := start_returns aR aM cB hH kK cC active n kind wait
            facts.expects (emptyBodyVal kind) queued
          obtain ⟨final, sent⟩ := send_returns aR aM cB hH kK cC valid (.Octets (.Range bytes) false)
          exact ⟨_, _, (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mpr
            (.sent client ready read allow good facts _ bytes asked traits next inserted active started
              final next.rules.pending row n info rules found empty can enc rfl post send ins rfl
              start sent rfl)⟩

end Http1EnginePorts
