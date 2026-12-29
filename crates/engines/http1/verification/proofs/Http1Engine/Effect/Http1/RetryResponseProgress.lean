import Http1Engine.Effect.Http1.RetryRequestSend
import Http1Engine.Effect.Http1.RetryResponseEncoding

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Response

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem decrement (v : Usize) (flag : Bool) :
    ∃ x, (if flag && (v != 0#usize) then v - 1#usize else ok v) = ok x := by
  split
  · rename_i test
    have nonzero : v ≠ 0#usize := by simpa using ((Bool.and_eq_true _ _).mp test).2
    obtain ⟨x, sub, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := v) (y := 1#usize) (by scalar_tac))
    exact ⟨x, sub⟩
  · exact ⟨_, rfl⟩

theorem remove {r : connection.Rules PENDING} {info}
    (first : connection.Rules.oldest r = ok (some info)) :
    ∃ updated, connection.Rules.remove_oldest r = ok updated := by
  cases (oldest_iff _ _).mp first with
  | empty _ eq | badStart _ _ eq => cases eq
  | some busy inside _ _ _ =>
    obtain ⟨errors, decE⟩ := decrement r.errors (core.option.Option.is_some info.error)
    obtain ⟨last, decL⟩ := decrement r.last (isLast info)
    obtain ⟨p, dec, _⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := r.pending) (y := 1#usize) (by scalar_tac))
    obtain ⟨j, inc, _⟩ := Http1Bridge.usize_add_ok r.start 1#usize (by scalar_tac)
    have slot : ∃ i, connection.Rules.slot { r with errors := errors, last := last } 1#usize = ok i := by
      unfold connection.Rules.slot
      simp only [inc, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨_, sub, _⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := j) (y := PENDING) (by scalar_tac))
        exact ⟨_, sub⟩
    obtain ⟨_, step⟩ := slot
    exact ⟨_, (remove_oldest_iff _ _).mpr (.some info first _ decE _ decL _ step p dec rfl)⟩

theorem drop (s : Engine) : ∃ next, rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next := by
  obtain ⟨table, removed, _⟩ := TableProofs.remove_spec s.exchanges s.oldest
  simp only [rules.Http1.drop_oldest, removed, bind_ok, connection.Rules.impl.pending,
    connection.Rules.impl.first, uncurry_apply_pair]
  split
  · obtain ⟨row, found, _⟩ := TableProofs.find_spec Is.Insts.Fictionet_coreTableMatchesU64
      table s.rules.first (fun key => decide (key = s.rules.first)) (fun _ => rfl)
    rw [found, bind_ok]
    cases row <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem start (held : RetryQueues s) (n cl kind allowed bytes) :
    ∃ next, rules.Http1.start_response aR aM cB hH kK cC s n cl kind allowed bytes = ok next := by
  let active := { s with last_activity := s.now }
  let ready := if cl then { active with read := .Discard } else active
  have valid : RetryQueues ready := by unfold ready; split <;> exact held
  obtain ⟨sent, run⟩ := send_returns aR aM cB hH kK cC valid (.Octets bytes false)
  have chose : (if cl then ok { active with read := .Discard } else ok active) = ok ready := by
    cases cl <;> rfl
  simp only [rules.Http1.start_response, rules.Http1.active, bind_ok]
  unfold active at chose
  rw [chose, bind_ok, run, bind_ok, empty_body_eq, bind_ok]
  split
  · split
    · have queued := send_retryQueues aR aM cB hH kK cC valid run
      obtain ⟨mid, half⟩ := half_close_returns aR aM cB hH kK cC queued
      rw [half, bind_ok]
      exact finish_closure_returns aR aM cB hH kK cC (half_close_retryQueues aR aM cB hH kK cC queued half)
    · exact ⟨_, rfl⟩
  · cases kind <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

theorem interim_sent (r : connection.Rules PENDING) (status : U16) (closes : Bool) :
    ∃ next, connection.Rules.interim_sent r status closes = ok next := by
  unfold connection.Rules.interim_sent
  split
  · exact ⟨_, rfl⟩
  · rename_i bad
    have inside : r.start.val < PENDING.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at bad
      have := bad.2
      scalar_tac
    have index (a : Array connection.Info PENDING) :
        ∃ v, Array.index_mut_usize a r.start = ok v := by
      have valid : r.start.val < a.val.length := by simpa using inside
      exact ⟨_, Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _
        (List.getElem?_eq_getElem valid)⟩
    obtain ⟨⟨_, back⟩, read⟩ := index r.rows
    simp only [read, bind_ok, uncurry_apply_pair]
    refine CodecInputProofs.bind_total _ _ (index _) fun p => ?_
    cases p
    exact ⟨_, rfl⟩

end Http1EnginePorts.Response
