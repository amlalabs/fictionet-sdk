import DnsEngine.Effect.Lib.Search
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Record.Resolver.Held

/-! # The queries on a connection that is gone -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

private theorem is_tcp_ok (a : lookup.Attempt) (key : U64) :
    fictionet_engine_dns.Route.is_tcp a.route key = ok (onConnection key a) := by
  rw [route_is_tcp_eq, onConnection]
  cases a.route <;> rfl

/-- The loop of `forget`, with `own` the queries from place `at_` to `count`: those that are not
on the connection go behind the first `kept`. -/
private theorem forget_loop_ok {attempts after : Slice lookup.Attempt} {key : U64}
    {count kept at_ kept' : Usize} {lost lost' : Bool} (below : kept.val ≤ at_.val)
    (few : count.val ≤ attempts.val.length)
    (run : lookup.forget_loop attempts key count kept lost at_ = ok (after, kept', lost')) :
    let own := (attempts.val.take count.val).drop at_.val
    kept'.val ≤ max at_.val count.val ∧ after.val.length = attempts.val.length ∧
      after.val.take kept'.val =
        attempts.val.take kept.val ++ own.filter (!onConnection key ·) ∧
      lost' = own.getLast?.elim lost (onConnection key ·) := by
  intro own
  rw [lookup.forget_loop.eq_def] at run
  by_cases more : at_.val < count.val
  · simp only [show at_ < count by simpa [UScalar.lt_equiv] using more, ↓reduceIte, bind_ok,
      index_eq attempts at_ (by omega), is_tcp_ok] at run
    have own_ : own =
        attempts.val[at_.val] :: (attempts.val.take count.val).drop (at_.val + 1) := by
      rw [show own = _ from List.drop_eq_getElem_cons (by simp; omega)]; simp
    have last {l : List lookup.Attempt} {a : lookup.Attempt} :
        (a :: l).getLast?.elim lost (onConnection key ·) =
          l.getLast?.elim (onConnection key a) (onConnection key ·) := by
      rw [List.getLast?_cons]; cases l.getLast? <;> rfl
    split at run <;> rename_i on
    · obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = at_.val + 1 := by simpa using add_val step
      obtain ⟨most, same, kept_, lost_⟩ := forget_loop_ok (by omega) few run
      rw [own_, last, List.filter_cons_of_neg (by simpa using on), ← step]
      exact ⟨by omega, same, kept_, lost_⟩
    · obtain ⟨moved, writes, run⟩ := bind_ok_inv run
      obtain ⟨more', plus, run⟩ := bind_ok_inv run
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = at_.val + 1 := by simpa using add_val step
      have plus : more'.val = kept.val + 1 := by simpa using add_val plus
      obtain ⟨inside, set⟩ := slice_update_ok writes
      obtain ⟨most, same, kept_, lost_⟩ := forget_loop_ok (by omega) (by simpa [set] using few) run
      have rest : (moved.val.take count.val).drop next.val =
          (attempts.val.take count.val).drop (at_.val + 1) := by
        rw [set, step, List.take_set, List.drop_set_of_lt (by omega)]
      rw [rest] at kept_ lost_
      rw [own_, last, List.filter_cons_of_pos (by simpa using on)]
      refine ⟨by omega, by simpa [set] using same, ?_, lost_⟩
      rw [kept_, plus, set, List.take_add_one, List.take_set_of_le le_rfl,
        List.getElem?_set_self inside]
      simp
  · simp only [show ¬ at_ < count by simpa [UScalar.lt_equiv] using more, ↓reduceIte] at run
    cases ok_inj run
    simp [show own = [] from List.drop_eq_nil_of_le (by simp; omega), below]
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- `forget`: the queries on the connection are in flight no more. -/
theorem forget_ok {row row' : lookup.LookupRow} {attempts after : Slice lookup.Attempt}
    {key now : U64} (few : row.attempts.val ≤ attempts.val.length)
    (run : lookup.forget row attempts key now = ok (row', after)) :
    after.val.length = attempts.val.length ∧ row'.attempts.val ≤ row.attempts.val ∧
      ∀ servers, Held.Forgot now ⟨row, servers, attempts.val.take row.attempts.val⟩
        ⟨row', servers, after.val.take row'.attempts.val⟩ key := by
  obtain ⟨⟨after', count, lost⟩, loops, run⟩ := bind_ok_inv run
  obtain ⟨most, same, kept, lost_⟩ := forget_loop_ok le_rfl few loops
  have all : (attempts.val.take row.attempts.val).drop (0#usize).val =
    attempts.val.take row.attempts.val := by simp
  rw [all] at kept lost_
  have kept : after'.val.take count.val =
      (attempts.val.take row.attempts.val).filter (!onConnection key ·) := by simpa using kept
  have lost_ : lost = (attempts.val.take row.attempts.val).getLast?.any (onConnection key ·) := by
    rw [lost_]; cases (attempts.val.take row.attempts.val).getLast? <;> rfl
  cases lost <;> cases ok_inj run <;>
    exact ⟨same, by simpa using most, fun servers =>
      ⟨count, _, congrArg (Held.mk _ servers) kept, by simp [← lost_]⟩⟩

end DnsResolver
