import SshEngine.Effect.After

/-! # What sending the front of the exchange queue can change -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

variable {m : types.Msg B N} {effect : engine.Sent B} {begun : Bool}
    {x : engine.Exchange B N M} {n : Nat} {v : View B N M}

theorem Waiting.take_other (order : Waiting read peer own begun sent (m :: xs))
    (other : Other m) : Waiting read peer own begun (sent ++ [m]) xs := by
  refine ⟨?_, fun item hi => order.eligible item (List.mem_cons_of_mem _ hi), ?_⟩
  · rw [first_append order.absent]
    cases m <;> simp [Other] at other <;> rfl
  · intro strict
    rcases (order.quiet strict).2 with no | ⟨_, k, eq⟩
    · contradiction
    · cases eq
      contradiction

theorem Other.no_effect (other : Other m)
    (sentOf : engine.sent_of buf.corecloneCloneInst m = ok effect) : effect = .Nothing := by
  cases m <;> simp [Other] at other
  all_goals exact (Result.ok.injEq.mp sentOf).symm

theorem Talking.on_queue {q : ring.Ring (types.Msg B N)}
    (talk : Talking read peer own v first sent xs x) :
    Talking read peer own {v with queue := q} first sent xs x :=
  {live := talk.live, identified := talk.identified, plain := talk.plain,
   current := talk.current, same := talk.same, client := talk.client, pending := talk.pending,
   strict := talk.strict, keys := talk.keys, flight := talk.flight}

theorem Talking.started (talk : Talking read peer own (view s) first sent (.Kexinit msg :: xs) x)
    (holds : Holds s.transport_ready n xs)
    (order : Waiting read peer own true sent (.Kexinit msg :: xs))
    (fresh : x.material = none) (same : algorithms read msg = algorithms read own)
    (out : Output s outs (sent ++ [.Kexinit msg]))
    (run : engine.Server.sent_effects buf w a s .Kexinit = ok next) :
    Seen read peer (some own) first next outs := by
  by_cases strict : Strict read peer own
  case neg => exact after_send out (ordinary same order.absent strict) talk.live run
  obtain ⟨rfl, rest⟩ := order.quiet strict
  have nil : xs = [] := by simpa using rest
  subst xs
  have cur : s.exchange = some x := talk.current
  rw [engine.Server.sent_effects, cur] at run
  obtain ⟨pending, o, update, call⟩ := pair_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp update)
  have after : Seen read peer (some own) first
      {s with exchange := some {x with own_sent := true, pending_dh := none}} outs :=
    ⟨_, out.frame rfl rfl, .talking holds {
      live := talk.live, identified := talk.identified, plain := talk.plain,
      current := rfl, same := talk.same, client := talk.client, pending := talk.pending,
      strict := talk.strict, keys := talk.keys, flight := .sent strict rfl fresh }⟩
  simp only [Aeneas.Std.uncurry] at call
  split at call
  · cases Result.ok.injEq.mp call
    exact after
  · exact after.method talk.live call

theorem Talking.reply {key f sig mat}
    (talk : Talking read peer own (view s) first [.Kexinit msg] (.KexdhReply key f sig :: xs) x)
    (holds : Holds s.transport_ready n xs) (strict : Strict read peer own)
    (yes : x.own_sent = true) (material : x.material = some mat)
    (tail : xs = [] ∨ xs = [.Newkeys])
    (out : Output s outs [.Kexinit msg, .KexdhReply key f sig])
    (run : engine.Server.sent_effects buf w a s .KexdhReply = ok next) :
    Seen read peer (some own) first next outs := by
  have cur : s.exchange = some x := talk.current
  rw [engine.Server.sent_effects, cur] at run
  cases Result.ok.injEq.mp run
  exact ⟨_, out.frame rfl rfl, .talking holds {
    live := talk.live, identified := talk.identified, plain := talk.plain,
    current := rfl, same := talk.same, client := talk.client, pending := talk.pending,
    strict := talk.strict, keys := talk.keys, flight := .replied strict yes material tail }⟩

theorem Talking.commit (talk : Talking read peer own (view s) first sent (m :: xs) x)
    (holds : Holds s.transport_ready n xs)
    (out : Output s outs (sent ++ [m]))
    (sentOf : engine.sent_of buf.corecloneCloneInst m = ok effect)
    (run : engine.Server.sent_effects buf w a s effect = ok next) :
    Seen read peer (some own) first next outs := by
  cases talk.flight with
  | waiting no mat order =>
    by_cases other : Other m
    · cases other.no_effect sentOf
      cases Result.ok.injEq.mp run
      exact ⟨_, out, .talking holds {
        live := talk.live, identified := talk.identified, plain := talk.plain,
        current := talk.current, same := talk.same, client := talk.client, pending := talk.pending,
        strict := talk.strict, keys := talk.keys, flight := .waiting no mat (order.take_other other) }⟩
    · obtain ⟨_, msg, rfl, same⟩ := (order.eligible m (by simp)).resolve_left other
      rw [engine.sent_of] at sentOf
      cases Result.ok.injEq.mp sentOf
      exact talk.started holds order mat same out run
  | answered strict yes mat order =>
    cases order with
    | one =>
      rw [engine.sent_of] at sentOf
      cases Result.ok.injEq.mp sentOf
      exact talk.reply holds strict yes mat (.inl rfl) out run
    | both =>
      rw [engine.sent_of] at sentOf
      cases Result.ok.injEq.mp sentOf
      exact talk.reply holds strict yes mat (.inr rfl) out run
  | replied _ _ _ order =>
    rcases order with no | eq
    · contradiction
    cases eq
    rw [engine.sent_of] at sentOf
    cases Result.ok.injEq.mp sentOf
    rw [engine.Server.sent_effects] at run
    exact sent_keys out (switched _ _ _) run

end SshEngine.StrictRun
