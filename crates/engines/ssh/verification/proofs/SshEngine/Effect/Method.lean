import SshEngine.Effect.Reply

/-! # A method packet can cause at most one exchange reply -/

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

theorem Seen.update_exchange (h : Seen read peer chosen first s outs) {x : engine.Exchange B N M}
    (current : s.exchange = some x) (pending : Option N) (received : Bool) :
    Seen read peer chosen first {s with exchange := some {x with pending_dh := pending, received_newkeys := received}} outs := by
  obtain ⟨sent, out, stage⟩ := h
  refine ⟨sent, out.frame rfl rfl, ?_⟩
  have cur : (view s).exchange = some x := current
  cases stage with
  | cold _ _ _ _ _ idle | lists _ _ _ _ idle => simp [cur] at idle
  | stopped closed safe => exact .stopped closed safe
  | free safe => exact .free safe
  | talking holds talk =>
    cases Option.some.inj (talk.current.symm.trans cur)
    exact .talking holds {
      live := talk.live, identified := talk.identified, plain := talk.plain,
      current := rfl, same := talk.same, client := talk.client,
      pending := talk.pending, strict := talk.strict, keys := talk.keys,
      flight := talk.flight.copy rfl rfl }

structure Ready (x : engine.Exchange B N M) (b : Bool) : Prop where
  fresh : x.material = none
  client : x.peer ≠ none
  sent : x.own_sent = b

theorem Seen.method (h : Seen read peer chosen first s outs) {e}
    (live : s.closed = false) (run : engine.Server.receive_dh buf w a s e = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.receive_dh] at run
  obtain ⟨o, ready, check, run⟩ := pair_ok run
  have checked : o = s.exchange ∧ ∀ b, ready = .Ok b →
      ∃ x, s.exchange = some x ∧ Ready x b := by
    cases hx : s.exchange with
    | none =>
      simp only [hx] at check
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp check)
      simp
    | some x =>
      simp only [hx] at check
      obtain ⟨o', r, test, check⟩ := pair_ok check
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp check)
      cases hn : x.negotiated with
      | none =>
        simp only [hn] at test
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp test)
        exact ⟨by rw [← hn], by simp⟩
      | some n =>
        simp only [hn] at test
        obtain ⟨r', choose, test⟩ := bind_ok_inv test
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp test)
        refine ⟨by rw [← hn], ?_⟩
        intro b accepted
        subst r'
        cases mat : x.material <;> cases client : x.peer <;> cases pd : x.pending_dh <;>
          simp [mat, client, pd, core.option.Option.is_some, core.option.Option.is_none] at choose
        refine ⟨x, rfl, ?_⟩
        exact { fresh := mat, client := by simp [client], sent := choose }
  obtain ⟨rfl, allowed⟩ := checked
  cases ready with
  | Err _ => exact h.disconnect live run
  | Ok b =>
    obtain ⟨x, hx, props⟩ := allowed b rfl
    cases b with
    | true => exact h.answer live hx props.sent props.fresh props.client run
    | false =>
      simp only [Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte, hx] at run
      cases Result.ok.injEq.mp run
      exact h.update_exchange hx (some e) x.received_newkeys

end SshEngine.StrictRun
