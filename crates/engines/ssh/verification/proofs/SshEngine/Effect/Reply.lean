import SshEngine.Effect.Above

/-! # The reply and NEWKEYS can only enter the transport ring in order -/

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

theorem Flight.copy {x y : engine.Exchange B N M} (f : Flight read peer own x sent xs)
    (key : y.material = x.material) (sentEq : y.own_sent = x.own_sent) :
    Flight read peer own y sent xs := by
  cases f with
  | waiting no mat ord => exact .waiting (sentEq.trans no) (key.trans mat) ord
  | sent strict yes mat => exact .sent strict (sentEq.trans yes) (key.trans mat)
  | answered strict yes mat ord => exact .answered strict (sentEq.trans yes) (key.trans mat) ord
  | replied strict yes mat ord => exact .replied strict (sentEq.trans yes) (key.trans mat) ord

theorem Holds.pair {n key f sig i j} {q mid after : ring.Ring (types.Msg B N)}
    (held : Holds q n [])
    (one : ring.Ring.push q (.KexdhReply key f sig) = ok (i, mid))
    (two : ring.Ring.push mid .Newkeys = ok (j, after)) :
    ∃ queue, Holds after n queue ∧ Reply key f sig queue := by
  have firstPush := held.push one
  cases i with
  | false =>
    obtain ⟨full, rfl⟩ := firstPush
    have second := held.push two
    cases j with
    | false => exact ⟨[], second.2.symm ▸ held, .dropped⟩
    | true =>
      rw [ite_eq_left rfl] at second
      have bounds := second.fits
      simp at bounds full
      omega
  | true =>
    rw [ite_eq_left rfl] at firstPush
    have second := firstPush.push two
    cases j with
    | false => exact ⟨_, second.2.symm ▸ firstPush, .one⟩
    | true => exact ⟨_, second, .both⟩

theorem Seen.answer (h : Seen read peer chosen first s outs) {x : engine.Exchange B N M} {e}
    (live : s.closed = false) (current : s.exchange = some x)
    (ready : x.own_sent = true) (fresh : x.material = none) (client : x.peer ≠ none)
    (run : engine.Server.answer_dh buf w a s e = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.answer_dh, current] at run
  obtain ⟨reply, -, run⟩ := bind_ok_inv run
  cases reply with
  | Err reason => exact h.disconnect live run
  | Ok r =>
    obtain ⟨i, -, run⟩ := bind_ok_inv run
    obtain ⟨o, ho, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp ho
    obtain ⟨_, mid, one, run⟩ := pair_ok run
    obtain ⟨_, q, two, run⟩ := pair_ok run
    cases Result.ok.injEq.mp run
    obtain ⟨_, out, stage⟩ := h
    refine ⟨_, out.frame rfl rfl, ?_⟩
    have cur : (view s).exchange = some x := current
    cases stage with
    | cold _ _ _ _ _ idle | lists _ _ _ _ idle => simp [cur] at idle
    | stopped closed => have eq : s.closed = true := closed; simp [live] at eq
    | free safe => exact .free safe
    | talking holds talk =>
      cases Option.some.inj (talk.current.symm.trans cur)
      have known : first ≠ none := talk.client ▸ client
      cases talk.flight with
      | waiting no => simp [ready] at no
      | answered _ _ keys | replied _ _ keys => simp [fresh] at keys
      | sent strict _ _ =>
        obtain ⟨_, held, order⟩ := Holds.pair holds one two
        exact .talking held {
          live := talk.live, identified := talk.identified, plain := talk.plain,
          current := rfl, same := talk.same, client := talk.client,
          pending := fun eq => (known eq).elim, strict := talk.strict, keys := talk.keys,
          flight := .answered strict ready rfl order }

end SshEngine.StrictRun
