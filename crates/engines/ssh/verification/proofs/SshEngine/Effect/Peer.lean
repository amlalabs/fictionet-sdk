import SshEngine.Effect.Method

/-! # Checking the client's first KEXINIT -/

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

structure Checked (read : B → Slice U8) (k : types.KexInit B) (s t : engine.Server B W A N M) : Prop where
  state : t = {s with strict := t.strict, ext_info := t.ext_info}
  strict : ∀ x, s.exchange = some x → s.session_id = none → Strict read k x.own → t.strict = .On

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem checked {k refused}
    (run : engine.Server.first_kexinit_refused buf w a s k = ok (refused, next)) :
    Checked read k s next := by
  rw [engine.Server.first_kexinit_refused] at run
  split at run
  · rename_i some
    cases (Prod.mk.inj (Result.ok.injEq.mp run)).2
    refine ⟨rfl, ?_⟩
    intro _ _ empty
    simp [empty, core.option.Option.is_some] at some
  obtain ⟨mid, test, run⟩ := bind_ok_inv run
  have fixed : next = mid := by
    split at run <;> exact (Prod.mk.inj (Result.ok.injEq.mp run)).2.symm
  subst next
  cases cur : s.exchange with
  | none =>
    rw [engine.Server.first_kexinit, cur] at test
    cases Result.ok.injEq.mp test
    exact ⟨rfl, by simp [cur]⟩
  | some x =>
    obtain ⟨t, eq, modeEq, same⟩ := negotiated buf w a s read hr x cur k
    rw [eq] at test
    cases Result.ok.injEq.mp test
    refine ⟨same, ?_⟩
    intro y hy _ strict
    cases Option.some.inj (hy.symm.trans cur)
    rw [modeEq, show Ssh.strictOf _ _ = .on from strict]
    rfl

theorem Checked.exchange {k}
    (checked : Checked read k s next) : next.exchange = s.exchange := by
  rw [checked.state]

theorem Checked.out {k}
    (checked : Checked read k s next) (h : Output s outs sent) : Output next outs sent := by
  rw [checked.state]
  exact h.frame rfl rfl

theorem Seen.accept {mid : engine.Server B W A N M} {k payload n x}
    (h : Seen read peer chosen first s outs)
    (live : s.closed = false) (arrived : first = none → k = peer)
    (test : Checked read k s mid) (cur : mid.exchange = some x) (empty : x.peer = none)
    (run : engine.Server.accept_kexinit buf w a mid k payload n = ok next) :
    Seen read peer chosen (some peer) next outs := by
  rw [engine.Server.accept_kexinit, cur] at run
  obtain ⟨skip, -, done⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp done
  obtain ⟨sent, out, stage⟩ := h
  refine ⟨sent, (test.out out).frame rfl rfl, ?_⟩
  have current : (view s).exchange = some x := test.exchange.symm.trans cur
  cases stage with
  | cold _ _ _ _ _ idle | lists _ _ _ _ idle => simp [current] at idle
  | stopped closed => exact absurd (show s.closed = true from closed) (by simp [live])
  | free safe => exact .free safe
  | talking holds talk =>
    cases Option.some.inj (talk.current.symm.trans current)
    have absent := talk.client.symm.trans empty
    have packet := arrived absent
    have guard := test.strict _ current (talk.pending absent).1
    rw [test.state]
    exact .talking holds {
      live := talk.live, identified := talk.identified, plain := talk.plain,
      current := rfl, same := talk.same, client := congrArg some packet,
      pending := fun eq => (nomatch eq),
      strict := fun _ strict => guard (by rw [packet, Strict, talk.same]; exact strict),
      keys := talk.keys, flight := talk.flight.copy rfl rfl }

include hr in
theorem Seen.offer {k payload} (h : Seen read peer chosen first s outs)
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    (live : s.closed = false) (id : s.identification_sent = true)
    (arrived : first = none → k = peer)
    (run : engine.Server.receive_kexinit buf w a s k payload = ok next) :
    Seen read peer chosen (some peer) next outs := by
  rw [engine.Server.receive_kexinit] at run
  obtain ⟨t, start, run⟩ := bind_ok_inv run
  have begun : Seen read peer chosen first t outs ∧ t.closed = false := by
    split at start
    · rename_i idle
      have none : s.exchange = none := by
        cases eq : s.exchange <;> simp [eq, core.option.Option.is_none] at idle ⊢
      have ⟨_, out, _⟩ := h
      exact ⟨h.begin copies live id none start, (out.begin start).2.trans live⟩
    · cases Result.ok.injEq.mp start
      exact ⟨h, live⟩
  obtain ⟨refused, mid, check, run⟩ := pair_ok run
  have test := checked hr check
  obtain ⟨before, open_⟩ := begun
  have ⟨sent, out, stage⟩ := before
  have after := test.out out
  cases refused with
  | true => exact stage.close open_ after run
  | false =>
    obtain ⟨o, res, choose, run⟩ := pair_ok run
    have facts : o = mid.exchange ∧ ∀ n, res = .Ok n → ∃ x, mid.exchange = some x ∧ x.peer = none := by
      cases cur : mid.exchange with
      | none =>
        simp only [cur] at choose
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp choose)
        simp
      | some x =>
        simp only [cur] at choose
        obtain ⟨r, testPeer, done⟩ := bind_ok_inv choose
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp done)
        refine ⟨rfl, ?_⟩
        intro n ok
        cases p : x.peer with
        | none => exact ⟨x, rfl, p⟩
        | some _ => simp [core.option.Option.is_some, p, ok] at testPeer
    obtain ⟨rfl, props⟩ := facts
    cases res with
    | Err reason => exact stage.close open_ after run
    | Ok n =>
      obtain ⟨x, cur, fresh⟩ := props n rfl
      exact before.accept (w := w) (a := a) open_ arrived test cur fresh run

end SshEngine.StrictRun
