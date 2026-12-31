import SshEngine.Effect.Receive

/-! # Every input at the packet adapter -/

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

theorem Seen.take_below {T : Type} {convert : core.convert.Into T (step.Below B N)}
    {arg item result now} {ins : List (types.Msg B N)}
    (h : Seen read peer chosen (firstOffer ins) s outs)
    (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    (input : convert.into arg = ok item)
    (run : step.Server.take_below buf w a convert s now arg = ok (result, next))
    (possible : firstOffer (ins ++ received item result) = none ∨
      firstOffer (ins ++ received item result) = some peer) :
    Seen read peer chosen (firstOffer (ins ++ received item result)) next outs := by
  rw [step.Server.take_below] at run
  obtain ⟨_, eq, call⟩ := bind_ok_inv run
  clear run
  cases Result.ok.injEq.mp (eq.symm.trans input)
  cases item with
  | Packet message payload =>
    obtain ⟨enabled, on_, call⟩ := bind_ok_inv call
    cases enabled with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp call)
      simpa only [received, List.append_nil] using h
    | true =>
      obtain ⟨space, -, call⟩ := bind_ok_inv call
      cases space with
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp call)
        simpa only [received, List.append_nil] using h
      | true =>
        obtain ⟨t, -, call⟩ := bind_ok_inv call
        obtain ⟨_, accept, call⟩ := bind_ok_inv call
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp call)
        simp only [received, incoming_eq] at possible ⊢
        have timed : Seen read peer chosen (firstOffer ins) {s with now := t} outs :=
          h.frame rfl rfl rfl
        exact timed.receive hr copies on_ possible accept
  | PeerIdentification =>
    simp only [received, List.append_nil]
    local_frame call
    all_goals exact h.frame rfl rfl rfl
  | InvalidIdentification | TransportError =>
    simp only [received, List.append_nil]
    local_frame call
    all_goals try exact h
    all_goals
      have closed := h.disconnect (after := firstOffer ins)
        (by simp_all only [Bool.not_eq_true]) (by assumption)
      exact closed.frame rfl rfl rfl
  | TransportLost =>
    simp only [received, List.append_nil]
    local_frame call
    have closed := h.lost (by assumption)
    exact closed.frame rfl rfl rfl
  | Transmitted =>
    simp only [received, List.append_nil]
    local_frame call
    all_goals try exact h
    rename_i live _ _ _ _ _ sent
    apply Seen.transmitted _ _ sent
    · exact h.frame rfl rfl rfl
    · exact Bool.eq_false_iff.mpr live

end SshEngine.StrictRun
