import SshEngine.Top.StrictRun
import SshEngine.Effect.Ring

/-! # Packets already delivered and packets still in the output ring -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine.StrictRun

variable {B W A N M : Type}

def packets (xs : List (types.TransportOutput B N M)) : List (types.Msg B N) :=
  xs.flatMap (fun x => delivered (some x))

structure AtCut (s : engine.Ssh B W A N M) (outs sent : List (types.Msg B N))
    (n : Nat) (xs : List (types.TransportOutput B N M)) : Prop where
  held : Holds s.output n xs
  fit : s.settings.output_limit.val ≤ n
  sent_eq : sent = outs ++ packets xs

/-- The transcript accounts for committed packets even when the program
has yet to poll. A call to give changes the cut through this list. -/
def Output (s : engine.Ssh B W A N M) (outs sent : List (types.Msg B N)) : Prop :=
  ∃ n xs, AtCut s outs sent n xs

namespace Output

variable {s next : engine.Ssh B W A N M} {outs sent : List (types.Msg B N)}

theorem isPrefix (h : Output s outs sent) : outs <+: sent := by
  obtain ⟨_, xs, cut⟩ := h
  exact ⟨packets xs, cut.sent_eq.symm⟩

theorem frame (h : Output s outs sent) (q : next.output = s.output)
    (limit : next.settings.output_limit = s.settings.output_limit) : Output next outs sent := by
  obtain ⟨n, xs, cut⟩ := h
  exact ⟨n, xs, { held := q.symm ▸ cut.held, fit := limit ▸ cut.fit, sent_eq := cut.sent_eq }⟩

theorem give (h : Output s outs sent) {buf : world.Bytes B} {w : world.World W B N M}
    {a : world.Accounts A B} {out : Option (types.TransportOutput B N M)}
    (call : step.Ssh.give_below buf w a s = ok (out, next)) :
    Output next (outs ++ delivered out) sent := by
  obtain ⟨n, xs, cut⟩ := h
  rw [step.Ssh.give_below] at call
  obtain ⟨⟨result, q⟩, pop, done⟩ := bind_ok_inv call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp done)
  cases xs with
  | nil =>
    rw [cut.held.pop_nil, Result.ok.injEq] at pop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pop
    exact ⟨n, [], { held := cut.held, fit := cut.fit, sent_eq := by simpa [delivered] using cut.sent_eq }⟩
  | cons x rest =>
    obtain ⟨rfl, tail⟩ := cut.held.pop_cons pop
    exact ⟨n, rest, { held := tail, fit := cut.fit, sent_eq := by simpa [packets] using cut.sent_eq }⟩

theorem push (h : Output s outs sent) {item : types.TransportOutput B N M} {added : Bool}
    (limit : next.settings.output_limit = s.settings.output_limit)
    (run : ring.Ring.push s.output item = ok (added, next.output)) :
    Output next outs (sent ++ delivered (some item)) ∨
      (s.settings.output_limit.val ≤ s.output.len.val ∧ Output next outs sent) := by
  obtain ⟨n, xs, cut⟩ := h
  have after := cut.held.push run
  cases added with
  | true =>
    left
    exact ⟨n, xs ++ [item], {
      held := after, fit := limit ▸ cut.fit,
      sent_eq := by rw [cut.sent_eq]; simp [packets] }⟩
  | false =>
    right
    have full := cut.held.count.trans after.1
    refine ⟨by rw [full]; exact cut.fit, ?_⟩
    exact frame ⟨n, xs, cut⟩ after.2 limit

theorem control (h : Output s outs sent) {item : types.TransportOutput B N M} {added : Bool}
    (limit : next.settings.output_limit = s.settings.output_limit)
    (run : ring.Ring.push s.output item = ok (added, next.output))
    (noPacket : delivered (some item) = []) : Output next outs sent := by
  rcases h.push limit run with pushed | ⟨_, same⟩
  · rwa [noPacket, List.append_nil] at pushed
  · exact same

theorem lost (h : Output s outs sent) {q : ring.Ring (types.TransportOutput B N M)}
    (run : ring.Ring.clear s.output = ok q) : Output {s with output := q} outs outs := by
  obtain ⟨n, _, cut⟩ := h
  exact ⟨n, [], { held := cut.held.clear run, fit := cut.fit, sent_eq := by simp [packets] }⟩

end Output
end SshEngine.StrictRun
