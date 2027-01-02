import FictionetLayerTcp.Groups.Tcp_owe_with_ts
import TcpLayer.Effect.Tcp.QueueOwed

/-! # `Tcp::owe_with_ts`, the one place proofs read it

Queues a reset for `ends` with per-connection `tos`, `hop_limit`, and
optional RFC 7323 Timestamps option, unless the queue is full. The `Advise`
reply of a passive SYN retry past R1 queues nothing: it raises the host's
advice flag (`Tcp.owe_with_ts_advise`).

`Tcp.owe_with_ts_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.owe_with_ts`. The call queues
the reset on the owed ring through `Tcp::queue_owed`; `OweWithTsRun` names its
outcomes (advice raised, no reset owed, a reset queued or a full ring) through
`QueueOwedRun`, and `owe_with_ts_effect` is the iff.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Whether a reply is the passive SYN retry's `Advise`. -/
def Tcp.replyAdvises : arrive.Reply → Bool
  | .None => false
  | .Advise => true
  | .Reset _ => false
  | .ResetAck _ => false

/-- `Tcp::owe_with_ts` as the translation writes it: the `Advise` reply raises the host's advice
flag; any other queues its reset through `queue_owed`. -/
theorem Tcp.owe_with_ts_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends) (reply : arrive.Reply) (tos : Std.U8) (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val : Std.U32) (ts_ecr : Std.U32) :
    fictionet_layer_tcp.Tcp.owe_with_ts memoryMemoryInst self ends reply tos hop_limit ts_present ts_val ts_ecr =
      (if Tcp.replyAdvises reply then ok { self with advice_owed := true } else (do
      match reply with
      | arrive.Reply.None => ok self
      | arrive.Reply.Advise => ok self
      | arrive.Reply.Reset seq =>
        let (_, self1) ←
          Tcp.queue_owed memoryMemoryInst self
            {
              ends,
              seq,
              ack := 0#u32,
              flags := arrive.RST,
              syn_mss := 0#u16,
              tos,
              hop_limit,
              ts_present,
              ts_val,
              ts_ecr,
              goes_first := false
            }
        ok self1
      | arrive.Reply.ResetAck ack =>
        let i ← lift (arrive.RST ||| arrive.ACK)
        let (_, self1) ←
          Tcp.queue_owed memoryMemoryInst self
            {
              ends,
              seq := 0#u32,
              ack,
              flags := i,
              syn_mss := 0#u16,
              tos,
              hop_limit,
              ts_present,
              ts_val,
              ts_ecr,
              goes_first := false
            }
        ok self1
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := by
  unfold fictionet_layer_tcp.Tcp.owe_with_ts
  cases reply <;> simp only [Tcp.replyAdvises, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The passive SYN retry's `Advise` reply raises the host's advice flag and queues nothing. -/
theorem Tcp.owe_with_ts_advise
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends) (tos : Std.U8) (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val : Std.U32) (ts_ecr : Std.U32) :
    fictionet_layer_tcp.Tcp.owe_with_ts memoryMemoryInst self ends .Advise tos hop_limit ts_present ts_val ts_ecr =
      ok { self with advice_owed := true } := by
  rw [Tcp.owe_with_ts_eq]
  simp only [Tcp.replyAdvises, ↓reduceIte]

/-- A reply that is `Advise` is the retry's. -/
theorem Tcp.replyAdvises_true {reply : arrive.Reply} (advises : Tcp.replyAdvises reply = true) :
    reply = .Advise := by
  cases reply <;> first | rfl | cases advises

/-- A reply other than `Advise` is not the retry's. -/
theorem Tcp.replyAdvises_false {reply : arrive.Reply} (other : reply ≠ .Advise) :
    Tcp.replyAdvises reply = false := by
  cases reply <;> first | rfl | exact absurd rfl other

/-- The reset `owe_with_ts` queues: no MSS option (`syn_mss` is 0). -/
def oweReset (ends : conn.Ends) (seq ack : Std.U32) (flags : Std.U8) (tos : Std.U8)
    (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val ts_ecr : Std.U32) : Owed :=
  { ends, seq, ack, flags, syn_mss := 0#u16, tos, hop_limit, ts_present, ts_val, ts_ecr, goes_first := false }

/-- A run of `Tcp::owe_with_ts`, one constructor per reply. -/
inductive OweWithTsRun {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply) (tos : Std.U8)
    (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val ts_ecr : Std.U32) :
    Tcp M Bf Rn Rw Ow → Prop
  /-- No reset is owed: the host is unchanged. -/
  | none (reply_eq : reply = .None) : OweWithTsRun mem s ends reply tos hop_limit ts_present ts_val ts_ecr s
  /-- The passive SYN retry past R1: the host's advice flag is raised, nothing is queued. -/
  | advise (reply_eq : reply = .Advise) :
      OweWithTsRun mem s ends reply tos hop_limit ts_present ts_val ts_ecr { s with advice_owed := true }
  /-- `<SEQ=seq><CTL=RST>` goes to the owed ring (or the ring is full). -/
  | reset {seq : Std.U32} {r : Bool × Tcp M Bf Rn Rw Ow} (reply_eq : reply = .Reset seq)
      (queue : QueueOwedRun mem s
        (oweReset ends seq 0#u32 arrive.RST tos hop_limit ts_present ts_val ts_ecr) r) :
      OweWithTsRun mem s ends reply tos hop_limit ts_present ts_val ts_ecr r.2
  /-- `<SEQ=0><ACK=ack><CTL=RST,ACK>` goes to the owed ring (or the ring is full). -/
  | resetAck {ack : Std.U32} {r : Bool × Tcp M Bf Rn Rw Ow} (reply_eq : reply = .ResetAck ack)
      (queue : QueueOwedRun mem s
        (oweReset ends 0#u32 ack (arrive.RST ||| arrive.ACK) tos hop_limit ts_present ts_val ts_ecr) r) :
      OweWithTsRun mem s ends reply tos hop_limit ts_present ts_val ts_ecr r.2

/-- The effect lemma of `Tcp::owe_with_ts`. -/
theorem owe_with_ts_effect {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply) (tos : Std.U8)
    (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val ts_ecr : Std.U32) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.owe_with_ts mem s ends reply tos hop_limit ts_present ts_val ts_ecr = ok s' ↔
      OweWithTsRun mem s ends reply tos hop_limit ts_present ts_val ts_ecr s' := by
  rw [Tcp.owe_with_ts_eq]
  constructor
  · intro h
    cases reply with
    | None => cases Library.ok_inj h; exact .none rfl
    | Advise => cases Library.ok_inj h; exact .advise rfl
    | Reset seq =>
      simp only [Tcp.replyAdvises, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨b, s1⟩, hq, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .reset (r := (b, _)) rfl ((queue_owed_effect mem s _ _).mp hq)
    | ResetAck ack =>
      simp only [Tcp.replyAdvises, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨⟨b, s1⟩, hq, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .resetAck (r := (b, _)) rfl ((queue_owed_effect mem s _ _).mp hq)
  · intro run
    cases run with
    | none e => subst e; rfl
    | advise e => subst e; rfl
    | reset e q =>
      subst e
      rename_i r
      have hq := (queue_owed_effect mem s _ r).mpr q
      simp only [oweReset] at hq
      simp only [Tcp.replyAdvises, Bool.false_eq_true, ↓reduceIte, hq, bind_ok]
      cases r
      rfl
    | resetAck e q =>
      subst e
      rename_i r
      have hq := (queue_owed_effect mem s _ r).mpr q
      simp only [oweReset] at hq
      simp only [Tcp.replyAdvises, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hq]
      cases r
      rfl

/-- `owe_with_ts` writes only the owed ring, its length and the advice flag. -/
theorem owe_with_ts_frame {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply} {tos : Std.U8}
    {hop_limit : Option Std.U8} {ts_present : Bool} {ts_val ts_ecr : Std.U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop_limit ts_present ts_val ts_ecr = ok s') :
    ∃ owed len advice, s' = { s with owed := owed, owed_len := len, advice_owed := advice } := by
  rcases (owe_with_ts_effect mem s ends reply tos hop_limit ts_present ts_val ts_ecr s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact ⟨s.owed, s.owed_len, s.advice_owed, rfl⟩
  · exact ⟨s.owed, s.owed_len, true, rfl⟩
  all_goals
    cases q with
    | full => exact ⟨_, s.owed_len, s.advice_owed, rfl⟩
    | queued => exact ⟨_, _, s.advice_owed, rfl⟩

end TcpEffect
