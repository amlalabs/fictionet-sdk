import TcpEngineRefines.Basic

/-! # The translated engine's outputs against `EngineStep`'s drains

The engine's notice queue and IP queue hold, oldest first, the spec
engine's `userQueue` and `ipQueue`: a translated queue holding `xs`
(`QueueProofs.Holds`) stands for the spec queue `xs.map m`, where `m` is
the meaning of one item. The theorems hold for every meaning `m`, so they
need no commitment yet to how a buffer's octets or a segment's options
are read.

`drainUser_refines` and `drainIp_refines` are whole transitions of the
spec, for every state: one translated pull is `EngineStep.drainUser`
(`drainIp`), gives the spec's observation, leaves the queue holding the
spec's remaining queue, and changes no other part of the engine.
`holds_user_spec` and `holds_ip_spec` are the outlets' `Holds`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (asMut : core.convert.AsMut B (Slice U8))
  (clone : core.clone.Clone B) (services : types.Services S B)

/-- One pull of the application's notices is `EngineStep.drainUser`. -/
theorem drainUser_refines (src : TcpSpec.IssSource)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (e : TcpSpec.Engine) (m : types.Notice B → TcpSpec.Effect) (xs : List (types.Notice B))
    (held : QueueProofs.Holds s.user xs) (related : e.userQueue = xs.map m) :
    ∃ o s', TcpConnection.Insts.Fictionet_coreSourceUpNotice.next asRef asMut clone services s = ok (o, s') ∧
      o = xs.head? ∧ s' = { s with user := s'.user } ∧ QueueProofs.Holds s'.user xs.tail ∧
      TcpSpec.EngineStep src e .drainUser (.user (o.map m)) { e with userQueue := xs.tail.map m } ∧
      ({ e with userQueue := xs.tail.map m } : TcpSpec.Engine).userQueue = e.userQueue.drop 1 := by
  obtain ⟨q', popped, held'⟩ := QueueProofs.pop_spec s.user xs held
  have drop : (xs.map m).drop 1 = xs.tail.map m := by cases xs <;> rfl
  have head : (xs.map m).head? = xs.head?.map m := by cases xs <;> rfl
  have step := TcpSpec.EngineStep.drainUser (src := src) e
  rw [related, head, drop] at step
  refine ⟨xs.head?, { s with user := q' }, ?_, rfl, rfl, held', step, ?_⟩
  · unfold TcpConnection.Insts.Fictionet_coreSourceUpNotice.next
    rw [popped]
    cases xs <;> simp
  · rw [related, drop]

/-- One pull of the requests for IP is `EngineStep.drainIp`. -/
theorem drainIp_refines (src : TcpSpec.IssSource)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (e : TcpSpec.Engine) (m : types.IpOutput B → TcpSpec.IpOutput) (xs : List (types.IpOutput B))
    (held : QueueProofs.Holds s.ip xs) (related : e.ipQueue = xs.map m) :
    ∃ o s', TcpConnection.Insts.Fictionet_coreSourceDownIpOutput.next asRef asMut clone services s = ok (o, s') ∧
      o = xs.head? ∧ s' = { s with ip := s'.ip } ∧ QueueProofs.Holds s'.ip xs.tail ∧
      TcpSpec.EngineStep src e .drainIp (.ip (o.map m)) { e with ipQueue := xs.tail.map m } ∧
      ({ e with ipQueue := xs.tail.map m } : TcpSpec.Engine).ipQueue = e.ipQueue.drop 1 := by
  obtain ⟨q', popped, held'⟩ := QueueProofs.pop_spec s.ip xs held
  have drop : (xs.map m).drop 1 = xs.tail.map m := by cases xs <;> rfl
  have head : (xs.map m).head? = xs.head?.map m := by cases xs <;> rfl
  have step := TcpSpec.EngineStep.drainIp (src := src) e
  rw [related, head, drop] at step
  refine ⟨xs.head?, { s with ip := q' }, ?_, rfl, rfl, held', step, ?_⟩
  · unfold TcpConnection.Insts.Fictionet_coreSourceDownIpOutput.next
    rw [popped]
    cases xs <;> simp
  · rw [related, drop]

/-- The notices outlet holds an item exactly when the spec's user queue
is nonempty. -/
theorem holds_user_spec (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (e : TcpSpec.Engine) (m : types.Notice B → TcpSpec.Effect) (xs : List (types.Notice B))
    (held : QueueProofs.Holds s.user xs) (related : e.userQueue = xs.map m) :
    ∃ r, TcpConnection.Insts.Fictionet_coreHoldsUpNotice.holds asRef asMut clone services s = ok r ∧
      (r = true ↔ e.userQueue ≠ []) := by
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · unfold TcpConnection.Insts.Fictionet_coreHoldsUpNotice.holds
    rw [QueueProofs.is_empty_spec s.user xs held]
    cases xs <;> simp
  · rw [related]; cases xs <;> simp

/-- The IP outlet holds an item exactly when the spec's IP queue is
nonempty. -/
theorem holds_ip_spec (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (e : TcpSpec.Engine) (m : types.IpOutput B → TcpSpec.IpOutput) (xs : List (types.IpOutput B))
    (held : QueueProofs.Holds s.ip xs) (related : e.ipQueue = xs.map m) :
    ∃ r, TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput.holds asRef asMut clone services s = ok r ∧
      (r = true ↔ e.ipQueue ≠ []) := by
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · unfold TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput.holds
    rw [QueueProofs.is_empty_spec s.ip xs held]
    cases xs <;> simp
  · rw [related]; cases xs <;> simp

#print axioms drainUser_refines
#print axioms drainIp_refines
#print axioms holds_user_spec
#print axioms holds_ip_spec

end TcpEngineRefines
