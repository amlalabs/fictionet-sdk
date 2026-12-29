import Http1Engine.Effect.Http1.PortIntake

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EnginePortIntake

namespace Http1EnginePorts

section

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
  (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}
  {now : fictionet_core.Time}

/-- Each public intake gives back its input and preserves the whole engine on refusal. -/
theorem intake_refusal
    (s next : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time) :
    (∀ ev returned, Http1.take_below aR aM cB hH kK cC s now ev = ok (.Err returned, next) →
      returned = ev ∧ next = s ∧ next.now = s.now) ∧
    (∀ cmd returned, Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err returned, next) →
      next = s ∧ next.now = s.now ∧
      (returned = .Busy cmd ∨ ∃ needed, returned = .Room cmd needed)) := by
  constructor
  · intro ev returned read
    obtain ⟨same, rfl⟩ := take_below_refused aR aM cB hH kK cC read
    exact ⟨same, rfl, rfl⟩
  · intro cmd returned read
    obtain ⟨rfl, answer⟩ := take_above_refused aR aM cB hH kK cC read
    exact ⟨rfl, rfl, answer⟩

/-- The needed capacity is the encoded length. A replacement buffer of that
capacity clears the byte-room refusal for the same command. -/
theorem intake_room {cmd returned : Command B H} {needed : Usize}
    (refused : Http1.take_above aR aM cB hH kK cC s now cmd =
      ok (.Err (.Room returned needed), next)) :
    returned = cmd ∧ next = s ∧
      CommandRoomBytes hH s cmd needed.val ∧
      ∃ old replace octets, commandBuffer cmd = some (old, replace) ∧
        aR.as_ref old = ok octets ∧ octets.length < needed.val ∧
        ∀ buffer bytes, aR.as_ref buffer = ok bytes → bytes.length = needed.val →
          ∀ rejected again after, Http1.take_above aR aM cB hH kK cC s now (replace buffer) ≠
            ok (.Err (.Room rejected again), after) := by
  obtain ⟨count, item, state, retry⟩ := intake_room_effect aR aM cB hH kK cC refused
  refine ⟨item, state, count.counted, ?_⟩
  refine ⟨count.old, count.replace, count.octets, ?_⟩
  exact ⟨count.buffer, count.readable, count.short, retry⟩

end

end Http1EnginePorts
