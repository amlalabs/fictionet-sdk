import Millis
import EngineHttp1Acceptance.OverPipe
import Http1Engine.Top.Runs
import Http1Reference.Config

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRunsAcceptance

open Http1EngineAcceptance Http1OverPipeAcceptance

/-- A server `command` mutant that silently accepts commands without refusing them. -/
def mutServerCommand {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (_cmd : Command B H) :
    Result (Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok s

/-- A client `advance` step that delivers an unsolicited 200 response head on an empty queue. -/
def mutClientStep {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Bool × Http1 B H K C HEAD LINES PENDING USER WIRE :=
  (true, { s with
    user := ⟨s.user.slots.set 0#usize (some (Event.ResponseHead 0#u64 200#u16 200#u16)),
      0#usize, 1#usize⟩ })

/-- A client `advance` mutant that emits an unsolicited 200 response head. -/
def mutClientAdvance {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok (mutClientStep s)

theorem strictServer_serverChoices : Http1Spec.Ref.StrictServer Http1Spec.Ref.serverChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem strictClient_clientChoices : Http1Spec.Ref.StrictClient Http1Spec.Ref.clientChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem client_new_ok :
    ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg false () () = ok (some s0) ∧
      s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  exact ⟨_, rfl, by simp, by simp⟩

theorem outstandingMethods_nil_of_no_send {pre : List Http1Spec.ClientEvent}
    (hno : ∀ m c, Http1Spec.ClientEvent.sendRequest m c ∉ pre) :
    Http1Spec.outstandingMethods pre = [] := by
  induction pre using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have hpre : Http1Spec.outstandingMethods l = [] :=
      ih (fun m c hm => hno m c (List.mem_append_left [e] hm))
    unfold Http1Spec.outstandingMethods
    rw [List.foldl_append]
    change (match e with
      | .sendRequest m _ => Http1Spec.outstandingMethods l ++ [m]
      | .recvResponse _ s _ _ _ =>
        if Http1Spec.isInformational s then Http1Spec.outstandingMethods l
        else (Http1Spec.outstandingMethods l).drop 1
      | _ => Http1Spec.outstandingMethods l) = []
    rw [hpre]
    cases e with
    | sendRequest m c => exact absurd (by simp) (hno m c)
    | recvResponse _ s _ _ _ => simp
    | recvUnsolicited | deliverUnsolicited | close => rfl

end Http1EngineRunsAcceptance
