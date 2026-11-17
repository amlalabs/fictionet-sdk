import HttpWiring

namespace EndToEnd.Http
open Composition HttpSpec.Interface

inductive SocketEvent where
  | http (i : HttpSpec.Input) (o : HttpSpec.Observation)
  | stream (i : ByteStream.Service.Input) (o : ByteStream.Service.Output)
  deriving DecidableEq

def SocketEvent.call (ev : SocketEvent) (ep : Side) (id : Nat) : Call :=
  match ev with
  | .http i o => .http ep id i o
  | .stream i o => .stream ep id i o

def socketObs (ep : Side) (id : Nat) : Call → Option SocketEvent
  | .http p n i o => if p = ep ∧ n = id then some (.http i o) else none
  | .stream p n i o => if p = ep ∧ n = id then some (.stream i o) else none
  | _ => none

structure SocketView where
  http : HttpSpec.State
  codec : CodecBuffers

def SocketStep (cfg : Http1Spec.Interface.DecoderConfig) (hc : HttpSpec.Config)
    (facts : HttpSpec.ApplicationFacts) (sf : SendFacts) (ep : Side) (id : Nat)
    (s : SocketView) (ev : SocketEvent) (t : SocketView) : Prop :=
  decoderStep cfg ep id s.http s.codec.read (ev.call ep id) t.codec.read ∧
  encoderStep ep id s.codec (ev.call ep id) t.codec ∧
  match ev with
  | .stream .. => t.http = s.http ∧ t.codec.producing = s.codec.producing
  | .http i o => HttpSpec.Transition hc facts s.http i o t.http ∧
      ∃ outs, NewWrites s.http t.http outs ∧
        Encodes hc facts sf Http1Spec.Ref.refEnc s.http (commandWait i) s.codec.producing outs t.codec.producing

/-- Removing the first call of a projected path either takes one transition
or preserves the current state. The remaining suffix starts at that state. -/
theorem projected_head {V A : Type} {obs : Call → Option A} {R : V → A → V → Prop}
    {s : V} {e : Event} {es : List Event} (p : ∃ t, Path R s (project (e :: es) obs) t) :
    ∃ u, (match obs e.call with | none => u = s | some a => R s a u) ∧
      ∃ t, Path R u (project es obs) t := by
  obtain ⟨last, path⟩ := p
  cases x : obs e.call with
  | none =>
    exact ⟨s,rfl,last,by simpa [project,x] using path⟩
  | some a =>
    have steps : Path R s (a :: project es obs) last := by simpa [project,x] using path
    cases steps with
    | cons one rest => exact ⟨_,one,last,rest⟩

def SocketLaws (cfg : Http1Spec.Interface.DecoderConfig) (hc : HttpSpec.Config)
    (facts : HttpSpec.ApplicationFacts) (sf : SendFacts) (ep : Side) (id : Nat)
    (s : SocketView) (c : Call) (t : SocketView) : Prop :=
  decoderStep cfg ep id s.http s.codec.read c t.codec.read ∧ encoderStep ep id s.codec c t.codec ∧
    (match httpObs ep id c with
    | none => t.codec.producing = s.codec.producing
    | some (i,_) => ∃ outs, NewWrites s.http t.http outs ∧
        Encodes hc facts sf Http1Spec.Ref.refEnc s.http (commandWait i) s.codec.producing outs t.codec.producing) ∧
    match httpObs ep id c with
    | none => t.http = s.http
    | some (i,o) => HttpSpec.Transition hc facts s.http i o t.http

variable {ep : Side} {id : Nat}

private theorem restore {c : Call} (ok : socketObs ep id c = some a) : a.call ep id = c := by
  cases c <;> simp [socketObs] at ok
  all_goals obtain ⟨rfl,rfl,rfl⟩ := ok; rfl

private theorem idle_socket {c : Call} (idle : socketObs ep id c = none) :
    SocketLaws cfg hc facts sf ep id s c s := by
  have noHttp : httpObs ep id c = none := by cases c <;> simp_all [socketObs,httpObs]
  unfold SocketLaws
  rw [noHttp]
  refine ⟨⟨_, .stay _, ?_⟩, ?_, rfl, rfl⟩
  · split <;> simp_all [socketObs]
  · unfold encoderStep
    split <;> simp_all [socketObs]

theorem socket_laws {c : Call} (seen : match socketObs ep id c with
    | none => t = s | some a => SocketStep cfg hc facts sf ep id s a t) :
    SocketLaws cfg hc facts sf ep id s c t := by
  cases obs : socketObs ep id c with
  | none =>
    rw [obs] at seen
    subst t
    exact idle_socket obs
  | some a =>
    rw [obs] at seen
    rw [← restore obs]
    cases a <;> simpa [SocketLaws,SocketStep,SocketEvent.call,httpObs,and_left_comm,and_assoc,and_comm] using seen

end EndToEnd.Http
