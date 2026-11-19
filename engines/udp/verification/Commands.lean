import Outputs

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpCommands

variable {P B : Type} {N M : Usize}

def commandOf (bytes : B → List UdpSpec.Octet) : Command B → UdpSpec.Command
  | .Bind a p => .bind (a.map addr) (port p)
  | .Unbind b => .unbind (binding b)
  | .Send c => .send (sendOf bytes c)
  | .SourceAddress r t => .sourceAddress (addr r) (octet t)
  | .MaxSizes l r t => .maxSizes (addr l) (addr r) (octet t)
  | .Advise a => .advise (advice a)

/-- A refused send is total and changes only the answer. -/
theorem send_refused_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Send B) (e : UdpSpec.SendError)
    (he : UdpSpec.sendResult a (sendOf bytes c) = .error e)
    (room : UdpSpec.userRoom a = true) :
    ∃ s', Udp.send ipI asRef s c = ok s' ∧
      Rel bytes s' (UdpSpec.send a (sendOf bytes c) (.error e)) ∧ s'.ip = s.ip := by
  obtain ⟨r, hr, hrv⟩ := send_result_spec bytes ipI asRef hasRef s a h hip c
  rw [he] at hrv
  cases r with
  | Ok src => cases hrv
  | Err err =>
    have heq : sendError err = e := Except.error.inj hrv
    refine ⟨{ s with answer := some (.Sent (.Err err)) }, by simp only [Udp.send, hr, bind_ok], ?_, rfl⟩
    have := h.answer_only bytes (.Sent (.Err err))
    have hp : a.pending = none := by
      simp only [UdpSpec.userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
      exact room.1
    simpa [UdpSpec.send, answerOf, heq, ← hp] using this

/-- The translated admission check equals the specification's command
room, independently of the datagram inboxes. -/
theorem user_room_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) :
    Udp.user_room ipI asRef s = ok (UdpSpec.userRoom a) := by
  rw [user_room_spec]
  simp [UdpSpec.userRoom, ← h.answer, ← h.ip.1]

/-- While an answer or IP request waits, a user step returns normally
without asking its input source for a command. -/
theorem user_step_busy (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (busy : UdpSpec.userRoom a = false)
    {I : Type} (src : fictionet_core.Source I (fictionet_core.stack.Down (Command B))) (now : fictionet_core.Time) (i : I) :
    Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i = ok (none, s, i) := by
  simp [Udp.Insts.Fictionet_coreSMDownCommand.step, user_room_refines bytes ipI asRef s a h, busy]

/-- A ready user step with no input preserves the engine and returns no
progress tick. The source may change its own bookkeeping. -/
theorem user_step_empty (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (room : UdpSpec.userRoom a = true)
    {I : Type} (src : fictionet_core.Source I (fictionet_core.stack.Down (Command B))) (now : fictionet_core.Time) (i i' : I)
    (hn : src.next i = ok (none, i')) :
    Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef src s now i = ok (none, s, i') := by
  simp [Udp.Insts.Fictionet_coreSMDownCommand.step, user_room_refines bytes ipI asRef s a h, room, hn]

#print axioms send_refused_refines
#print axioms user_step_busy
#print axioms user_step_empty

end UdpCommands
