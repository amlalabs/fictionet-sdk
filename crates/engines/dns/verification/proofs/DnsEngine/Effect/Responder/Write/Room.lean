import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Write.HeadSize

/-! # `Server::room`, the one place proofs read it

`room` gives the most octets the reply may have: the transport's limit, or for
a truncated reply (`Truncate::Always`) the size of its header, question and an
OPT record without options. A truncated reply loses its Blocked error; it then
gets no room, so `finish` sets TC (RFC 8914 3). `room_effect` states each
outcome as `RoomRun`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

open DnsEffect.Lib (ok_inj)

namespace DnsEffect.Responder.Write

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `room` on `s` for the reply `rp`: the octets it gives, and the reply that is written. -/
inductive RoomRun (s : responder.Server M Z R B O S X) (query : responder.read.Query) (rp : responder.write.Reply)
    (on : responder.Transport) : Std.Usize → responder.write.Reply → Prop
  | asNeeded {room : Std.Usize} (mode : s.truncate = .AsNeeded)
      (limit : responder.write.limit on query s.config.udp_payload s.config.udp_reply_bytes = ok room) :
      RoomRun s query rp on room rp
  | noOpt {room : Std.Usize} (mode : s.truncate = .Always) (opt : rp.opt = false) (size : room.val = headSize rp) :
      RoomRun s query rp on room rp
  | noError {room : Std.Usize} (mode : s.truncate = .Always) (opt : rp.opt = true) (blocked : rp.blocked = false)
      (size : room.val = headSize rp + 11) : RoomRun s query rp on room rp
  | error (mode : s.truncate = .Always) (opt : rp.opt = true) (blocked : rp.blocked = true) :
      RoomRun s query rp on 0#usize { rp with blocked := false }

/-- The effect lemma of `Server::room`. -/
theorem room_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query) (rp : responder.write.Reply)
    (on : responder.Transport) (room : Std.Usize) (rp' : responder.write.Reply) :
    responder.write.Server.room mem s query rp on = ok (room, rp') ↔ RoomRun s query rp on room rp' := by
  unfold responder.write.Server.room
  constructor
  · intro run
    cases mode : s.truncate with
    | AsNeeded =>
      simp only [mode] at run
      obtain ⟨_, limit, run⟩ := Library.bind_eq_ok.mp run
      cases ok_inj run
      exact .asNeeded mode limit
    | Always =>
      cases opt : rp.opt with
      | false =>
        simp only [mode, opt, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, head, run⟩ := Library.bind_eq_ok.mp run
        cases ok_inj run
        exact .noOpt mode opt ((head_size_effect mem s rp _).mp head)
      | true =>
        cases blocked : rp.blocked with
        | false =>
          simp only [mode, opt, blocked, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨_, head, run⟩ := Library.bind_eq_ok.mp run
          obtain ⟨_, sum, run⟩ := Library.bind_eq_ok.mp run
          cases ok_inj run
          refine .noError mode opt blocked ?_
          rw [(Library.add_iff _ _ _).mp sum, (head_size_effect mem s rp _).mp head]
          simp [responder.write.EMPTY_OPT]
        | true =>
          simp only [mode, opt, blocked, ↓reduceIte] at run
          cases ok_inj run
          exact opt ▸ .error mode opt blocked
  · intro run
    cases run with
    | asNeeded mode limit => simp only [mode, limit, bind_ok]
    | noOpt mode opt size => simp only [mode, opt, Bool.false_eq_true, ↓reduceIte, (head_size_effect mem s rp _).mpr size, bind_ok]
    | noError mode opt blocked size =>
      obtain ⟨head, isHead⟩ : ∃ head : Std.Usize, head.val = headSize rp :=
        ⟨UScalar.ofNatCore (headSize rp) (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
      have sum : head + responder.write.EMPTY_OPT = ok room := (Library.add_iff _ _ _).mpr (by simp [size, isHead, responder.write.EMPTY_OPT])
      simp only [mode, opt, blocked, Bool.false_eq_true, ↓reduceIte, (head_size_effect mem s rp _).mpr isHead, bind_ok, sum]
    | error mode opt blocked => simp only [mode, opt, blocked, ↓reduceIte]

end DnsEffect.Responder.Write
