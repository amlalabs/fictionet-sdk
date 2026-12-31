import SshEngine.Effect.Sending
import FictionetEngineSsh.Groups.engine_Server_strict_refuses
import FictionetEngineSsh.Groups.step_Server_transport_plan

/-! Match the engine's two directions to the numbers for the sender
in the strict exchange rules. Only a disconnect can abort before KEXINIT. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine

variable {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
  (a : world.Accounts A B) (s : engine.Server B W A N M)

private theorem byte_eq (x y : U8) : x = y ↔ x.val = y.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

theorem initial (sender : Ssh.Side) (n : U8) :
    engine.initial_kex_message n
      (match sender with | .client => types.number.KEXDH_INIT | .server => types.number.KEXDH_REPLY) =
      ok (Ssh.initialKexMessage sender n.val) := by
  cases sender <;>
    simp only [engine.initial_kex_message, types.number.DISCONNECT, types.number.KEXINIT,
      types.number.NEWKEYS, types.number.KEXDH_INIT, types.number.KEXDH_REPLY, byte_eq,
      Ssh.initialKexMessage, Ssh.initialKexNumber] <;>
    split_ifs <;> simp_all

theorem receiving (hs : s.strict = .On) (hm : s.receive_material = none)
    (hg : engine.Server.skips_packet buf w a s = ok false) (n : U8) :
    engine.Server.strict_refuses buf w a s n = ok (!Ssh.initialKexMessage .client n.val) := by
  simp only [engine.Server.strict_refuses, hs, hg, hm, bind_ok, Bool.false_eq_true, ite_false]
  rw [show engine.initial_kex_message n types.number.KEXDH_INIT = _ from initial .client n, bind_ok]
  rfl

def sent : Bool :=
  match s.exchange with
  | some x => x.own_sent
  | none => false

/-- Before our KEXINIT, send it or disconnect. Afterwards, the server
can send the reply, NEWKEYS or a disconnect. -/
def allowed (started : Bool) (n : Nat) : Bool :=
  if started then Ssh.initialKexMessage .server n && decide (n ≠ 20)
  else decide (n = 1) || decide (n = 20)

theorem sending (hs : engine.Server.strict_sending buf w a s = ok true) (n : U8) :
    engine.Server.transport_send_allowed buf w a s n = ok (allowed (sent s) n.val) := by
  rw [engine.Server.transport_send_allowed, hs, bind_ok, ite_eq_left rfl]
  have first :
      (if n = types.number.DISCONNECT then ok true else ok (decide (n = types.number.KEXINIT))) =
        ok (allowed false n.val) := by
    rw [types.number.DISCONNECT, types.number.KEXINIT]
    simp only [byte_eq, allowed, Bool.false_eq_true, ite_false]
    split <;> simp_all
  unfold sent
  cases hx : s.exchange with
  | none => exact first
  | some x =>
    cases ho : x.own_sent <;> simp only [ho, ↓reduceIte, Bool.false_eq_true]
    · exact first
    · rw [show engine.initial_kex_message n types.number.KEXDH_REPLY = _ from initial .server n]
      rw [types.number.KEXINIT]
      simp only [allowed, bne_iff_ne, ne_eq, byte_eq]
      split <;> simp_all

@[simp] theorem offer_number (k : types.KexInit B) :
    types.Msg.number (N := N) (.Kexinit k) = ok 20#u8 := by
  rw [types.Msg.number, types.number.KEXINIT]

@[simp] theorem reply_number (key sig : B) (f : N) :
    types.Msg.number (.KexdhReply key f sig) = ok 31#u8 := by
  rw [types.Msg.number, types.number.KEXDH_REPLY]

@[simp] theorem switch_number :
    types.Msg.number (B := B) (N := N) .Newkeys = ok 21#u8 := by
  rw [types.Msg.number, types.number.NEWKEYS]

@[simp] theorem disconnect_number (n : U32) (text lang : B) :
    types.Msg.number (N := N) (.Disconnect n text lang) = ok 1#u8 := by
  rw [types.Msg.number, types.number.DISCONNECT]

end SshEngine
