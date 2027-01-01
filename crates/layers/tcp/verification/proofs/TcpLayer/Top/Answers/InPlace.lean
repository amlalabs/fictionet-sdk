import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Frame.SendHeldHost

/-! # The host call behind a call of the application

`inPlaceCall` makes each call as one host call, which first takes the time in (`stepped`, `effNow`).
A SEND first writes its octets in the send room, which leaves the rows as they are but for octets not
yet sent (`RowsHeld`), and then says how many it wrote: the length of the octets, whatever count the
call carries. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerStepClock TcpLayerTopFrameSendHeld TcpLayerTopDataSendRoom
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {octets : Slice U8} {answer : TcpHostAnswer} {read : List U8}

/-- The host call made for each call but SEND. -/
theorem in_place_call {call : TcpHostCall}
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s')) :
    match call with
    | .ReceiveRead who count =>
      Tcp.host_receive mem (stepped s now) (effNow s now) who count = ok (answer, s')
    | .Close who => Tcp.host_close mem (stepped s now) (effNow s now) who = ok (answer, s')
    | .Abort who => Tcp.host_abort mem (stepped s now) (effNow s now) who = ok (answer, s')
    | .Release who => Tcp.host_release mem (stepped s now) (effNow s now) who = ok (answer, s')
    | .Set who setting =>
      Tcp.host_set mem (stepped s now) (effNow s now) who setting = ok (answer, s')
    | .Status who => Tcp.host_status mem (stepped s now) who = ok answer
    | .OpenActive slot la lp ra rp =>
      Tcp.host_open_active mem (stepped s now) (effNow s now) slot (la, lp) (ra, rp) s.device_mtu =
        ok (answer, s')
    | .OpenPassive slot port bound =>
      Tcp.host_open_passive mem (stepped s now) slot port bound = ok (answer, s')
    | .SendWritten .. => True := by
  cases call
  case SendWritten => trivial
  case ReceiveRead who count =>
    dsimp only [inPlaceCall] at run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    rw [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    rw [uncurry_apply_pair] at run
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at called
    exact called
  case Status who =>
    dsimp only [inPlaceCall] at run
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    rw [uncurry_apply_pair] at run
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at called
    obtain ⟨_, status, called⟩ := Library.bind_ok_inv called
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj called
    exact status
  all_goals
    dsimp only [inPlaceCall] at run
    obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
    rw [uncurry_apply_pair] at run
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at called
    exact called

/-- The host call made for a SEND, on the host whose send room holds the octets. -/
theorem in_place_send {who : TcpName} {count : Usize} {urgent : Bool}
    (ring : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row =
      ok (some row) → TcpEffect.ownsName row who.generation → RingWf (bufLaw laws) row.send_buffer)
    (run : inPlaceCall mem s now (.SendWritten who count urgent, octets) = ok ((answer, read), s')) :
    ∃ rows₁, RowsHeld mem laws s rows₁ ∧
      Tcp.host_send mem (stepped { s with rows := rows₁ } now)
        (effNow ({ s with rows := rows₁ } : Tcp M Bf Rn Rw Ow) now) who (Slice.len octets) urgent =
          ok (answer, s') := by
  obtain ⟨room, back, gave, rows₁, wrote, held, -⟩ := send_room_write_spec mem laws s who octets ring
  refine ⟨rows₁, held, ?_⟩
  have called : Tcp.host_call mem { s with rows := rows₁ } now
      (.SendWritten who (Slice.len octets) urgent) = ok (answer, s') := by
    rcases room with _ | ⟨a, b⟩ <;>
    · simp only [roomWritten] at wrote
      simp only [inPlaceCall, gave, bind_ok, uncurry_apply_pair, wrote] at run
      obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
      rw [uncurry_apply_pair] at run
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, -⟩ := Prod.mk.inj same
      exact called
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair] at called
  exact called

/-- The row of a connection after the write in the send room has the same last log. -/
theorem active_of_held {deviceMtu : U32} {rows₁ : Rw} (held : RowsHeld mem laws s rows₁)
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    ∃ row₁, ActiveRowInc deviceMtu mem laws { s with rows := rows₁ } cs l i row₁ inc ∧
      SendHeld (bufLaw laws) row row₁ := by
  obtain ⟨slot, open_, last, matched⟩ := active
  obtain ⟨row₁, slot₁, same⟩ := held.slot_fwd slot
  have matched₁ := rowMatchesInc_of_sendHeld same matched
  refine ⟨row₁, ⟨slot₁, ?_, ?_, ?_⟩, same⟩ <;> obtain ⟨_, rfl, -, -⟩ := same
  · exact open_
  · exact last
  · exact matched₁

end TcpLayerAnswers
