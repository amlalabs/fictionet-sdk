import StackProofs.Acceptance.HeldBack.Log
import StackProofs.Acceptance.WholeLog
import RfcFormTcpCalls.UnsentKept
import StackProofs.Acceptance.WrongAckInside
import StackProofs.Acceptance.WrongFrames
import StackProofs.Acceptance.WrongListenerEnds.Refused
import StackProofs.Acceptance.WrongSynLeft
import StackProofs.Acceptance.WrongTakenBack
import StackProofs.Effect.Iface.Asked

/-! # Records of TCP that the theorems on them refuse

Each example applies a theorem of `WrongSynLeft`, `WrongTakenBack`, `WrongListenerEnds`, `WrongAckInside` or `UnsentKept` to one
record, so its premises hold together. The records are written by hand: they are no runs of our code. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Met

open StackGlue.Poll.TcpLoopback
open HeldBack (settings offsets steps)
open Written (records connName syn synAck)

/-- The SYN to port 80 is left. -/
example {nm} : ¬ TcpBusy offsets settings ((listensOnly nm ⟨none, 80, none⟩).map .base)
    (.host (.segment addr1 addr2 { synAck.input recvMore1 with bytes := syn.bytes })) :=
  leavesSyn_refuted (by decide +kernel) (.inl rfl) (by decide +kernel) (by decide +kernel)

example {o} : ¬ RecordsHold o settings { tcpLog := [.base (.host (.conn 1 ⟨some p1, none, .entry (.reclaimed 5)⟩))] } :=
  ListenerEnds.reclaimed_refuted (List.mem_singleton_self _) rfl

private def socket : sockets.TcpHandle := ⟨1#u64, 0#u32⟩
private def program : Program := { limit := 1500#usize, now := 0, tcps := [socket], nm := fun _ => some connName }
private def step : Step :=
  { call := .other, now := 0, read := [], wrote := [], refused := [], addressing := StackEffect.noAddressing }

private def dial : Dial :=
  { flow with handle := socket, nm := connName, now := 0, sent := 0, got := 0, link := 0 }

private theorem going : ¬ Over offsets settings (records (steps false .none)) connName := fun over => by
  have open_ : ended (proj (entries (eventsOf (records (steps false .none)) connName))) = false := by decide +kernel
  obtain ⟨_, _, -, -, -, -, ends⟩ := over.whole open_
  exact Bool.false_ne_true (open_.symm.trans ends)

private def addressing : iface.Addressing :=
  { StackEffect.noAddressing with
    v4 := Array.make 8#usize (⟨0xC0000201#u32, 24#u8⟩ :: List.replicate 7 ⟨0#u32, 0#u8⟩)
    n4 := 1#usize }

private def noLimit : sockets.tcp.TcpOptions := { newTcpOptions with ack_delay := none }

private theorem runs_with {nm} : RunsWith [] nm noLimit := by constructor <;> rfl

private theorem bare : OnBareIp settings where
  medium := rfl
  plain := ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  places := by decide

private theorem none_inside {carries} : ¬ WentInside settings (records (steps false .none)) dial carries := by
  rintro ⟨_, there, _, _, _, _, _, rfl, -⟩
  cases List.mem_singleton.mp there

/-- The program takes the time limit of its open connection back. -/
example {told}
    (tells : TellsTcp offsets settings (records (steps false .none)) step [] program told (.tcpOptions socket noLimit (.Ok ()))) :
    ¬ NoSyn offsets settings (records (steps false .none)) told False addressing 0 dial :=
  given_up_at_the_old_limit_refuted tells rfl rfl going bare id rfl rfl rfl value_here rfl none_inside (by decide)

/-- The stack may answer so. -/
example : ∃ told,
    TellsTcp offsets settings (records (steps false .none)) step [] program told (.tcpOptions socket noLimit (.Ok ())) :=
  ⟨_, List.mem_singleton_self _, rfl, (Option.some_ne_none _).symm, List.forall_mem_nil _, fun _ _ => runs_with⟩

/-- The SYN of the dial, from 192.0.2.1, port 1024, to 192.0.2.7, port 80. Its checksums are left out. -/
private def dialSyn : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8, 0#u8, 0#u8] ++
    [192#u8, 0#u8, 2#u8, 1#u8, 192#u8, 0#u8, 2#u8, 7#u8] ++
    two 1024 ++ two 80 ++ four 1000 ++ four 0 ++ [0x50#u8, 2#u8] ++ two 8192 ++ [0#u8, 0#u8, 0#u8, 0#u8]

/-- The program dialled and sent its SYN. Then an ACK of the other end comes inside the host, and a reset in a frame. -/
private def dialled : Program := { limit := 1500#usize, now := 0, dials := [dial], sent := [(0, dialSyn)] }
private def readsReset : Step := { step with read := (withReset 1000).map (·.val), addressing }

private theorem read_reset : Read settings withReset socket dialled readsReset dial 1000 where
  has := ⟨List.mem_singleton_self _, rfl⟩
  flows := rfl
  bare := rfl
  takes := takes_from_there rfl rfl rfl value_here
  got := rfl
  under := rfl
  syn := ⟨dialSyn, List.mem_singleton_self _, ⟨⟨trivial, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, by decide +kernel⟩
  read := rfl
  room := rfl

example {o told next more n r calls data taken f} (is : f.bytes = RfcFormIpReading.ipWire (acknowledges 5000 1001)) :
    ¬ TellsTcp o settings r next calls (dialled.after o settings readsReset { ipLog := [.inHost 0 (.out 0 f) {}] } more n) told
      (.tcpSend socket data (.Ok taken)) :=
  hidden_behind_ack_refuted read_reset (ack_came_inside rfl (Nat.zero_le _) is {}).2

/-- On record is only the OPEN of the connection, so no timer runs, and TCP keeps its SYN unsent. -/
private def opened : List (CallsEv fictionet_interface_datagrams.IcmpMessage) :=
  [.host (.conn 1 (dialledEntry p1 (.user 1 (.openActive (some addr1) false none))))]

/-- TCP's rules allow the OPEN alone. -/
example : (HostCalls.form _ (tcpHost offsets settings) settings.tcpKey 0 tcpEndpointConfig
    (settings.cookieKey.map offsets.cookie)).Allowed opened :=
  have stands_ : Written.Stands [.opens 1] := by stands
  ⟨⟨_, stands_.host_reads (l := []) rfl, fun i _ _ _ _ _ at_ => by rcases i with _ | _ <;> cases at_⟩,
    ⟨_, rfl⟩, ⟨_, rfl⟩, by simp [NonDecreasing, opened], unmatchedIcmpOk_of_none (by simp [opened]),
    hostChallengeThrottleOk_of_none (fun i _ _ _ _ at_ is => by rcases i with _ | _ <;> cases at_; cases is),
    lastRulesOk_of_quiet (by decide +kernel) (by decide +kernel)⟩

example {Secret : Type} {cfgOf : Secret → NamedConfig} {secret tolPpm cfg cookies settled reason} :
    ¬ (form _ cfgOf secret tolPpm cfg cookies settled).Allowed (opened ++ [.unsentSeg 1 p1 syn sendMore1 reason false]) := by
  refine UnsentKept.no_timer_refuted 1 p1 syn sendMore1 (by decide +kernel) reason fun cs reads => ?_
  obtain ⟨c, is, fresh, own⟩ := one_log reads (n := 1) (List.mem_singleton_self _) rfl
  rw [timerRuns, is, current, fresh, own]
  rfl

end StackAccept.Met
