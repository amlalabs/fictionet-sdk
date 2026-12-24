import StackProofs.Acceptance.Tells

/-! # The calls that leave what the program knows of its UDP sockets' names

Only `add_udp`, a bind and a close that answer yes change which UDP sockets the program holds, or the port
and the address it knows of one (`Tells.sameUdpNames`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The program holds the same UDP sockets, bound to the same addresses and ports. -/
def Program.SameUdpNames (g g' : Program) : Prop := g'.udps = g.udps ∧ g'.port = g.port ∧ g'.bound = g.bound

/-- A call that may change them. -/
def renames : ProgramCall → Bool
  | .udpAdd (.Ok _) | .udpBind _ _ (.Ok _) | .udpClose _ (.Ok _) => true
  | _ => false

theorem renames_cases {call : ProgramCall} (some_ : renames call = true) : (∃ h, call = .udpAdd (.Ok h)) ∨
    (∃ h at_, call = .udpBind h at_ (.Ok ())) ∨ ∃ h, call = .udpClose h (.Ok ()) := by
  unfold renames at some_
  split at some_ <;> simp_all

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program}

private theorem NextRow.sameUdpNames {calls : List UserCall} {listener kept : sockets.listener.Listening}
    (next : NextRow calls g told s r listener kept) : g.SameUdpNames told := by
  rcases next with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, _, _, -, -, rfl, -⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem Tells.sameUdpNames {step : Step} (tells : Tells o s r more g told step) (quiet : renames step.call = false) :
    g.SameUdpNames told := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface quiet
  have same : ∀ {x : Program}, x = g → g.SameUdpNames x := by rintro _ rfl; exact ⟨rfl, rfl, rfl⟩
  cases call with
  | tcpAdd answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpListen _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, _, -, -, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpConnect _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, _, _, _, -, -, -, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpAccept listener answer kept => cases answer with
    | Ok handed => cases handed with
      | some _ => exact NextRow.sameUdpNames tcp.2.2.2.1
      | none =>
        obtain ⟨-, -, tcp⟩ := tcp
        cases row : listener.row with
        | none => rw [row] at tcp; exact NextRow.sameUdpNames tcp
        | some _ =>
          rw [row] at tcp
          obtain ⟨-, ⟨-, rfl, -⟩ | ⟨_, _, -, -, rfl, -⟩⟩ := tcp <;> exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpClose _ answer => cases answer with
    | closed => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
  | tcpAbort _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpRelease _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpRemove _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpOptions _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpSend _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
  | tcpRoom _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
  | tcpWritten _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
  | tcpShown _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, _, -, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpTaken _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, -, -, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpConsume _ _ answer => cases answer with
    | Ok _ => obtain ⟨_, _, -, -, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpError _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpAbandoned _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := tcp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same tcp.2.2
  | udpAdd answer => cases answer with
    | Ok _ => simp [renames] at quiet
    | Err _ => exact same udp.2.2.1
  | udpBind _ _ answer => cases answer with
    | Ok _ => simp [renames] at quiet
    | Err _ => exact same udp.2.2.1
  | udpClose _ answer => cases answer with
    | Ok _ => simp [renames] at quiet
    | Err _ => exact same udp.2.2.2
  | udpOptions _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpSend _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> exact ⟨rfl, rfl, rfl⟩
  | udpRoom _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> exact ⟨rfl, rfl, rfl⟩
  | udpWritten _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨rfl, rfl, rfl⟩
  | udpShown _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpTaken _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpError _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | Err _ => exact same udp.2.2.2
  | udpPermission _ _ answer => cases answer with
    | true => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨rfl, rfl, rfl⟩
    | false => exact same udp.2.2.1
  | _ => exact same (interface rfl)

#print axioms Tells.sameUdpNames

end StackAccept
