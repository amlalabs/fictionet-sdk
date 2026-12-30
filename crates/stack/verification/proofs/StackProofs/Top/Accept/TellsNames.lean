import StackProofs.Acceptance.Tells

/-! # The calls that leave what the program knows of its UDP sockets' names, placed datagrams and permissions

Only `add_udp`, a bind and a close that answer yes change which UDP sockets the program holds, or the port
and the address it knows of one (`Tells.sameUdpNames`). Only they and the SENDs change a datagram it placed
(`Tells.sameDrafts`), and only they and the permission's own calls a permission (`Tells.samePermits`). A datagram that stands
placed after a call that gave no room for it stood there before (`Tells.draft_was`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The program holds the same UDP sockets, bound to the same addresses and ports. -/
def Program.SameUdpNames (g g' : Program) : Prop := g'.udps = g.udps ∧ g'.port = g.port ∧ g'.bound = g.bound

/-- The program placed the same datagrams. -/
def Program.SameDrafts (g g' : Program) : Prop := g'.draft = g.draft ∧ g'.drafted = g.drafted

/-- A SEND of UDP's user side, whole or in its two halves, or its room given up. -/
def onUdpSend : ProgramCall → Bool
  | .udpSend .. | .udpRoom .. | .udpWritten .. | .udpRoomGivenUp .. => true
  | _ => false

/-- A permission to send from 0.0.0.0 given or ended. -/
def permits : ProgramCall → Bool
  | .udpPermission _ _ true => true
  | _ => false

/-- A call that may change the names. -/
def renames : ProgramCall → Bool
  | .udpAdd (.Ok _) | .udpBind _ _ (.Ok _) | .udpClose _ (.Ok _) => true
  | _ => false

theorem renames_cases {call : ProgramCall} (some_ : renames call = true) : (∃ h, call = .udpAdd (.Ok h)) ∨
    (∃ h at_, call = .udpBind h at_ (.Ok ())) ∨ ∃ h, call = .udpClose h (.Ok ()) := by
  unfold renames at some_
  split at some_ <;> simp_all

variable {o : Offsets} {s : Settings} {r more : Records} {g told : Program}

private theorem NextRow.sameUdp {call : ProgramCall} {calls : List UserCall}
    {listener kept : sockets.listener.Listening} (next : NextRow calls g told s r listener kept) :
    g.SameUdpNames told ∧ (onUdpSend call = false → g.SameDrafts told) ∧
      (permits call = false → told.permitted = g.permitted) := by
  rcases next with ⟨-, -, rfl, -⟩ | ⟨_, -, -, -, _, _, -, -, rfl, -⟩ <;>
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem Tells.sameUdp {step : Step} (tells : Tells o s r more g told step) (quiet : renames step.call = false) :
    g.SameUdpNames told ∧ (onUdpSend step.call = false → g.SameDrafts told) ∧
      (permits step.call = false → told.permitted = g.permitted) := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface quiet
  have same : ∀ {x : Program}, x = g →
      g.SameUdpNames x ∧ (onUdpSend call = false → g.SameDrafts x) ∧
        (permits call = false → x.permitted = g.permitted) := by
    rintro _ rfl
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  cases call with
  | tcpAdd answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpListen _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, _, -, -, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpConnect _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, _, _, _, -, -, -, -, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpAccept listener answer kept => cases answer with
    | Ok handed => cases handed with
      | some _ => exact NextRow.sameUdp tcp.2.2.2.1
      | none =>
        obtain ⟨-, -, tcp⟩ := tcp
        cases row : listener.row with
        | none => rw [row] at tcp; exact NextRow.sameUdp tcp
        | some _ =>
          rw [row] at tcp
          obtain ⟨-, ⟨-, rfl, -⟩ | ⟨_, _, -, -, rfl, -⟩⟩ := tcp <;>
            exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpClose _ answer => cases answer with
    | closed => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | tcpAbort _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpRelease _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpRemove _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpOptions _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpSend _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | tcpRoom _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | tcpWritten _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => obtain ⟨-, rfl, -⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | tcpShown _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, _, -, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpTaken _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, _, -, -, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpConsume _ _ answer => cases answer with
    | Ok _ => obtain ⟨_, _, -, -, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.1
  | tcpError _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same tcp.2.2
  | tcpAbandoned _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := tcp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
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
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpSend _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
    | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
  | udpRoom _ _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
    | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
  | udpWritten _ answer => cases answer with
    | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
    | Err _ => obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
  | udpRoomGivenUp _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.2
  | udpShown _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpOptionsShown _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpTaken _ _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.1
  | udpError _ answer => cases answer with
    | Ok _ => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | Err _ => exact same udp.2.2.2
  | udpPermission _ _ answer => cases answer with
    | true => obtain ⟨-, -, -, -, rfl⟩ := udp; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, nofun⟩
    | false => exact same udp.2.2.1
  | _ => exact same (interface rfl)

theorem Tells.sameUdpNames {step : Step} (tells : Tells o s r more g told step) (quiet : renames step.call = false) :
    g.SameUdpNames told := (tells.sameUdp quiet).1

theorem Tells.sameDrafts {step : Step} (tells : Tells o s r more g told step) (quiet : renames step.call = false)
    (send : onUdpSend step.call = false) : g.SameDrafts told := (tells.sameUdp quiet).2.1 send

theorem Tells.samePermits {step : Step} (tells : Tells o s r more g told step) (quiet : renames step.call = false)
    (off : permits step.call = false) : told.permitted = g.permitted := (tells.sameUdp quiet).2.2 off

#print axioms Tells.sameUdpNames
#print axioms Tells.sameDrafts
#print axioms Tells.samePermits

/-- What the call placed no datagram for had it before. -/
theorem Tells.draft_was {one : Step} (tells : Tells o s r more g told one) {h : sockets.UdpHandle}
    {placed : List U8 × sockets.udp.UdpTo} (some_ : told.draft h = some placed)
    (no : ∀ len to_ octets, one.call ≠ .udpRoom h len to_ (.Ok octets)) :
    g.draft h = some placed ∧ told.drafted h = g.drafted h := by
  have other {k : sockets.UdpHandle} (some_ : put g.draft k none h = some placed) : g.draft h = some placed := by
    unfold put at some_
    split at some_ <;> [cases some_; exact some_]
  cases renamed : renames one.call with
  | true =>
    have udp := tells.2.1
    rcases renames_cases renamed with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, is⟩ <;> rw [is] at udp
    · obtain ⟨-, -, -, -, -, rfl⟩ := udp; exact ⟨other some_, rfl⟩
    · obtain ⟨-, -, -, _, _, -, -, -, -, -, rfl⟩ := udp; exact ⟨some_, rfl⟩
    · obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
  | false =>
    cases send : onUdpSend one.call with
    | false =>
      obtain ⟨draft, drafted⟩ := tells.sameDrafts renamed send
      exact ⟨draft ▸ some_, by rw [drafted]⟩
    | true =>
      have udp := tells.2.1
      generalize one.call = said at udp send no
      cases said with
      | udpSend _ _ _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> [exact ⟨some_, rfl⟩; exact ⟨other some_, rfl⟩]
      | udpWritten _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, rfl, -⟩ := udp; exact ⟨other some_, rfl⟩
      | udpRoomGivenUp _ answer =>
        cases answer with
        | Ok _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨other some_, rfl⟩
        | Err _ => obtain ⟨-, -, -, rfl⟩ := udp; exact ⟨some_, rfl⟩
      | udpRoom k len to_ answer =>
        cases answer with
        | Err _ => obtain ⟨-, -, rfl | rfl, -⟩ := udp <;> [exact ⟨some_, rfl⟩; exact ⟨other some_, rfl⟩]
        | Ok written =>
          obtain ⟨-, -, -, -, rfl⟩ := udp
          have is : h ≠ k := by rintro rfl; exact no _ _ _ rfl
          exact ⟨by simpa [put, is] using some_, by simp [put, is]⟩
      | _ => cases send

end StackAccept
