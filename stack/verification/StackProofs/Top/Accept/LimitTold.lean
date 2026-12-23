import StackProofs.Acceptance.Tells

/-! # No call tells the program another receive limit

`Tells` of the whole-stack statement says what the program knows after a call, before `Program.after` writes what the
call
set. In every arm the ledger it leaves holds the receive limit of the ledger before.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem Program.opened_limit (g : Program) (h : sockets.TcpHandle) (nm : TcpName)
    (listens : Option sockets.ListenEndpoint) : (g.opened h nm listens).limit = g.limit := rfl

theorem Program.withoutTcp_limit (g : Program) (h : sockets.TcpHandle) : (g.withoutTcp h).limit = g.limit := rfl

theorem Program.withoutUdp_limit (g : Program) (h : sockets.UdpHandle) : (g.withoutUdp h).limit = g.limit := rfl

theorem Program.ending_limit (g : Program) (h : sockets.TcpHandle) (how : Option Ending) :
    (g.ending h how).limit = g.limit := rfl

theorem Relisted.limit {calls : List UserCall} {g t : Program} {r : Records} {row : sockets.TcpHandle}
    {listener : sockets.listener.Listening} (a : Relisted calls g t r row listener) : t.limit = g.limit := by
  obtain ⟨c, n, -, -, rfl, -⟩ := a
  rfl

theorem NextRow.limit {calls : List UserCall} {g t : Program} {s : Settings} {r : Records}
    {listener kept : sockets.listener.Listening} (a : NextRow calls g t s r listener kept) :
    t.limit = g.limit := by
  rcases a with ⟨-, -, rfl, -⟩ | ⟨row, -, -, -, rel⟩
  · rfl
  · exact rel.limit

/-- **What a call tells keeps the receive limit of the ledger.** -/
theorem Tells.limit {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.limit = g.limit := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  cases call <;> (try exact congrArg Program.limit (ti rfl))
  case tcpListen h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, -, -, rfl, -⟩ := tt
      rfl
    · exact congrArg Program.limit tt.2.2
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, source, port, -, -, -, rfl, -⟩ := tt
      rfl
    · exact congrArg Program.limit tt.2.1
  case tcpAccept listener answer kept =>
    rcases answer with (_ | h) | e
    · obtain ⟨-, -, ma⟩ := tt
      generalize listener.row = held at ma
      cases held with
      | none => exact NextRow.limit ma
      | some h =>
        obtain ⟨-, x⟩ := ma
        rcases x with ⟨-, rfl, -⟩ | rel
        · rfl
        · exact rel.limit
    · exact NextRow.limit tt.2.2.2.1
    · exact congrArg Program.limit tt.2.1
  case udpBind h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, -, port, slot, -, -, -, -, -, rfl⟩ := tu
      rfl
    · exact congrArg Program.limit tu.2.2.1
  case udpSend h data to_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · rw [tu.2.1]
    · rcases tu.2.2.1 with same | same <;> rw [same]
  case udpRoom h len to_ written =>
    rcases written with w | e
    · rw [tu.2.2.2.2]
    · rcases tu.2.2.1 with same | same <;> rw [same]
  case udpShown h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · rw [tu.2.2.2.2.2]
    · rw [tu.2.2.1]
  case udpTaken h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · rw [tu.2.2.2.2]
    · rw [tu.2.2.1]
  all_goals (rename_i x; cases x)
  all_goals (try (rename_i u; have hu : u = () := rfl; subst hu))
  all_goals simp only [TellsTcp, TellsUdp] at tt tu
  all_goals grind [Program.withoutTcp_limit, Program.withoutUdp_limit, Program.ending_limit]

#print axioms Tells.limit

end StackAccept
