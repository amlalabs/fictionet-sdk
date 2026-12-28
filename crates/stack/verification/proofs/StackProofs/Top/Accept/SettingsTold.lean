import StackProofs.Acceptance.Tells

/-! # No call tells the program another setting

`Tells` of the whole-stack statement says what the program knows after a call, before `Program.after` writes what
the call set. In every arm the ledger it leaves holds the settings of the ledger before: the receive limit, any-IP,
the groups joined, and the addresses and routes asked for. The same walk over the arms says what a call adds to the
datagrams whose permission to send from 0.0.0.0 was withdrawn (`Tells.kept`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- What the program set of the interface, the frames that came, what the last polls left, the neighbours named and
the polls made, as the ledger has them. -/
def Program.settings (g : Program) :=
  (g.limit, g.anyIp, g.groups, g.got, g.asked, g.routes, g.routesSet, g.settledAt, g.idle, g.named, g.polledAt)

/-- The settings, and the datagrams whose permission was withdrawn. -/
def Program.kept (g : Program) := (g.settings, g.stale)

theorem Relisted.kept {calls : List UserCall} {g t : Program} {r : Records} {row : sockets.TcpHandle}
    {listener : sockets.listener.Listening} (a : Relisted calls g t r row listener) : t.kept = g.kept := by
  obtain ⟨c, n, -, -, rfl, -⟩ := a
  rfl

theorem NextRow.kept {calls : List UserCall} {g t : Program} {s : Settings} {r : Records}
    {listener kept : sockets.listener.Listening} (a : NextRow calls g t s r listener kept) :
    t.kept = g.kept := by
  rcases a with ⟨-, -, rfl, -⟩ | ⟨row, -, -, -, rel⟩
  · rfl
  · exact rel.kept

/-- What a call tells keeps the settings, and adds to the withdrawn datagrams only when a socket gives its
permission back: those of its slot that wait with it. -/
theorem Tells.kept {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.kept = (g.settings, match step.call with
      | .udpPermission h false true =>
        g.stale ++ ((g.port h).elim [] fun at_ => ((waiting r at_.1).filter (·.2.permitted)).map Prod.fst)
      | _ => g.stale) := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti ⊢
  cases call <;> (try exact congrArg Program.kept (ti rfl))
  case tcpListen h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, -, -, rfl, -⟩ := tt
      rfl
    · exact congrArg Program.kept tt.2.2
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c, n, source, port, -, -, -, -, rfl, -⟩ := tt
      rfl
    · exact congrArg Program.kept tt.2.1
  case tcpAccept listener answer kept =>
    rcases answer with (_ | h) | e
    · obtain ⟨-, -, ma⟩ := tt
      generalize listener.row = held at ma
      cases held with
      | none => exact NextRow.kept ma
      | some h =>
        obtain ⟨-, x⟩ := ma
        rcases x with ⟨-, rfl, -⟩ | rel
        · rfl
        · exact rel.kept
    · exact NextRow.kept tt.2.2.2.1
    · exact congrArg Program.kept tt.2.1
  case udpBind h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, -, port, slot, -, -, -, -, -, rfl⟩ := tu
      rfl
    · exact congrArg Program.kept tu.2.2.1
  case udpSend h data to_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · exact (congrArg Program.kept tu.2.1 :).trans rfl
    · rcases tu.2.2.1 with same | same <;> exact (congrArg Program.kept same :).trans rfl
  case udpRoom h len to_ written =>
    rcases written with w | e
    · exact (congrArg Program.kept tu.2.2.2.2 :).trans rfl
    · rcases tu.2.2.1 with same | same <;> exact (congrArg Program.kept same :).trans rfl
  case udpShown h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · exact (congrArg Program.kept tu.2.2.2.2 :).trans rfl
    · exact (congrArg Program.kept tu.2.2.1 :).trans rfl
  case udpOptionsShown h answer =>
    rcases answer with shown | e
    · exact (congrArg Program.kept tu.2.2.2 :).trans rfl
    · exact (congrArg Program.kept tu.2.2.1 :).trans rfl
  case udpTaken h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · exact (congrArg Program.kept tu.2.2.2 :).trans rfl
    · exact (congrArg Program.kept tu.2.2.1 :).trans rfl
  case udpPermission h on done =>
    cases on <;> cases done
    · exact congrArg Program.kept tu.2.2.1
    · obtain ⟨-, -, -, -, rfl⟩ := tu; rfl
    · exact congrArg Program.kept tu.2.2.1
    · obtain ⟨-, -, -, -, rfl⟩ := tu; rfl
  all_goals (change told.kept = g.kept; rename_i x; cases x)
  all_goals (try (rename_i u; have hu : u = () := rfl; subst hu))
  all_goals simp only [TellsTcp, TellsUdp] at tt tu
  all_goals grind [Program.kept, Program.settings, Program.withoutTcp, Program.withoutUdp, Program.ending]

/-- **What a call tells keeps the settings of the ledger.** -/
theorem Tells.settings {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.settings = g.settings := congrArg Prod.fst tells.kept

theorem Tells.limit {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.limit = g.limit := congrArg (·.1) tells.settings

theorem Tells.groups {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.groups = g.groups := congrArg (·.2.2.1) tells.settings

theorem Tells.got {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.got = g.got := congrArg (·.2.2.2.1) tells.settings

theorem Tells.named {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.named = g.named := congrArg (·.2.2.2.2.2.2.2.2.2.1) tells.settings

theorem Tells.polledAt {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}
    (tells : Tells o s r more g told step) : told.polledAt = g.polledAt :=
  congrArg (·.2.2.2.2.2.2.2.2.2.2) tells.settings

#print axioms Tells.kept

end StackAccept
