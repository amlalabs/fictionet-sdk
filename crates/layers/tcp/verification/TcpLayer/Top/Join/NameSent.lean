import TcpLayer.Top.Join.NamesGiven

/-! # The names on which the program gave octets to send

`NameSent l nm`: the record of `nm` has a SEND of at least one octet. A SEND that TCP refuses is another entry
(`Entry.refused`), so each of these was taken. -/

open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type} {l es : List (CallsEv Message)} {nm : Nat}

def NameSent (l : List (CallsEv Message)) (nm : Nat) : Prop :=
  ∃ x ∈ subLog nm (toHostLog l), ∃ t data urgent push, x.ev = .entry (.user t (.send data urgent push)) ∧ data ≠ []

theorem nameSent_append : NameSent (l ++ es) nm ↔ NameSent l nm ∨ NameSent es nm := by
  unfold NameSent
  rw [subLog_hostLog_append]
  simp only [List.mem_append, or_and_right, exists_or]

theorem NameSent.named (sent : NameSent l nm) : nm ∈ names (toHostLog l) := by
  obtain ⟨x, member, -⟩ := sent
  exact mem_names_of_conn_mem (Uniq.mem_subLog member)

/-- One event took that SEND and said that it was taken. -/
theorem NameSent.asked (sent : NameSent es nm) :
    ∃ e ∈ es, CallsEv.up e = [.user nm .taken] ∧ ∃ ask data urgent push, CallsEv.above e = [ask] ∧ data ≠ [] ∧
      (ask = .call nm (.send data urgent push) ∨ ∃ o, ask = .opens o (.send data urgent push)) := by
  obtain ⟨⟨pair, opens, ev⟩, member, t, data, urgent, push, is, some_⟩ := sent
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  obtain rfl : ev = _ := is
  have logged := Uniq.mem_subLog at_
  refine ⟨e, inside, ?_⟩
  cases e with
  | host he =>
    cases he with
    | conn n z =>
      simp only [toHostLog, List.mem_singleton, HostEv.conn.injEq] at logged
      obtain ⟨rfl, rfl⟩ := logged
      refine ⟨rfl, ?_⟩
      cases opens with
      | none => exact ⟨_, data, urgent, push, rfl, some_, .inl rfl⟩
      | some o => exact ⟨_, data, urgent, push, rfl, some_, .inr ⟨o, rfl⟩⟩
    | _ => simp [toHostLog] at logged
  | release _ _ closes => cases closes <;> simp [toHostLog] at logged
  | pathLimited _ _ _ _ _ _ lost => cases lost <;> simp [toHostLog] at logged
  | _ => simp [toHostLog] at logged

end TcpLayerTopJoin
