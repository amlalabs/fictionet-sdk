import StackProofs.Top.Accept.RunRecords

/-! # What a call tells leaves one ledger

`RunFrom` (RunRecords.lean) takes the ledger after a call, `told`, under an exists. `Tells` of the whole-stack
statement with
`DraftAsPlaced` leaves one: two ledgers that both fit, from the same ledger before, the same step and
the same records, are equal. `DraftAsPlaced` is needed for a refused `udpSend` and `udpRoom` only, where
the text lets the datagram being written stay or go.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem put_same {A B : Type} (f : A → B) (a : A) : put f a (f a) = f := by
  funext x; unfold put; split <;> simp_all

/-- One call among them opened, so the OPEN and its connection are one. -/
theorem OpensOnce.one {calls : List UserCall} {old : Option TcpName} {c₁ c₂ : TcpHostCall} {n₁ n₂ : TcpName}
    (a : OpensOnce calls old c₁ n₁) (b : OpensOnce calls old c₂ n₂) : c₁ = c₂ ∧ n₁ = n₂ := by
  obtain ⟨b₁, a₁, rfl, around⟩ := a
  obtain ⟨b₂, a₂, eq, -⟩ := b
  have mem : UserCall.opened c₂ n₂ ∈ b₁ ++ .opened c₁ n₁ :: a₁ := by rw [eq]; simp
  rcases List.mem_append.mp mem with m | m
  · exact False.elim (around _ (List.mem_append_left _ m))
  · rcases List.mem_cons.mp m with h | m
    · cases h; exact ⟨rfl, rfl⟩
    · exact False.elim (around _ (List.mem_append_right _ m))

theorem Relisted.one {calls : List UserCall} {g t₁ t₂ : Program} {r : Records} {row : sockets.TcpHandle}
    {listener : sockets.listener.Listening} (a : Relisted calls g t₁ r row listener)
    (b : Relisted calls g t₂ r row listener) : t₁ = t₂ := by
  obtain ⟨c₁, n₁, o₁, -, rfl, -⟩ := a
  obtain ⟨c₂, n₂, o₂, -, rfl, -⟩ := b
  obtain ⟨-, rfl⟩ := o₁.one o₂
  rfl

theorem NextRow.one {calls : List UserCall} {g t₁ t₂ : Program} {s : Settings} {r : Records}
    {listener kept : sockets.listener.Listening} (a : NextRow calls g t₁ s r listener kept)
    (b : NextRow calls g t₂ s r listener kept) : t₁ = t₂ := by
  rcases a with ⟨k₁, -, rfl, -⟩ | ⟨row₁, k₁, -, -, rel₁⟩ <;> rcases b with ⟨k₂, -, rfl, -⟩ | ⟨row₂, k₂, -, -, rel₂⟩
  · rfl
  · rw [k₁] at k₂; cases k₂
  · rw [k₁] at k₂; cases k₂
  · cases k₁.symm.trans k₂; exact rel₁.one rel₂

private theorem not_relisted {g t : Program} {r : Records} {row : sockets.TcpHandle}
    {listener : sockets.listener.Listening} (a : Relisted [] g t r row listener) : False := by
  obtain ⟨_, _, ⟨b, a, eq, -⟩, -⟩ := a
  simp at eq

private theorem draft_one {p : PublicProfile} {set : p.Sockets} {g t₁ t₂ : Program} {h : sockets.UdpHandle}
    (da : t₁ = g ∨ t₁ = { g with draft := put g.draft h none })
    (db : t₂ = g ∨ t₂ = { g with draft := put g.draft h none })
    (pa : (t₁.draft h).isSome ↔ ∃ e, UdpNamed set h e ∧ e.pending.len ≠ core.num.Usize.MAX)
    (pb : (t₂.draft h).isSome ↔ ∃ e, UdpNamed set h e ∧ e.pending.len ≠ core.num.Usize.MAX) : t₁ = t₂ := by
  have same : ∀ {x y : Program}, x = g → y = { g with draft := put g.draft h none } →
      ((x.draft h).isSome ↔ (y.draft h).isSome) → x = y := by
    rintro x y rfl rfl both
    have d : x.draft h = none := by simpa [put] using both
    have e : put x.draft h none = x.draft := by rw [← d]; exact put_same _ _
    rw [e]
  rcases da with a | a <;> rcases db with b | b
  · rw [a, b]
  · exact same a b (pa.trans pb.symm)
  · exact (same b a (pb.trans pa.symm)).symm
  · rw [a, b]

/-- **What a call tells leaves one ledger.** -/
theorem Tells.one {p : PublicProfile} {set : p.Sockets} {o : Offsets} {s : Settings} {r more : Records}
    {g t₁ t₂ : Program} {step : Step} (a : Tells o s r more g t₁ step) (b : Tells o s r more g t₂ step)
    (pa : DraftAsPlaced set t₁ step.call) (pb : DraftAsPlaced set t₂ step.call) : t₁ = t₂ := by
  obtain ⟨ta, ua, ia⟩ := a
  obtain ⟨tb, ub, ib⟩ := b
  generalize step.call = call at ta tb ua ub ia ib pa pb
  cases call <;> (try exact (ia rfl).trans (ib rfl).symm)
  case tcpListen h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c₁, n₁, o₁, -, rfl, -⟩ := ta
      obtain ⟨-, c₂, n₂, o₂, -, rfl, -⟩ := tb
      obtain ⟨-, rfl⟩ := o₁.one o₂
      rfl
    · exact ta.2.2.trans tb.2.2.symm
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, c₁, n₁, s₁, p₁, o₁, -, ⟨row₁, e₁⟩, rfl, -⟩ := ta
      obtain ⟨-, c₂, n₂, s₂, p₂, o₂, -, ⟨row₂, e₂⟩, rfl, -⟩ := tb
      obtain ⟨rfl, rfl⟩ := o₁.one o₂
      cases e₁.symm.trans e₂
      rfl
    · exact ta.2.1.trans tb.2.1.symm
  case tcpAccept listener answer kept =>
    rcases answer with (_ | h) | e
    · obtain ⟨-, -, ma⟩ := ta
      obtain ⟨-, -, mb⟩ := tb
      generalize listener.row = held at ma mb
      cases held with
      | none => exact NextRow.one ma mb
      | some h =>
        obtain ⟨-, x⟩ := ma
        obtain ⟨-, y⟩ := mb
        rcases x with ⟨c₁, rfl, -⟩ | rel₁ <;> rcases y with ⟨c₂, rfl, -⟩ | rel₂
        · rfl
        · rw [c₁] at rel₂; exact (not_relisted rel₂).elim
        · rw [c₂] at rel₁; exact (not_relisted rel₁).elim
        · exact rel₁.one rel₂
    · exact NextRow.one ta.2.2.2.1 tb.2.2.2.1
    · exact ta.2.1.trans tb.2.1.symm
  case udpBind h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · obtain ⟨-, -, -, port₁, slot₁, -, c₁, -, -, -, rfl⟩ := ua
      obtain ⟨-, -, -, port₂, slot₂, -, c₂, -, -, -, rfl⟩ := ub
      cases c₁.symm.trans c₂
      rfl
    · exact ua.2.2.1.trans ub.2.2.1.symm
  case udpSend h data to_ answer =>
    rcases answer with ⟨⟨⟩⟩ | e
    · exact ua.2.1.trans ub.2.1.symm
    · exact draft_one ua.2.2.1 ub.2.2.1 pa pb
  case udpRoom h len to_ written =>
    rcases written with w | e
    · exact ua.2.2.2.2.trans ub.2.2.2.2.symm
    · exact draft_one ua.2.2.1 ub.2.2.1 pa pb
  case udpShown h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · exact ua.2.2.2.2.2.trans ub.2.2.2.2.2.symm
    · exact ua.2.2.1.trans ub.2.2.1.symm
  case udpTaken h most answer =>
    rcases answer with ⟨octets, from_⟩ | e
    · exact ua.2.2.2.2.trans ub.2.2.2.2.symm
    · exact ua.2.2.1.trans ub.2.2.1.symm
  all_goals (rename_i x; cases x)
  all_goals (try (rename_i u; have hu : u = () := rfl; subst hu))
  all_goals simp only [TellsTcp, TellsUdp] at ta tb ua ub
  all_goals grind

#print axioms Tells.one

end StackAccept
