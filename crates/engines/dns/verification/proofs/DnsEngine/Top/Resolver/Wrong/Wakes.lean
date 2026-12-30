import DnsEngine.Top.Resolver.Servers
import DnsEngine.Top.Resolver.Wakes
import DnsEngine.Top.Resolver.Witness

/-! # Wrong answers to when a program should wake

`Sleeps` refuses a `wake` that says never while a lookup goes on (`never_refuted`), and one that
says now while the resolver holds a draw (`always_now_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsLoaded.Witness (table)

set_option autoImplicit false

namespace DnsResolver.Wrong

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- With no connection, and only lookups that wait for a draw to ask over UDP, there is nothing to
give. -/
private theorem nothing (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (free : ∀ conn ∈ t.connections.val, conn.link = .Free)
    (waiting : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
      x.row.state = .Live ∧ x.Goes r.now ∧ x.row.tcp = false ∧ (∃ k s, x.Asks r.settings k s) ∧
        r.draw = none) :
    ∃ r' t', resolver.Resolver.give mem r = ok (none, r') ∧ TablesOf mem r' t' ∧ Shape r' t' ∧
      Waits r r' t t' := by
  obtain ⟨out, r', call, t', tables', -⟩ := give_returns lawful ⟨t, tables, shape⟩
  rcases give_ok lawful tables tables' shape call with
    ⟨slot, x, why, at_, used, over, -⟩ | ⟨-, r₁, t₁, tables₁, shape₁, waits, -, -, gave⟩
  · obtain ⟨live, goes, -⟩ := waiting slot x at_ used
    rcases over with ended | ⟨-, over⟩
    · cases live.symm.trans ended
    · cases ok_inj (goes.symm.trans over)
  have waiting : ∀ slot x, t₁.held r₁.settings slot = some x → x.row.state = .Live →
      x.row.tcp = false ∧ (∃ k s, x.Asks r₁.settings k s) ∧ r₁.draw = none := by
    intro slot x at_ live
    rw [waits.settings] at at_ ⊢
    obtain ⟨y, was, _, -, -, rfl⟩ := waits.held.back at_
    obtain ⟨-, -, tcp, asks, draw⟩ := waiting slot y was (by simp [show y.row.state = .Live from live])
    exact ⟨tcp, asks, waits.draw.elim (·.trans draw) And.left⟩
  cases out with
  | none =>
    obtain ⟨rfl, -⟩ := gave
    exact ⟨_, _, call, tables₁, shape₁, waits⟩
  | some out =>
  exfalso
  cases out with
  | Close key =>
    obtain ⟨-, -, -, conn, mem, why⟩ := gave
    have free := free conn (waits.connections ▸ mem)
    rcases why with link | ⟨link, -⟩ <;> cases free.symm.trans link
  | Failed _ _ =>
    obtain ⟨slot, x, _, at_, live, -, -, -, -, none_, -⟩ := gave
    obtain ⟨-, ⟨k, s, asks⟩, -⟩ := waiting slot x at_ live
    exact none_ k s asks
  | Connect _ _ _ =>
    obtain ⟨slot, x, _, at_, live, -, -, -, -, tcp, -⟩ := gave
    cases (waiting slot x at_ live).1.symm.trans tcp
  | Query _ _ _ _ _ =>
    obtain ⟨slot, x, _, at_, live, -, -, _, _, _, ⟨drawn, -⟩, -⟩ := gave
    cases (waiting slot x at_ live).2.2.symm.trans drawn

/-- The address of the host asks the server. -/
private theorem reaches : ∃ own, resolver.local_for (table (Witness.address 1#u8) 1#usize)
    { remote := ⟨Witness.address 53#u8, 53#u16⟩, «local» := none } = ok (some own) := by
  obtain ⟨own, call, fits⟩ := local_rfc (table (Witness.address 1#u8) 1#usize)
    { remote := ⟨Witness.address 53#u8, 53#u16⟩, «local» := none }
  cases own with
  | some own => exact ⟨own, call⟩
  | none =>
    refine absurd ⟨fun port => ?_, nofun⟩ (fits (Witness.address 1#u8) (by simp [table]))
    exact (DnsEngineConfig.same_family_iff ⟨Witness.address 1#u8, port⟩
      ⟨Witness.address 53#u8, 53#u16⟩).2 rfl

/-- A `wake` that always says never lets a program sleep past a deadline. -/
theorem never_refuted : ¬ Sleeps sliceMemory Witness.builder fun _ => ok none := by
  intro sleeps
  have lawful := sliceMemory_lawful
  obtain ⟨r, built⟩ := Witness.made
  obtain ⟨r₀, takes⟩ := Witness.taken built
  obtain ⟨t, tables, shape⟩ := build_in_shaped lawful _ _ _ built
  obtain ⟨opened, now, drawn, t', tables', -, addresses, -, free, empty⟩ := built_ok lawful built
  cases tables.unique tables'
  have settings := (built_rfc _ _ _ _ _ built).2
  have named : ∀ asked, Application.Lookup Witness.asked = .Lookup asked →
      DnsResponderRun.NameOk asked.question.name := fun _ is_ => by
    cases is_; exact DnsLoaded.Example.origin_ok
  obtain ⟨_, _, call, t₀, tables₀, shape₀⟩ :=
    take_above_returns lawful ⟨t, tables, shape⟩ (.Lookup Witness.asked) named
  cases ok_inj (takes.symm.trans call)
  obtain ⟨keeps, now₀, draw₀, conns, -, -, slot, _, x, -, -, begun, alone⟩ :=
    take_above_ok lawful tables tables₀ shape takes
  have apart := shape₀.apart (keeps.settings ▸ alone.1)
  obtain ⟨-, servers, _, _, row, -, until_⟩ := begun
  obtain ⟨live, tcp, work, first⟩ : x.row.state = .Live ∧ x.row.tcp = false ∧
      x.row.remaining = r.settings.work ∧ x.row.preferred = none := by
    rw [row]; exact ⟨rfl, rfl, rfl, rfl⟩
  have late : x.row.deadline.val ≤ 10000 := by
    rw [until_, opened]; simp [Witness.asked]
  have goes : x.Goes r₀.now := (goes_iff live).2 (by
    rw [now₀, now, until_, opened, now, work, settings]
    simp [Witness.asked, Witness.builder])
  have asks : ∃ k s, x.Asks r₀.settings k s := by
    obtain ⟨own, reach⟩ := reaches
    rw [addresses] at servers
    obtain ⟨_, _, ⟨_, call, rfl⟩, -, is_⟩ := List.forall₂_cons_left_iff.1 servers
    cases ok_inj (reach.symm.trans call)
    refine ⟨0#usize, _, (next_iff apart).2 ⟨by rw [is_]; rfl, ?_, ?_⟩⟩
    · rw [keeps.settings, settings, tcp]
      simp [askable, startOf, Witness.builder, lookup.ServerRow.EMPTY]
    · rw [first]
      simp [startOf, lookup.ServerRow.EMPTY]
  obtain ⟨r₁, t₁, gives, tables₁, shape₁, waits⟩ := nothing lawful tables₀ shape₀
    (fun conn mem => free conn (conns ▸ mem)) fun other y at_ used => by
      rw [keeps.settings] at at_
      by_cases same : other = slot
      · cases (same ▸ at_).symm.trans alone.1
        exact ⟨live, goes, tcp, asks, draw₀.trans drawn⟩
      · exact absurd (empty other y ((alone.2 other same).symm.trans at_)) used
  obtain ⟨time, reads⟩ := now_returns ⟨t₁, tables₁, shape₁⟩
  obtain ⟨taken, r₂, steps, t₂, tables₂, shape₂⟩ :=
    step_returns lawful ⟨t₁, tables₁, shape₁⟩ 10000#u64
  obtain ⟨_, ends⟩ := (sleeps _ r₀ r₁ time none
    (.call _ _ _ _ (.built _ _ _ built) (.above _ _ takes)) (fun asked _ mem => by
      simp at mem; rw [mem.1]; exact DnsLoaded.Example.origin_ok) gives reads rfl).1 nofun r₂
    (.step r₁ r₂ .start 10000#u64 nofun taken steps)
  have opened₁ : r₁.opened = 0#u64 := waits.opened.trans (keeps.opened.trans opened)
  have now₁ : r₁.now = 0#u64 := waits.now.trans (now₀.trans now)
  rcases step_ok lawful tables₁ tables₂ steps with ⟨-, -, refused⟩ | ⟨-, keeps₂, -, now₂, -, aged, -⟩
  · simp [opened₁, now₁] at refused
  obtain ⟨_, at₁, _, -, -, rfl⟩ := waits.held.at (keeps.settings ▸ alone.1)
  obtain ⟨_, at₂, over₂, is_, rfl⟩ := aged.at (waits.settings ▸ at₁)
  obtain ⟨_, _, call, t₃, tables₃, -⟩ := give_returns lawful ⟨t₂, tables₂, shape₂⟩
  cases ok_inj (ends.symm.trans call)
  obtain ⟨_, _, _, _, _, _, none_, -⟩ | ⟨noneOver, -⟩ := give_ok lawful tables₂ tables₃ shape₂ ends
  · cases none_
  cases over₂ with
  | none =>
    have := ((goes_iff (by exact live)).1 is_).1
    rw [keeps₂.opened, opened₁] at now₂
    simp at now₂ this
    omega
  | some why =>
    have := noneOver slot _ (keeps₂.settings ▸ at₂)
    simp [Held.become] at this

/-- A `wake` that always says now keeps a program busy that has given its draw. -/
theorem always_now_refuted : ¬ Sleeps sliceMemory Witness.builder fun r =>
    (do let now ← resolver.Resolver.impl.now sliceMemory r; ok (some now)) := by
  intro sleeps
  have lawful := sliceMemory_lawful
  obtain ⟨r, built⟩ := Witness.made
  obtain ⟨t, tables, shape⟩ := build_in_shaped lawful _ _ _ built
  obtain ⟨-, -, none_, t', tables', -, -, -, free, empty⟩ := built_ok lawful built
  cases tables.unique tables'
  let draw : Draw := { id := 0#u16, port := 4096#u16, case := Array.repeat 32#usize 0#u8 }
  have takes : resolver.Resolver.take_above sliceMemory r (.Entropy draw) =
      ok (.Consumed, { r with draw := some draw }) := by
    simp only [resolver.Resolver.take_above, none_]
  obtain ⟨r₁, t₁, gives, tables₁, shape₁, waits⟩ := nothing (r := { r with draw := some draw })
    lawful { tables with } { shape with } free fun slot x at_ used => absurd (empty slot x at_) used
  obtain ⟨now, reads⟩ := now_returns ⟨t₁, tables₁, shape₁⟩
  have held : r₁.draw = some draw := waits.draw.resolve_right fun ⟨_, slot, x, at_, live⟩ => by
    cases (empty slot x at_).symm.trans live
  obtain ⟨_, busy⟩ := (sleeps _ _ r₁ now (some now)
    (.call _ _ _ _ (.built _ _ _ built) (.above _ _ takes)) (fun _ _ mem => by simp at mem) gives
    reads (by simp only [reads, bind_ok])).2 (fun before => Nat.lt_irrefl _ (before now rfl)) draw
  simp only [resolver.Resolver.take_above, held] at busy
  cases ok_inj busy

end DnsResolver.Wrong
