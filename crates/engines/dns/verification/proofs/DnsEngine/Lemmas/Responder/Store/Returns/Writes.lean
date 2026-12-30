import DnsEncReturnsEmit
import DnsEngine.Lemmas.Responder.Store.Returns.Copy
import DnsEngine.Lemmas.Responder.Store.Returns.SameOctets
import DnsEngine.Lemmas.Responder.Store.Returns.Searches

/-! # Every write to the tables returns

After each write the tables are as readable as before (`Loadable`), so the next one returns too. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

/-- The octets are at the end of those in use, or none more are in use. -/
@[step]
theorem append_returns (lawful : DnsResponderArena.MemoryLawful MI) (x : Slice U8) (loadable : Loadable MI capacity s) :
    responder.store.Server.append MI s x ⦃ at_ s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ∧
      s'.blocked_len = s.blocked_len ∧ ∀ start, at_ = .Ok start → start.val + x.length ≤ capacity.octets ⦄ := by
  unfold responder.store.Server.append
  obtain ⟨zones, records, blocked, octets, stage, _, _, _, _, _, _⟩ := id loadable
  step*
  all_goals grind [Loadable]

@[step]
theorem append_staged_returns (lawful : DnsResponderArena.MemoryLawful MI) (count : Usize) (loadable : Loadable MI capacity s)
    (staged : count.val ≤ capacity.stage) :
    responder.store.Server.append_staged MI s count ⦃ at_ s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ∧
      s'.blocked_len = s.blocked_len ∧ ∀ start, at_ = .Ok start → start.val + count.val ≤ capacity.octets ⦄ := by
  unfold responder.store.Server.append_staged
  obtain ⟨zones, records, blocked, octets, stage, _, _, _, _, _, _⟩ := id loadable
  step*
  all_goals grind [Loadable]

attribute [step] DnsEncReturns.emitter_returns DnsEncReturns.emit_returns

@[step]
theorem encodable_returns (lawful : DnsResponderArena.MemoryLawful MI) (owner owner_len : Usize) (kind class_ : U16)
    (data data_len : Usize) (loadable : Loadable MI capacity s) (short : owner_len.val ≤ 255)
    (ownerIn : owner.val + owner_len.val ≤ capacity.octets) (dataIn : data.val + data_len.val ≤ capacity.octets)
    (staged : data_len.val ≤ capacity.stage) :
    responder.store.Server.encodable MI s owner owner_len kind class_ data data_len ⦃ _ s' =>
      Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  unfold responder.store.Server.encodable
  obtain ⟨zones, records, blocked, octets, stage, _, _, _, _, _, _⟩ := id loadable
  step*
  · rename_i outcome _ _
    obtain ⟨_, _⟩ := outcome
    step*
    all_goals grind [Loadable]
  · grind [Loadable]

@[step]
theorem push_row_returns (lawful : DnsResponderArena.MemoryLawful MI) (row : responder.RecordRow) (loadable : Loadable MI capacity s)
    (data : row.data.val + row.data_len.val ≤ capacity.octets) :
    responder.store.Server.push_row MI s row ⦃ fun s' => Loadable MI capacity s' ∧ s.records_len.val ≤ s'.records_len.val ⦄ := by
  unfold responder.store.Server.push_row
  obtain ⟨zones, records, blocked, octets, stage, _, _, _, _, _, _⟩ := id loadable
  step*
  all_goals grind [Loadable, Holds, DataInside]

@[step]
theorem set_row_returns (lawful : DnsResponderArena.MemoryLawful MI) (i : Usize) (row : responder.RecordRow)
    (loadable : Loadable MI capacity s) (inside : i.val < capacity.records) (data : row.data.val + row.data_len.val ≤ capacity.octets) :
    responder.store.Server.set_row MI s i row ⦃ fun s' => Loadable MI capacity s' ∧ s'.records_len = s.records_len ⦄ := by
  unfold responder.store.Server.set_row
  obtain ⟨zones, records, blocked, octets, stage, _, _, _, _, _, _⟩ := id loadable
  step*
  all_goals grind [Loadable, Holds, DataInside]

@[step]
theorem mirror_cut_loop_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X)
    (z : Usize) (x : Slice U8) (class_ : U16) (outer : Option Usize) (before i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x)
    (inUse : before.val ≤ s.records_len.val) :
    responder.store.Server.mirror_cut_loop MI s z x class_ outer before i ⦃ fun s' =>
      Loadable MI capacity s' ∧ s.records_len.val ≤ s'.records_len.val ⦄ := by
  rw [responder.store.Server.mirror_cut_loop]
  step*
  split <;> step*
termination_by before.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem move_below_loop_returns (lawful : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X)
    (from_ to_ : Usize) (x : Slice U8) (n i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy x) (inUse : n.val ≤ s.records_len.val) :
    responder.store.Server.move_below_loop MI s from_ to_ x n i ⦃ fun s' =>
      Loadable MI capacity s' ∧ s.records_len.val ≤ s'.records_len.val ⦄ := by
  rw [responder.store.Server.move_below_loop]
  have := loadable.recordsInUse
  step*
  split <;> step*
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

end DnsStoreReturns
