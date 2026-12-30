import DhcpEngine.Effect.Returns.Output
import DhcpEngine.Effect.Client.Restart
import DhcpEngine.Effect.Client.ScheduleRenewal
import DhcpEngine.Effect.Client.NewTransaction
import DhcpEngine.Effect.Client.TransactionSequence

/-! # Retry, renewal and transaction arithmetic -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem word64 (k : Nat) (small : k ≤ U64.max) : ∃ x : U64, x.val = k :=
  ⟨UScalar.ofNatCore k (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

theorem next_index (h : Bounds c n) (hn : n ≤ 100) :
    ∃ i : U64, i.val = c.entropy_index.val + 1 := by
  have := h.draws
  exact word64 _ (by scalar_tac)

theorem schedule_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 100) (e : E) :
    Finishes (n+1) (Client.schedule_retry read cl inst source c e) := by
  obtain ⟨j, rand⟩ := draws.bounded e c.entropy_index 2000#u64
  have jv := drawn_le j 2000#u64
  obtain ⟨i, inc⟩ := next_index h hn
  have := h.time
  have cap := retryCenter_bounds (c.tries.val - 1)
  obtain ⟨t, tv⟩ := word64 (c.now.val + DhcpClientView.retryCenter (c.tries.val - 1) -
    1000 + (drawn j 2000#u64).val) (by scalar_tac)
  refine ⟨{ c with next_at := some t, entropy_index := i },
    (schedule_retry_effect read cl inst source c e _).mpr
      (.run (draw_of_bounded rand) (by scalar_tac) tv inc), ?_⟩
  exact { toTimesFit := h.toTimesFit
          draws := by have := h.draws; dsimp only; omega
          tries := h.tries.trans (by omega) }

theorem renewal_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 100) (e : E) (target : Option U64) :
    Finishes (n+1) (Client.schedule_renewal read cl inst source c e target) := by
  cases target with
  | some t =>
    obtain ⟨t', run, -⟩ := schedule_renewal_some_ok read cl inst source c e t h.time
    exact ⟨_, run, Bounds.more h (by omega)⟩
  | none =>
    obtain ⟨s, run, b⟩ := schedule_returns read cl inst draws h hn e
    exact ⟨s, (schedule_renewal_effect read cl inst source c e none s).mpr
      (.backoff ((schedule_retry_effect read cl inst source c e s).mp run)), b⟩

theorem restart_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 100) (e : E) (d : U64) (hd : d.val ≤ 2^62) :
    Finishes (n+1) (Client.restart read cl inst source c e d) := by
  obtain ⟨j, rand⟩ := draws.bounded e c.entropy_index 9000#u64
  have jv := drawn_le j 9000#u64
  obtain ⟨i, inc⟩ := next_index h hn
  have := h.time
  obtain ⟨t, tv⟩ := word64 (c.now.val + d.val + 1000 + (drawn j 9000#u64).val)
    (by scalar_tac)
  let reset : State := { c with
      next_at := some t, phase := Phase.Init, entropy_index := i,
      lease := none, candidate := none, chosen := none, remembered := none }
  have b : Bounds reset (n+1) := {
    toTimesFit := h.toTimesFit
    draws := by have := h.draws; dsimp only [reset]; omega
    tries := h.tries.trans (by omega) }
  obtain ⟨s, clear, hs⟩ := clear_returns ops b
  refine ⟨_, (restart_effect read cl inst source c e d _).mpr
    (.run (draw_of_bounded rand) (by scalar_tac) tv inc clear), ?_⟩
  exact { toTimesFit := hs.toTimesFit, draws := hs.draws, tries := by dsimp only; scalar_tac }

theorem select_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 100) (e : E) :
    ∃ xid s, Client.select_xid read cl inst source c e = ok (xid, s) ∧ Bounds s (n+1) := by
  obtain ⟨i, inc⟩ := next_index h hn
  have safe (id : U32) : Bounds ({ c with last_xid := some id, entropy_index := i } : State) (n+1) := {
    toTimesFit := h.toTimesFit
    draws := by have := h.draws; dsimp only; omega
    tries := h.tries.trans (by omega) }
  have seq := DhcpEngineSend.transaction_sequence_eq read cl inst c
  cases hs : (if c.config.sequential_identifiers then c.last_xid else none) with
  | none =>
    obtain ⟨x, word⟩ := draws.word e c.entropy_index
    exact ⟨_, _, (select_xid_effect read cl inst source c e _ _).mpr
      (.word (seq.trans (congrArg ok hs)) word inc), safe x⟩
  | some x =>
    exact ⟨_, _, (select_xid_effect read cl inst source c e _ _).mpr
      (.next (seq.trans (congrArg ok hs)) inc), safe _⟩

theorem transaction_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 100) (e : E) :
    Finishes (n+1) (Client.new_transaction read cl inst source c e) := by
  obtain ⟨x, s, sel, hs⟩ := select_returns read cl inst draws h hn e
  refine ⟨_, (new_transaction_effect read cl inst source c e _).mpr (.run sel), ?_⟩
  exact { hs with request := hs.time, tries := by dsimp only; scalar_tac }

end DhcpReturns
