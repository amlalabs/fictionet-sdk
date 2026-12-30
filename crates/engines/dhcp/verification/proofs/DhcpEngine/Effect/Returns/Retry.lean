import DhcpEngine.Effect.Returns.Exchange
import DhcpEngine.Effect.Client.Retry
import DhcpEngine.Effect.Client.RenewalOrigin
import DhcpEngine.Effect.Client.RetryRequestAt
import DhcpEngine.Effect.Client.PrepareDiscover
import DhcpEngine.Effect.Client.Elapsed
import DhcpEngine.Effect.Client.Resend

/-! # The retry path consumes at most two draws -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem prepare_returns (ops : Supplied read cl inst) (h : Bounds c n) (old : U32) :
    Finishes n (Client.prepare_discover read cl inst c old) := by
  simp only [Client.prepare_discover, elapsed_eq, DhcpAddress.broadcast_eq, bind_ok]
  split
  · refine Finishes.bind (clear_returns ops (n := n) ?_) ?_
    · exact h
    intro s hs
    exact ⟨_, rfl, hs⟩
  · exact ⟨_, rfl, h⟩

private theorem resend_returns (s : State) : Returns (Client.resend read cl inst s) := by
  rw [Client.resend]
  cases s.phase <;> dsimp only <;> try split
  all_goals first | exact ⟨_, rfl⟩ | simp [Returns]

theorem retry_send_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 95) (e : E) (old : U32) :
    Finishes (n+1) (Client.retry_send read cl inst source c e old) := by
  rw [Client.retry_send]
  refine Finishes.bind (n := n) ?_ ?_
  · cases c.phase <;> first | exact finish_here h | exact prepare_returns ops h _
  intro s hs
  obtain ⟨r, run⟩ := resend_returns (read := read) (cl := cl) (inst := inst) s
  rw [run, bind_ok]
  cases r with
  | Nothing => exact ⟨_, rfl, Bounds.more hs (by omega)⟩
  | Backoff kind =>
    refine Finishes.bind (emit_returns ops hs _) ?_
    intro t ht
    exact schedule_returns read cl inst draws ht (by omega) e
  | Renewal kind target =>
    refine Finishes.bind (emit_returns ops hs _) ?_
    intro t ht
    exact renewal_returns read cl inst draws ht (by omega) e _

private theorem xid_returns (draws : Draws source) (s : State) (e : E) :
    Returns (Client.retransmission_xid read cl inst source s e) := by
  rw [Client.retransmission_xid]
  split
  · split
    · exact ⟨_, rfl⟩
    · exact draws.word e _
  · exact ⟨_, rfl⟩

theorem retry_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Finishes (n+2) (Client.retry read cl inst source c e) := by
  obtain ⟨id, xid⟩ := xid_returns (read := read) (cl := cl) (inst := inst) draws c e
  have used : ∃ k, Client.retransmission_draws read cl inst c = ok k ∧ k.val ≤ 1 := by
    rw [Client.retransmission_draws]
    split <;> exact ⟨_, rfl, by decide⟩
  obtain ⟨k, use, kv⟩ := used
  have tries := h.tries
  have index := h.draws
  obtain ⟨t, inc, tv⟩ := Library.ok_of_spec
    (U64.add_spec (x := c.tries) (y := 1#u64) (by scalar_tac))
  obtain ⟨i, add, iv⟩ := Library.ok_of_spec
    (U64.add_spec (x := c.entropy_index) (y := k) (by scalar_tac))
  simp only [Client.retry, xid, use, inc, bind_ok, retry_request_at_eq, renewal_origin_eq,
    ← apply_ite ok, add]
  refine retry_send_returns ops draws (n := n+1) ?_ (by omega) e _
  refine { h with request := ?_, draws := ?_, tries := ?_ }
  · dsimp only
    split
    · split <;> first | exact h.request | exact h.time
    · exact h.request
  · dsimp only; omega
  · dsimp only; scalar_tac

end DhcpReturns
