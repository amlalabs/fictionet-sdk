import DhcpEngine.Effect.Client.RebootAddress
import DhcpEngine.Effect.Returns.Schedule
import DhcpEngine.Effect.Client.BeginRenewal
import DhcpEngine.Effect.Client.Start
import DhcpEngine.Effect.Client.KnownOrBroadcast
import DhcpEngine.Effect.Client.Expire
import DhcpEngine.Effect.Client.Fail

/-! # Starting an exchange and returning to the initial state -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem Finishes.bind {r : Result State} {k : Nat} {next : State → Result State}
    (first : Finishes n r) (rest : ∀ s, Bounds s n → Finishes k (next s)) :
    Finishes k (do let s ← r; next s) := by
  obtain ⟨s, run, hs⟩ := first
  rw [run, bind_ok]
  exact rest s hs

theorem Finishes.more {r : Result State} {k : Nat} (h : Finishes n r) (le : n ≤ k) :
    Finishes k r := by
  obtain ⟨s, run, hs⟩ := h
  exact ⟨s, run, Bounds.more hs le⟩

theorem finish_here (h : Bounds c n) : Finishes n (ok c) := ⟨_, rfl, h⟩

theorem begin_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) (rb : Bool) :
    Finishes (n+2) (Client.begin_renewal read cl inst source c e rb) := by
  have start : (renewStart c rb).val ≤ 2^62 := by
    unfold renewStart
    cases c.phase <;> try exact h.time
    cases rb <;> first | exact h.time | exact h.start
  rw [begin_renewal_eq]
  refine Finishes.bind (transaction_returns read cl inst draws (n := n) ?_ (by omega) e) ?_
  · exact { h with start := start }
  intro s hs
  refine Finishes.bind (emit_returns ops hs _) ?_
  intro t ht
  exact renewal_returns read cl inst draws ht (by omega) e _

theorem start_returns_client (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Finishes (n+2) (Client.start read cl inst source c e) := by
  rw [Client.start]
  refine Finishes.bind (clear_returns ops (n := n) ?_) ?_
  · exact { h with start := h.time }
  intro s hs
  refine Finishes.bind (transaction_returns read cl inst draws (n := n) ?_ (by omega) e) ?_
  · exact hs
  intro t ht
  rw [reboot_address_eq, bind_ok]
  refine Finishes.bind (n := n+1) ?_ ?_
  · cases rebootOf t with
    | some a =>
      refine emit_returns ops ?_ _
      exact ht
    | none =>
      simp only [DhcpEngineSend.known_or_broadcast_eq, bind_ok]
      refine emit_returns ops ?_ _
      exact ht
  intro u hu
  exact schedule_returns read cl inst draws hu (by omega) e

theorem expire_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) (addr : core.net.ip_addr.Ipv4Addr) :
    Finishes (n+1) (Client.expire read cl inst source c e addr) := by
  rw [Client.expire]
  refine Finishes.bind (notice_returns ops (n := n) ?_ _) ?_
  · exact h
  intro s hs
  exact restart_returns ops draws hs (by omega) _ _ (by decide)

theorem fail_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Finishes (n+1) (Client.fail read cl inst source c e) := by
  rw [Client.fail]
  refine Finishes.bind (notice_returns ops h _) ?_
  intro s hs
  exact restart_returns ops draws hs (by omega) _ _ (by decide)

end DhcpReturns
