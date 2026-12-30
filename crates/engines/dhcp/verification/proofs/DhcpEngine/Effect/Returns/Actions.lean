import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Values.Times
import DhcpEngine.Effect.Returns.Step
import DhcpEngine.Effect.Client.Decline
import DhcpEngine.Effect.Client.Release
import DhcpEngine.Effect.Client.Bind
import DhcpEngine.Effect.Client.StartInform
import DhcpEngine.Effect.Client.Boot

/-! # DHCP client commands and probe actions preserve the clock bounds -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem emit_selected_returns (ops : Supplied read cl inst) (h : Bounds c n)
    (k : Kind) (x : U32) : Finishes n (Client.emit_selected read cl inst c k x) := by
  rw [Client.emit_selected, DhcpEngineSend.message_eq, bind_ok]
  exact output_returns ops h _

theorem decline_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 80) (e : E) :
    Finishes (n+2) (Client.decline read cl inst source c e) := by
  obtain ⟨x, s, select, b⟩ := select_returns read cl inst draws h (by omega) e
  obtain ⟨t, emit, ht⟩ := emit_selected_returns ops b
    (.Decline (declineAddress c) (declineServer c)) x
  obtain ⟨u, restart, hu⟩ := restart_returns ops draws ht (by omega) e 10000#u64 (by decide)
  exact ⟨_, (decline_effect read cl inst source c e _).mpr (.run select emit restart), hu⟩

theorem release_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 80) (e : E) :
    Finishes (n+1) (Client.release read cl inst source c e) := by
  simp only [Client.release, core.option.Option.take]
  cases c.lease with
  | none => exact ⟨_, rfl, Bounds.more h (by omega)⟩
  | some l =>
    obtain ⟨x, s, select, b⟩ := select_returns read cl inst draws
      (c := { c with lease := none }) (n := n) (by exact h) (by omega) e
    obtain ⟨t, emit, ht⟩ := emit_selected_returns ops b
      (.Release l.configuration.address l.server) x
    simp only [select, emit, bind_ok, uncurry_apply_pair, fictionet_core.queue.Ring.impl.len]
    refine notice_returns ops ?_ _
    exact ht

theorem start_inform_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 80) (e : E) (addr : core.net.ip_addr.Ipv4Addr) :
    Finishes (n+2) (Client.start_inform read cl inst source c e addr) := by
  rw [Client.start_inform]
  refine Finishes.bind (transaction_returns read cl inst draws (n := n) ?_ (by omega) e) ?_
  · exact { h with start := h.time }
  intro s hs
  refine Finishes.bind (emit_returns ops hs _) ?_
  intro t ht
  exact schedule_returns read cl inst draws ht (by omega) e

theorem boot_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 80) (e : E) (saved : Option (Lease B)) :
    Finishes (n+1) (Client.boot read cl inst source c e saved) := by
  rw [Client.boot]
  refine Finishes.bind (restart_returns ops draws (n := n) ?_ (by omega) e _ (by decide)) ?_
  · exact { h with delay := by dsimp only; scalar_tac }
  intro s hs
  cases saved with
  | none => exact finish_here hs
  | some l =>
    obtain ⟨valid, eq, -⟩ := DhcpEngineValues.times_ok_spec l.t1 l.t2 l.expires
    simp only [eq, DhcpAddress.to_bits_eq, DhcpEngineValues.host_address_spec, bind_ok]
    split <;> exact ⟨_, rfl, hs⟩

theorem bind_returns (ops : Supplied read cl inst) (h : Bounds c n) :
    Finishes n (Client.bind read cl inst c) := by
  simp only [Client.bind, core.option.Option.take]
  cases c.candidate with
  | none => exact ⟨_, rfl, h⟩
  | some l =>
    obtain ⟨cfg, clone⟩ := clone_configuration ops.clone l.configuration
    simp only [uncurry_apply_pair, clone, bind_ok]
    refine Finishes.bind (clear_returns ops (n := n) ?_) ?_
    · exact h
    intro s hs
    refine Finishes.bind (notice_returns ops (n := n) ?_ _) ?_
    · exact hs
    intro t ht
    refine Finishes.bind (output_returns ops ht _) ?_
    intro u hu
    cases u.previous_address with
    | none => exact ⟨_, rfl, hu⟩
    | some old =>
      simp only [DhcpAddress.to_bits_eq, bind_ok]
      split
      · refine notice_returns ops ?_ _
        exact hu
      · exact ⟨_, rfl, hu⟩

end DhcpReturns
