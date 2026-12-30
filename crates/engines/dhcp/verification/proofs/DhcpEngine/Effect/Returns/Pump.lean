import DhcpEngine.Effect.Returns.Choose
import DhcpEngine.Effect.Returns.Retry
import DhcpEngine.Effect.Client.Timer
import DhcpEngine.Effect.Client.FireTimer
import DhcpEngine.Effect.Client.PumpLoop

/-! # Three timer rounds always return and leave the clock in range -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpClientTimers

def Fired (n : Nat) (call : Result (Bool × State)) : Prop :=
  ∃ r, call = ok r ∧ Bounds r.2 n

private theorem fired {r : Result State} (h : Finishes n r) :
    Fired n (do let s ← r; ok (true, s)) := by
  obtain ⟨s, run, hs⟩ := h
  rw [run, bind_ok]
  exact ⟨_, rfl, hs⟩

theorem ordinary_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) (t : Timer) :
    Fired (n+2) (Client.fire_ordinary read cl inst source c e t) := by
  obtain ⟨b, room⟩ := output_room_returns ops c
  simp only [Client.fire_ordinary, room, bind_ok]
  split
  · have stop := fired ((give_up_returns ops draws h hn e).more (k := n+2) (by omega))
    cases t with
    | Choose => exact fired ((choose_returns ops draws h hn e).more (by omega))
    | Start => exact fired (start_returns_client ops draws h hn e)
    | Retry => exact fired (retry_returns ops draws h hn e)
    | _ => exact stop
  · exact ⟨_, rfl, Bounds.more h (by omega)⟩

theorem fire_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Fired (n+2) (Client.fire read cl inst source c e) := by
  have start := h.start
  have timer := timer_eq read cl inst c (by omega)
  cases ht : timerOf c with
  | none =>
    rw [fire_of_timer read cl inst source e c none (timer.trans (congrArg ok ht))]
    exact ⟨_, rfl, Bounds.more h (by omega)⟩
  | some t =>
    rw [fire_of_timer read cl inst source e c (some t) (timer.trans (congrArg ok ht))]
    cases t with
    | Expire => exact fired ((expire_returns ops draws h hn e _).more (by omega))
    | CandidateExpire =>
      exact fired ((restart_returns ops draws h (by omega) e 0#u64 (by decide)).more (by omega))
    | Rebind => exact fired (begin_returns ops draws h hn e true)
    | Renew => exact fired (begin_returns ops draws h hn e false)
    | Start => exact ordinary_returns ops draws h hn e .Start
    | GiveUp => exact ordinary_returns ops draws h hn e .GiveUp
    | Retry => exact ordinary_returns ops draws h hn e .Retry
    | Choose => exact ordinary_returns ops draws h hn e .Choose

private theorem round_returns {c : State} {n : Nat} (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (e : E) (r : U8) (small : n + 2*r.val ≤ 90) :
    Finishes (n + 2*r.val) (Client.pump_loop read cl inst source c e r) := by
  rw [Client.pump_loop]
  split
  · obtain ⟨⟨b, s⟩, run, hs⟩ := fire_returns ops draws h (by omega) e
    simp only [run, bind_ok, uncurry_apply_pair]
    split
    · obtain ⟨k, sub, kv, -⟩ := Library.ok_of_spec
        (U8.sub_spec (x := r) (y := 1#u8) (by scalar_tac))
      rw [sub, bind_ok]
      exact (round_returns ops draws (c := s) hs e k (by scalar_tac)).more (by scalar_tac)
    · rw [Client.pump_loop]
      simp only [show ¬ (0#u8 > 0#u8) by decide, ↓reduceIte]
      exact ⟨_, rfl, Bounds.more (c := s) hs (by scalar_tac)⟩
  · exact ⟨_, rfl, Bounds.more h (by omega)⟩
termination_by r.val
decreasing_by scalar_tac

theorem pump_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 80) (e : E) :
    Finishes (n+6) (Client.pump read cl inst source c e) := by
  rw [pump_eq]
  exact round_returns ops draws h e 3#u8 (by scalar_tac)

end DhcpReturns
