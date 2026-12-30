import DhcpEngine.Effect.Received.Clone
import DhcpEngine.Effect.Client.ConfigurationClone
import DhcpEngine.Effect.Returns.Exchange
import DhcpEngine.Effect.Client.Choose
import DhcpEngine.Effect.Client.LeaseClone
import DhcpEngine.Effect.Client.OfferClone
import DhcpEngine.Effect.Client.GiveUp
import DhcpEngine.Effect.Client.Reached

/-! # Choosing from the offer table and using a remembered lease -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem clone_received (copy : Total cl.clone) (m : Received B) :
    Returns (Received.Insts.CoreCloneClone.clone cl m) := by
  obtain ⟨v, clone⟩ := copy m.payload
  exact ⟨_, (received_clone_effect cl m _).mpr (.run clone (rd := m.reading) rfl)⟩

theorem clone_configuration (copy : Total cl.clone) (cfg : Configuration B) :
    Returns (Configuration.Insts.CoreCloneClone.clone cl cfg) := by
  cases hs : cfg.source with
  | none => exact ⟨_, (configuration_clone_effect cl cfg _).mpr (.none hs)⟩
  | some m =>
    obtain ⟨r, clone⟩ := clone_received copy m
    exact ⟨_, (configuration_clone_effect cl cfg _).mpr (.some hs clone)⟩

theorem clone_lease (copy : Total cl.clone) (l : Lease B) :
    Returns (Lease.Insts.CoreCloneClone.clone cl l) := by
  obtain ⟨cfg, clone⟩ := clone_configuration copy l.configuration
  exact ⟨_, (lease_clone_effect cl l _).mpr ⟨cfg, clone, rfl⟩⟩

theorem clone_offer (copy : Total cl.clone) (row : Option (Offer B)) :
    ∃ offer, OfferCopy cl row offer := by
  cases row with
  | none => exact ⟨_, .none⟩
  | some o =>
    obtain ⟨r, clone⟩ := clone_received copy o.message
    exact ⟨_, .some ((offer_clone_effect cl o _).mpr (.run clone))⟩

theorem choose_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Finishes (n+1) (Client.choose read cl inst source c e) := by
  obtain ⟨rows, view⟩ := ops.offers c.offers
  by_cases empty : rows.val.length = 0
  · let reset : State := { c with choose_at := none, phase := .Selecting, offer_count := 0#usize }
    obtain ⟨s, retry, b⟩ := schedule_returns read cl inst draws (c := reset) (n := n)
      (by exact h) (by omega) e
    exact ⟨s, (choose_effect read cl inst source c e _).mpr (.empty view empty retry), b⟩
  have inside : 0 < rows.val.length := by scalar_tac
  have index : Slice.index_usize rows 0#usize = ok (rows.val[(0#usize).val]'inside) := by
    simp [Slice.index_usize, List.getElem?_eq_getElem inside]
  obtain ⟨o, copy⟩ := clone_offer ops.clone (rows.val[(0#usize).val]'inside)
  let s : State := { c with
    choose_at := none, phase := .Requesting, xid := chooseXid c o,
    tries := 1#u64, request_at := c.now, chosen := o }
  have b : Bounds s n := { h with request := h.time, tries := by dsimp only [s]; scalar_tac }
  obtain ⟨t, emit, ht⟩ := emit_returns ops b (.Select (chooseXid c o) (chooseServer o) (chooseAddress o))
  obtain ⟨u, retry, hu⟩ := schedule_returns read cl inst draws ht (by omega) e
  exact ⟨u, (choose_effect read cl inst source c e _).mpr (.run view index copy emit retry), hu⟩

theorem remember_returns (ops : Supplied read cl inst) (h : Bounds c n) :
    Finishes n (Client.fall_back read cl inst c) := by
  rw [Client.fall_back, Client.remembered_copy]
  cases c.remembered with
  | none => simp only [bind_ok]; exact finish_here h
  | some l =>
    obtain ⟨l', lease⟩ := clone_lease ops.clone l
    obtain ⟨cfg, config⟩ := clone_configuration ops.clone l'.configuration
    simp only [lease, config, bind_ok]
    refine Finishes.bind (notice_returns ops (n := n) ?_ _) ?_
    · exact h
    intro t ht
    exact ⟨_, rfl, ht⟩

theorem give_up_inform_returns (ops : Supplied read cl inst) (h : Bounds c n) :
    Finishes n (Client.give_up_inform read cl inst c) := by
  have defaults (s : State) (a : U32) : Returns (Client.defaults_configuration read cl inst s a) := by
    simp only [Client.defaults_configuration, broadcast_address, lift, bind_ok]
    split
    · exact ⟨_, rfl⟩
    cases s.fallback_mask with
    | none => exact ⟨_, rfl⟩
    | some mask =>
      dsimp only
      split <;> simp [Returns]
  obtain ⟨addr, addrEq⟩ : Returns (Client.inform_or_zero read cl inst c) := by
    rw [Client.inform_or_zero]
    cases c.inform_address <;> exact ⟨_, rfl⟩
  obtain ⟨cfg, config⟩ := defaults { c with next_at := none, phase := .Informed } addr
  rw [Client.give_up_inform, addrEq, bind_ok, config, bind_ok]
  refine notice_returns ops ?_ _
  exact h

theorem give_up_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 90) (e : E) :
    Finishes (n+1) (Client.give_up read cl inst source c e) := by
  have may : Returns (Client.may_fall_back read cl inst c) := by
    simp only [Client.may_fall_back, DhcpClientTimers.reached_eq, bind_ok]
    cases c.remembered <;> exact ⟨_, rfl⟩
  obtain ⟨b, eq⟩ := may
  simp only [Client.give_up, eq, bind_ok]
  have failed := fail_returns ops draws h hn e
  cases c.phase <;> try exact failed
  · dsimp only
    split
    · exact (remember_returns ops h).more (by omega)
    · exact failed
  · exact (give_up_inform_returns ops h).more (by omega)

end DhcpReturns
