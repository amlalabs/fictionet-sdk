import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Effect.Constants

/-! # `timers` changes nothing at a calm instant

`discovery::Link::timers` at the link's clock leaves a state as it is when
nothing it reads is due there (`TimersCalm`): every DAD test, live Neighbor
Cache row and router timer runs out later (`TimersQuiescentFull`), every
failed row's hold runs out later, no solicitation waits while no source
address is assigned, the Router Solicitation check has nothing to retire,
and `due` is already `next_due`. `timers_noop` holds for any state with the
invariant, not only states `timers` itself produced. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- The Router Solicitation check of `timers` (`solicit_at <= now`, none
sent, the initial delay over) has nothing to retire: it already did. -/
def SolicitSettled (s : ArrayLink) : Prop :=
  (((decide (s.nd.solicit_at ≤ s.now) && decide (s.nd.solicitations = 0#u8)) &&
    decide (s.nd.enabled_at.val + 1001 ≤ s.now.val)) = true) → s.nd.solicit_at = core.num.U64.MAX

/-- What a quiet pass of `timers` (nothing but failed holds due) does to the
Neighbor Cache place `j`: keeps it, a failed row there not due, or empties
it, a failed row there due. -/
def QuietRow (s s' : ArrayLink) (j : Nat) : Prop :=
  (s'.nd.cache.val[j]? = s.nd.cache.val[j]? ∧
    ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → n.failed = true →
      s.now.val < n.deadline.val) ∨
  (∃ n, s.nd.cache.val[j]? = some n ∧ n.failed = true ∧ n.deadline.val ≤ s.now.val ∧
    s'.nd.cache.val[j]? = some nd.NO_NEIGHBOUR6)

/-- Nothing `timers` reads is due at the link's clock. -/
structure TimersCalm (s : ArrayLink) : Prop where
  quiescent : TimersQuiescentFull s
  failed : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
    s.now.val < nb.deadline.val
  want : nd.Nd.assigned_source Mem s.nd = ok 0#u128 →
    ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing
  solicit : SolicitSettled s
  due : discovery.Link.next_due Mem s = ok s.due

/-- **`timers` at a calm instant changes nothing.** -/
theorem timers_noop {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (calm : TimersCalm s) :
    discovery.Link.timers Mem s s.now = ok s := by
  have hq_s := calm.quiescent
  obtain ⟨s1, _, _, loop0⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := loop0.run
  have hs1_id : s1 = s := loop0.noop (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
  subst s1
  obtain ⟨s2, loop1⟩ :=
    timers_loop1_quiescent_pure 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
  have hl1 := loop1.run
  have hs2_id : s2 = s := loop1.noop (fun j _ hj nb hnb hnbz =>
    ⟨fun hlive hwn => hq_s.2.1 nb (List.mem_of_getElem? hnb) hnbz hlive hwn,
      fun hbf => calm.failed nb (List.mem_of_getElem? hnb) hnbz hbf,
      fun has0 => calm.want has0 nb (List.mem_of_getElem? hnb) hnbz⟩)
  subst s2
  have hl2 : discovery.Link.timers_loop2 Mem s s.now 0#usize = ok (timerLinkFields s) :=
    timers_loop2_noop 2 s s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
    rwa [this] at hr
  have hsol_noop : (if (((decide (s.nd.solicit_at ≤ s.now) && decide (s.nd.solicitations = 0#u8)) &&
      decide (s.nd.enabled_at.val + 1001 ≤ s.now.val)) = true) then ok core.num.U64.MAX
      else ok s.nd.solicit_at) = ok s.nd.solicit_at := by
    by_cases hc : (((decide (s.nd.solicit_at ≤ s.now) && decide (s.nd.solicitations = 0#u8)) &&
        decide (s.nd.enabled_at.val + 1001 ≤ s.now.val)) = true)
    · rw [ite_eq_left hc, calm.solicit hc]
    · rw [ite_eq_right hc]
  have h1001v : (1001#u64).val = 1001 := rfl
  have hs_repack : ({
      medium := s.medium, receive_limit := s.receive_limit, device_mtu := s.device_mtu,
      address := s.address, addresses := s.addresses,
      addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
      broadcasts_capacity := s.broadcasts_capacity, broadcasts_len := s.broadcasts_len,
      neighbours := s.neighbours, neighbours_used := s.neighbours_used,
      neighbour_hint := s.neighbour_hint, keep_ms := s.keep_ms, unreachable_ms := s.unreachable_ms,
      resolution_serial := s.resolution_serial,
      nd := { s.nd with solicit_at := s.nd.solicit_at },
      owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
      owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
      upward_notices := s.upward_notices,
      now := s.now, due := s.due, arp_due := s.arp_due, deferred := s.deferred,
      last_deferral := s.last_deferral, prior_deferral := s.prior_deferral } : ArrayLink) = s := by
    cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd' _ _ _ _ _ _ _ _ _ _ => cases nd'; rfl
  unfold discovery.Link.timers
  rw [hl0, Std.bind_ok]
  simp only [uncurry_apply_pair, hl1, Std.bind_ok, hl2, h1001, elapsed_spec, h1001v, hsol_noop]
  rw [hs_repack, calm.due, Std.bind_ok]

end LinkLayerNdBridge
