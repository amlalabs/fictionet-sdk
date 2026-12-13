import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Recv.Advertised
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Lemmas.Nd.Recv.AdvertisedTime
import LinkLayer.Inv.State.DeferredNowFresh

/-! # The parameters notice a Router Advertisement owes IP

`ra_notice` and `advertisement_report`, used by `router_advertised_spec`.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

open _root_.Link.Calls in
theorem ra_notice (n : NdState) (selected : Option Link.Nd.Ip6) (cap : Nat)
    (changed listed : Prop) [Decidable changed] [Decidable listed]
    (len : Nat) (told : Option Link.Nd.Ip6)
    (hLen : len = if (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < cap then
      n.owedUp.length + 1 else n.owedUp.length)
    (hTold : told = if (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < cap then
      selected else n.routerTold) :
    let message := .parameters (n.vars.parameters selected)
    let extra := if n.owedUp.length < len then [message] else []
    let report := changed ∧ told = n.routerTold
    { n with
      owedUp := pushOwedUp (some cap) (n.owedUp ++ extra) (if report then [message] else [])
      routerTold := if report ∧ len < cap then selected else told } =
      if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell (some cap) selected else n := by
  by_cases requested : listed ∧ selected ≠ n.routerTold
  · by_cases room : n.owedUp.length < cap
    · have full : ¬ cap ≤ n.owedUp.length := by omega
      simp [hLen, hTold, requested, room, NdState.tell, pushOwedUp, full]
    · have full : cap ≤ n.owedUp.length := by omega
      simp [hLen, hTold, requested, room, NdState.tell, pushOwedUp, full]
  · by_cases room : n.owedUp.length < cap
    · have full : ¬ cap ≤ n.owedUp.length := by omega
      by_cases params : changed <;>
        simp [hLen, hTold, requested, room, params, NdState.tell, pushOwedUp, full]
    · have full : cap ≤ n.owedUp.length := by omega
      by_cases params : changed <;>
        simp [hLen, hTold, requested, room, params, NdState.tell, pushOwedUp, full]

theorem advertisement_report (before s : ArrayLink) (told : U128)
    (head : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (limit : s.upward_notices.val ≤ 32) (next : s.nd.router_next.val < 2) :
    let report := (((s.nd.cur_hop_limit != before.nd.cur_hop_limit) ||
      (s.nd.link_mtu != before.nd.link_mtu)) && (s.nd.router_told = told))
    let router := selectedRouter s.nd
    ∃ out, LinkEffect.RaReport Mem before told s out ∧
      out = { s with
        nd := { s.nd with router_told := out.nd.router_told }
        owed_up := out.owed_up
        owed_up_len := out.owed_up_len } ∧
      out.owed_up_len.val ≤ 32 ∧
      out.nd.router_told = (if report = true ∧ s.owed_up_len.val < s.upward_notices.val
        then router else s.nd.router_told) ∧
      (ringElems out.owed_up.val out.owed_up_start.val out.owed_up_len.val 32).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
          (if report then [.parameters (readParameters
            { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router })] else []) := by
  intro report router
  by_cases changed : report = true
  · obtain ⟨out, run, frame, len, notified, ring⟩ := owe_parameters_spec s head length limit next
    refine ⟨out, .report changed run, frame, len, ?_, ?_⟩
    · by_cases room : s.owed_up_len.val < s.upward_notices.val
      · rw [ite_eq_left ⟨changed, room⟩]
        rwa [ite_eq_left room] at notified
      · rw [ite_eq_right (fun both => room both.2)]
        rwa [ite_eq_right room] at notified
    · rw [ite_eq_left changed]
      exact ring
  · refine ⟨s, .quiet (Bool.eq_false_iff.mpr changed), rfl, length, ?_, ?_⟩
    · rw [ite_eq_right (fun both => changed both.1)]
    · rw [ite_eq_right changed, _root_.Link.Calls.pushOwedUp_nil]

end LinkLayerNdRecv
