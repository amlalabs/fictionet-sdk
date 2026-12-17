import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Settle

/-! Actual routed owed-ring settling for an arriving IPv6 control packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The native owed-ring settle drops exactly the oversized prefix, preserves
the live route table, and supplies the actual remaining-frame witness. -/
theorem settle_owed_native_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) :
    let t := max (callTime now) s.host.now.val
    ∃ ring clock q' drops,
      Host.settle_owed (ipMem R MB) s.host now = ok { s.host with icmp := ring, now := clock } ∧
      q.owed = drops ++ q'.owed ∧ q' = { q with owed := q'.owed } ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (drops.map (Whole.Ev.outTooBig t)) q' ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, now := clock } } q' ∧
      ring.count = s.host.icmp.count ∧
      (drops = [] → clock = s.host.now ∧ ring = s.host.icmp) ∧
      (drops ≠ [] → clock.val = t) ∧
      (0 < ring.len.val → LeftOwed (ipMem R MB) s.host now) := by
  intro t
  let mem := ipMem R MB
  obtain ⟨post⟩ := settle_owed_native_unaged inv.toEvolvedCleared now t
  obtain ⟨entries, active, head, read, take, fits⟩ := post.ring_eq
  have actual := native_settle_owed_eq_of_front (host := s.host) read take fits
  have cleared := native_settle_owed_eq_of_front (host := { s.host with redirect4_set := false, last4 := (0#u32, none) })
    read take fits
  have run := post.run
  rw [cleared] at run
  have runRestored : Host.settle_owed mem s.host now = ok { s.host with icmp := post.ring, now := post.clock } := by
    rw [actual]
    by_cases changed : (post.ring.len != s.host.icmp.len) = true
    · simp only [changed, ↓reduceIte] at run ⊢
      obtain ⟨eff, host, tick⟩ := host_tick_val mem { s.host with icmp := post.ring } now
      obtain ⟨effClear, hostClear, tickClear⟩ := host_tick_val mem
        { s.host with redirect4_set := false, last4 := (0#u32, none), icmp := post.ring } now
      rw [tickClear.run, bind_ok, tickClear.host_eq] at run
      have sameClock := congrArg Host.now (Result.ok_injective run)
      have eqEff : eff = effClear := UScalar.eq_of_val_eq (tick.eff_val.trans tickClear.eff_val.symm)
      rw [tick.run, bind_ok, tick.host_eq]
      exact congrArg (fun time : U64 => ok { s.host with icmp := post.ring, now := time }) (eqEff.trans sameClock)
    · simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at run ⊢
      have sameClock : s.host.now = post.clock := congrArg Host.now run
      rw [← sameClock]
  let next : Whole.State := { post.state with paths := { post.state.paths with routes := q.paths.routes } }
  have sameNext : next = { q with owed := post.state.owed } := by
    dsimp only [next]
    rw [post.stateEq]
  have models : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (post.drops.map (Whole.Ev.outTooBig t)) next := by
    have lifted := runs_outTooBig_restore_routes_ps (rs := q.paths.routes) post.runs
      (fun e mem => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp mem; exact ⟨t, f, rfl⟩)
    have sameStart : { ({ q with paths := { q.paths with routes := [] } } : Whole.State) with
        paths := { ({ q with paths := { q.paths with routes := [] } } : Whole.State).paths with routes := q.paths.routes } } = q := by
      cases q
      cases ‹HostPaths›
      rfl
    rwa [sameStart] at lifted
  have clockLe : s.host.now.val ≤ post.clock.val := by
    by_cases silent : post.drops = []
    · rw [(post.none_dropped silent).1]
    · rw [post.now_eq silent]
      exact Nat.le_max_right _ _
  have clockLt : post.clock.val < U64.max := post.inv.nowBelowMax
  have ringCount : post.ring.count = s.host.icmp.count := by
    have frozen := post.inv.ringFrozen
    rw [post.stateEq] at frozen
    exact UScalar.eq_of_val_eq (frozen.symm.trans inv.ringFrozen)
  have kept : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := post.ring, now := post.clock } } next := by
    have retained := inv.with_now clockLe clockLt
    rw [sameNext]
    exact { retained with
      pmax := retained.pmax.frame rfl rfl rfl, owed := post.inv.owed
      routeCache := ⟨retained.routeCache.last4_empty, retained.routeCache.last6_valid⟩
      icmpCountHalf := by show post.ring.count.val + post.ring.count.val ≤ _; rw [ringCount]; exact retained.icmpCountHalf
      icmpSizeMtu := post.inv.icmpSizeMtu, icmpSizeMax := post.inv.icmpSizeMax, owedWire := post.inv.owedWire
      ringFrozen := by show q.ring = post.ring.count.val; rw [ringCount]; exact retained.ringFrozen }
  exact ⟨post.ring, post.clock, next, post.drops, runRestored, post.owedEq, sameNext, models,
    kept, ringCount, post.none_dropped, post.now_eq, fun positive => ⟨entries, active, head, post.ring, read, take, fits, positive⟩⟩

end StackGlue.Poll
