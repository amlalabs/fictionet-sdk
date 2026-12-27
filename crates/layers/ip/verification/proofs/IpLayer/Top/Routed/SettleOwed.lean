import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.ReasonedRun
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.SetNow

/-! # What the time of a call does to a host with any static routes

`RoutedAt` is kept when the clock goes on (`ticked`), when the next hops IP remembers end (`set_now`), and when
the first messages owed no longer fit their paths and are dropped (`settles`, `settle_owed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerFrontFitting Machines IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- A host with the same Redirect in force, owing `left`. -/
theorem RoutedAt.with_host (at_ : RoutedAt mem c₀ h s st) {left : List StackBoundary.Frame}
    (inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 { s with host }
      { st.q with owed := left }) (redirect : redirOf host = redirOf s.host) :
    RoutedAt mem c₀ h { s with host } { st with q := { st.q with owed := left } } :=
  { at_ with inv, entries4 := by rw [redirect]; exact at_.entries4 }

/-- The clock goes on. -/
theorem RoutedAt.ticked (at_ : RoutedAt mem c₀ h s st) {eff : U64} (run : Host.tick mem s.host now = ok (eff, host)) :
    RoutedAt mem c₀ h { s with host } st ∧ host = { s.host with now := eff } ∧
      eff.val = max (callNow now).val s.host.now.val := by
  obtain ⟨_, _, post⟩ := host_tick_val mem s.host now
  cases Library.ok_inj (post.run.symm.trans run)
  have value := post.eff_val
  have below := at_.inv.nowBelowMax
  obtain rfl := post.host_eq
  exact ⟨at_.with_host (at_.inv.withNow (by omega) (by omega)) rfl, rfl, by rw [callNow_val]; omega⟩

/-- The clock goes on, and the next hops whose time has come are forgotten. -/
theorem RoutedInv.set_now {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (run : Host.set_now mem s.host now = ok host) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q ∧ redirOf host = redirOf s.host := by
  have value := set_now_now_val mem _ _ _ run
  have below := inv.nowBelowMax
  rw [callNow_val] at value
  rw [set_now_route_cache_eq] at run
  cases Library.ok_inj run
  dsimp only at value
  generalize (if callNow now > s.host.now then callNow now else s.host.now) = eff at value ⊢
  have inv := inv.withNow (now := eff) (by omega) (by omega)
  refine ⟨routedInv_frame inv [.last4, .last4Until, .last6, .last6Until] [] (by ip_frame_same)
    (by ip_frame_same) (by
      routed_frame_rest
      case last4 =>
        intro d nh same
        dsimp only at same
        split at same
        · cases same
        · exact inv.last4 d nh same
      case last4Redir =>
        intro set
        dsimp only
        split
        · rfl
        · exact inv.last4Redir set
      case routeCache =>
        refine ⟨fun some_ => ?_, fun src dst nh same => ?_⟩
        · dsimp only
          split
          · rfl
          · exact inv.routeCache.last4_empty some_
        · dsimp only at same ⊢
          split at same
          · cases same
          · rename_i later
            simp only [ite_eq_right later]
            exact inv.routeCache.last6_valid src dst nh same), rfl⟩

/-- The clock goes on, and the next hops whose time has come are forgotten. -/
theorem RoutedAt.set_now (at_ : RoutedAt mem c₀ h s st) (run : Host.set_now mem s.host now = ok host) :
    RoutedAt mem c₀ h { s with host } st :=
  at_.with_host (at_.inv.set_now run).1 (at_.inv.set_now run).2

/-- **`settle_owed` drops the first messages owed while they do not fit their paths**, each with an event of the rules
at any time `t` one asks for, and leaves the counters. A message still owed is what `LeftOwed` names. -/
theorem RoutedAt.settles (at_ : RoutedAt mem c₀ h s st) (now : U64) (t : Nat) :
    ∃ host left before, Host.settle_owed mem s.host now = ok host ∧
      ReasonedRun c₀ st (hostIds s.host) before { st with q := { st.q with owed := left } } (hostIds host) ∧
      (∀ e ∈ before, Between t e) ∧
      left <:+ st.q.owed ∧ RoutedAt mem c₀ h { s with host } { st with q := { st.q with owed := left } } ∧
      redirOf host = redirOf s.host ∧ (hostIds s.host).Idle (hostIds host) ∧ host.icmp.count = s.host.icmp.count ∧
      (0 < host.icmp.len.val → LeftOwed mem s.host now) ∧
      host.want_wake = s.host.want_wake ∧
      (host.now = s.host.now ∨ host.now.val = max (callNow now).val s.host.now.val) := by
  obtain ⟨entries, view, _⟩ := at_.inv.pmtu
  obtain ⟨active, cut, _⟩ := IpLayerPmtu.owed_cache6_spec mem s.host entries view
  let latest := core.cmp.impls.OrdU64.max now s.host.now
  obtain ⟨head, next, gone, left, fitted⟩ := front_fitting_loop_drops (mem := mem) (paths := active) (now := latest)
    (expiry := s.host.config.path_mtu_expiry_ms.2) (link := s.host.payload_max.2)
    (by have := at_.inv.pmax.payload6; omega) st.q.owed at_.inv.owed
  have front : icmp.Icmp.front_fitting mem s.host.icmp active s.host.payload_max.2
      (latest, s.host.config.path_mtu_expiry_ms.2) = ok (head, next) := by
    unfold icmp.Icmp.front_fitting
    simp only [Std.uncurry_apply_pair]
    rw [fitted.run, bind_ok]
    rfl
  have least : 68 ≤ h.config.mtu.val := by have := at_.inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  have suffix : left <:+ st.q.owed := ⟨gone, fitted.parts.symm⟩
  have dropped : RoutedAt mem c₀ h { s with host := { s.host with icmp := next } }
      { st with q := { st.q with owed := left } } :=
    at_.with_host (routedInv_frame at_.inv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.owed]
      (by ip_frame_same [fitted.count, fitted.size]) (by ip_frame_same) (by
        routed_frame_rest
        case owed => exact fitted.owes
        case owedWire => exact fun f member => at_.inv.owedWire f (suffix.subset member))) rfl
  have run : Rfc.Runs (· = st) (ReasonedStep c₀) (gone.map fun f => .evolved (.normal (.outTooBig t f)))
      { st with q := { st.q with owed := left } } := by
    have run := drops_run (S := ReasonedStep c₀) (fun owed => { st with q := { st.q with owed } })
      (fun f => .evolved (.normal (.outTooBig t f))) left gone fun f member rest => by
        obtain ⟨whole, version, limit, ⟨destination, to_, limited⟩, over⟩ := fitted.long f member
        obtain ⟨_, again, most⟩ := owed_limit_after mem _ _ _ _ _ _ _ at_.inv.pmtu at_.inv.pmax least at_.inv.agedLe _
          view _ cut latest (by rw [core.cmp.impls.OrdU64.max_val]; exact Nat.le_max_right _ _) destination
          (source6 f.bytes) (trafficClass6 f.bytes)
        cases Library.ok_inj (again.symm.trans limited)
        rw [← to_] at most
        have small := (at_.inv.owedWire f (by rw [fitted.parts]; exact List.mem_append_left _ member)).1.trans
          at_.inv.cfgOk.mtu_le
        have step : Whole.Step (st.hostConfig c₀) ipChoices { st.q with owed := f :: rest } (.outTooBig t f)
            { st.q with owed := rest } :=
          Whole.StepOutTooBigFacts.step (rest := rest)
            { owed_head := rfl, is_ipv6 := decide_eq_true ⟨whole, version⟩
              too_big := by rw [at_.host]; exact (min_lt_iff.mp (most.trans_lt over)).resolve_left (by omega)
              state_eq := rfl }
        refine ⟨⟨IpEvolvedStep.normal (st := { st with q := { st.q with owed := f :: rest } }) (by not_sets_host) _ id
          step, IpEvolvedEv.noEnd4 rfl⟩, trivial, fun _ _ _ more same => ?_⟩
        have := congrArg List.length same
        simp at this
        omega
    rwa [← fitted.parts] at run
  have between : ∀ e ∈ gone.map fun f => IpNativeRoutedEv.evolved (.normal (.outTooBig t f)), Between t e := by
    intro e member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact rfl
  have run : ReasonedRun c₀ st (hostIds s.host) _ _ (hostIds s.host) := .still run fun e member _ _ => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact IdsStep.still rfl
  have still : 0 < next.len.val → LeftOwed mem s.host now := fun some_ => ⟨_, _, _, next, view.read, cut, front, some_⟩
  rw [settle_owed_reads view.read cut front]
  split
  · obtain ⟨eff, host, post⟩ := host_tick_val mem { s.host with icmp := next } now
    obtain ⟨at_, same, value⟩ := dropped.ticked post.run
    dsimp only at same value
    subst same
    have idle : (hostIds s.host).Idle (hostIds { s.host with icmp := next, now := eff }) :=
      hostIds_idle rfl ((le_max_right _ _).trans_eq value.symm)
    exact ⟨_, left, _, by rw [post.run, bind_ok]; rfl, run.idle idle, between, suffix, at_, rfl, idle, fitted.count, still,
      rfl, .inr value⟩
  · exact ⟨_, left, _, rfl, run, between, suffix, dropped, rfl, .refl _, fitted.count, still, rfl, .inl rfl⟩

/-- The state that leaves. -/
theorem RoutedAt.settle_owed (at_ : RoutedAt mem c₀ h s st) (run : Host.settle_owed mem s.host now = ok host) :
    ∃ left, RoutedAt mem c₀ h { s with host } { st with q := { st.q with owed := left } } ∧
      host.want_wake = s.host.want_wake ∧
      s.host.now.val ≤ host.now.val ∧ host.now.val ≤ max (callNow now).val s.host.now.val := by
  obtain ⟨_, left, _, ran, _, _, _, left_, _, _, _, _, wake, clock⟩ := at_.settles now 0
  cases Library.ok_inj (ran.symm.trans run)
  replace clock := clock.imp_left (congrArg UScalar.val)
  exact ⟨left, left_, wake, by omega, by omega⟩

end IpLayerTop
