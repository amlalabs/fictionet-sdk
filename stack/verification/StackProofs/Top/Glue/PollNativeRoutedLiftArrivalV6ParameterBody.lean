import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6DecodeError
import StackProofs.Top.Glue.PollNativeRoutedLiftSettleOwed

/-! Actual report and full owed-ring outcomes after native IPv6 decode failure. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native report dispatch takes an available slot after exactly the reached
owed-prefix settle, or leaves the original full ring waiting for Prepare. -/
theorem native_v6_parameter_arrival_routed_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (fits : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ s', nativeV6ParameterArrival s now link p problem = ok (.Done, s') ∧
      ((s' = s ∧ LeftOwed (ipMem R MB) s.host now) ∨
      ∃ (drops : List StackBoundary.Frame) (qs : Whole.State) (owe : Option StackBoundary.Frame) (sg6 : Option U128),
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        (∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst (callTime now) (some gw.bv)) ∧
        let next := { qs.owe qs.paths owe with errors6 := qs.errors6 ++ (owe.map (fun _ => callTime now)).toList }
        TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qs
          (.reject6 (callTime now) (wire p.val) (castOf link != .unicast) err owe) next ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' next ∧ s'.host.now.val = callTime now ∧ redirOf s'.host = redirOf s.host) := by
  classical
  let mem := ipMem R MB
  have ready {host : StackHost R MB} {qs : Whole.State}
      (stable : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host } qs)
      (redirect : redirOf host = redirOf s.host)
      (clock : host.now.val ≤ callTime now) (room : ¬ host.icmp.len ≥ host.icmp.count) :
      ∃ s' owe sg6,
        (do
          let (time, ticked) ← Host.tick mem host now
          let next ← v6.parameter mem ticked time link p problem
          ok ((.Done : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken),
            { s with host := next })) = ok (.Done, s') ∧
        (∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst (callTime now) (some gw.bv)) ∧
        let next := { qs.owe qs.paths owe with errors6 := qs.errors6 ++ (owe.map (fun _ => callTime now)).toList }
        TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qs
          (.reject6 (callTime now) (wire p.val) (castOf link != .unicast) err owe) next ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' next ∧ s'.host.now.val = callTime now ∧ redirOf s'.host = redirOf s.host := by
    obtain ⟨eff, _, tick⟩ := host_tick_val mem host now
    have effTime : eff.val = callTime now := by
      rw [tick.eff_val]
      change max host.now.val (callTime now) = _
      exact Nat.max_eq_right clock
    have bounded : eff.val < U64.max := by
      rw [effTime]
      have positive : 0 < U64.max := by rw [U64.max_eq]; decide
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    have ticked := stable.with_now (show host.now.val ≤ eff.val by rwa [effTime]) bounded
    have ticked' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6
        { s with host := { host with now := eff } } qs := ticked
    obtain ⟨nextHost, owe, sg6, run, route, step, nextInv, keep, keptRedirect⟩ :=
      native_v6_parameter_routed_taking fits ticked' eff rfl link p problem err h40 version addressed decoded code pointer group
        (Nat.lt_of_not_ge room)
    dsimp only at run keep
    refine ⟨{ s with host := nextHost }, owe, sg6, ?_,
      by simpa only [effTime] using route, by simpa only [effTime] using step,
      by simpa only [effTime] using nextInv, by change nextHost.now.val = _; rw [keep]; exact effTime, keptRedirect.trans redirect⟩
    rw [tick.run, bind_ok, tick.host_eq]
    change (do
      let result ← v6.parameter (ipMem R MB) { host with now := eff } eff link p problem
      ok ((.Done : fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken),
        { s with host := result })) = _
    rw [run, bind_tc_ok]
  by_cases full : s.host.icmp.len ≥ s.host.icmp.count
  · obtain ⟨ring, clock, qs, drops, settle, owed, shape, models, staged, count, same, clockExact, left⟩ :=
      settle_owed_native_routed inv now
    have maxTime : max (callTime now) s.host.now.val = callTime now := Nat.max_eq_left admitted
    rw [maxTime] at models clockExact
    by_cases stillFull : ring.len ≥ ring.count
    · have dropsEmpty : drops = [] := by
        have queued := inv.owed.frames_len
        have retained := staged.owed.frames_len
        change qs.owed.length = ring.len.val at retained
        have counts := congrArg List.length owed
        rw [List.length_append, queued, retained] at counts
        have bounded := inv.owed.len_le
        have order : ring.count.val ≤ ring.len.val := stillFull
        rw [count] at order
        exact List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨clockSame, ringSame⟩ := same dropsEmpty
      have pos : 0 < ring.len.val := by
        have nonzero : 0 < s.host.icmp.count.val := inv.owed.count_pos
        have lenCount : ring.count.val ≤ ring.len.val := stillFull
        rw [count] at lenCount
        exact nonzero.trans_le lenCount
      refine ⟨s, ?_, Or.inl ⟨rfl, left pos⟩⟩
      unfold nativeV6ParameterArrival
      simp only [full, ↓reduceIte, settle, bind_ok, clockSame, ringSame]
    · have clockLe : clock.val ≤ callTime now := by
        by_cases empty : drops = []
        · rw [(same empty).1]; exact admitted
        · exact (clockExact empty).le
      obtain ⟨s', owe, sg6, run, route, step, kept, readClock, redirect⟩ := ready staged rfl clockLe stillFull
      refine ⟨s', ?_, Or.inr ⟨drops, qs, owe, sg6, shape, models, route, step, kept, readClock, redirect⟩⟩
      unfold nativeV6ParameterArrival
      simp only [full, ↓reduceIte, settle, bind_ok, stillFull]
      exact run
  · obtain ⟨s', owe, sg6, run, route, step, kept, readClock, redirect⟩ := ready inv rfl admitted full
    refine ⟨s', ?_, Or.inr ⟨[], q, owe, sg6, rfl, .nil rfl, route, step, kept, readClock, redirect⟩⟩
    unfold nativeV6ParameterArrival
    simp only [full, ↓reduceIte]
    exact run

/-- The same with nothing taken in. -/
theorem native_v6_parameter_arrival_routed_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ s', nativeV6ParameterArrival s now link p problem = ok (.Done, s') ∧
      ((s' = s ∧ LeftOwed (ipMem R MB) s.host now) ∨
      ∃ (drops : List StackBoundary.Frame) (qs : Whole.State) (owe : Option StackBoundary.Frame) (sg6 : Option U128),
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        (∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst (callTime now) (some gw.bv)) ∧
        let next := { qs.owe qs.paths owe with errors6 := qs.errors6 ++ (owe.map (fun _ => callTime now)).toList }
        Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qs
          (.reject6 (callTime now) (wire p.val) (castOf link != .unicast) err owe) next ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' next ∧ s'.host.now.val = callTime now ∧ redirOf s'.host = redirOf s.host) := by
  have law := native_v6_parameter_arrival_routed_taking (TakenAddress.fits6_none e6)
    inv now admitted p link problem err h40 version (by rw [hostConfigTaking_none]; exact addressed)
    decoded code pointer group
  simpa only [hostConfigTaking_none, takenStep_self] using law

theorem native_v6_parameter_arrival_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    ∃ s', nativeV6ParameterArrival s now link p problem = ok (.Done, s') ∧
      ((s' = s ∧ LeftOwed (ipMem R MB) s.host now) ∨
      ∃ (drops : List StackBoundary.Frame) (qs : Whole.State) (owe : Option StackBoundary.Frame) (sg6 : Option U128),
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        (∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst (callTime now) (some gw.bv)) ∧
        let next := { qs.owe qs.paths owe with errors6 := qs.errors6 ++ (owe.map (fun _ => callTime now)).toList }
        Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qs
          (.reject6 (callTime now) (wire p.val) (castOf link != .unicast) err owe) next ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' next ∧ s'.host.now.val = callTime now) := by
  obtain ⟨s', actual, blocked | ⟨drops, qs, owe, sg6, shape, runs, route, step, kept, clock, _⟩⟩ :=
    native_v6_parameter_arrival_routed_redirect inv now admitted p link problem err
      h40 version addressed decoded code pointer group
  · exact ⟨s', actual, Or.inl blocked⟩
  · exact ⟨s', actual, Or.inr ⟨drops, qs, owe, sg6, shape, runs, route, step, kept, clock⟩⟩

end StackGlue.Poll
