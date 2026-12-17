import StackProofs.Top.Glue.PollEntryIpTakenHeld
import StackProofs.Top.Glue.PollNativeRoutedLiftV6SendReport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Param
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core

/-! Exact native IPv6 Parameter Problem with live routed IPv4 fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem paramBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

private theorem match_u8_58 {α : Type} (x : U8) (a b : α) :
    (match x with | UScalar.mk 58#8 => a | _ => b) = if x = 58#u8 then a else b := by
  cases x with | mk bv =>
    by_cases h : bv = 58#8
    · subst h; rfl
    · have hne : UScalar.mk (ty := .U8) bv ≠ 58#u8 := fun e => h (by injection e)
      simp [h, hne]

/-- IPv6 Parameter Problem performs the same native invoking-packet checks
and report while retaining the exact IPv4 Redirect and last-route fields. -/
theorem v6_parameter_clearV4
    (host next : StackHost R MB) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (problem : v6.Problem)
    (run : v6.parameter (ipMem R MB) (clearV4Host host) now cast p problem = ok next) :
    v6.parameter (ipMem R MB) host now cast p problem = ok (restoreV4Host host next) := by
  unfold v6.parameter at run ⊢
  obtain ⟨fixed?, fixedRun, run⟩ := Library.bind_ok_inv run
  refine paramBind fixedRun ?_
  have unchanged (same : clearV4Host host = next) : host = restoreV4Host host next := by rw [← same]; rfl
  cases fixed? with
  | none => exact congrArg ok (unchanged (Library.ok_inj run))
  | some fixed =>
    dsimp only at run ⊢
    obtain ⟨size, sizeRun, run⟩ := Library.bind_ok_inv run
    refine paramBind sizeRun ?_
    obtain ⟨invoking, invokingRun, run⟩ := Library.bind_ok_inv run
    refine paramBind invokingRun ?_
    obtain ⟨upper?, upperRun, run⟩ := Library.bind_ok_inv run
    refine paramBind upperRun ?_
    have replay (report : v6.report (ipMem R MB) (clearV4Host host) now cast
        (Array.make 3#usize [invoking, (Std.Array.empty U8).to_slice, (Std.Array.empty U8).to_slice])
        { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group } = ok next) :=
      v6_report_clearV4 host next now cast _ _ report
    cases upper? with
    | none =>
      simp only [lift, bind_ok] at run ⊢
      exact replay run
    | some parsed =>
      obtain ⟨protocol, offset⟩ := parsed
      let send (sender : StackHost R MB) : Result (StackHost R MB) := do
        let empty1 ← lift (Std.Array.empty U8).to_slice
        let empty2 ← lift (Std.Array.empty U8).to_slice
        v6.report (ipMem R MB) sender now cast (Array.make 3#usize [invoking, empty1, empty2])
          { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group }
      let check (sender : StackHost R MB) : Result (StackHost R MB) :=
        if offset < Slice.len invoking then do
          let kind ← Slice.index_usize invoking offset
          if (decide (kind < 128#u8) || decide (kind = 137#u8)) = true then ok sender else send sender
        else send sender
      have before : (match (generalizing := false) protocol with
          | UScalar.mk 58#8 => check (clearV4Host host)
          | _ => send (clearV4Host host)) = ok next := run
      change (match (generalizing := false) protocol with
        | UScalar.mk 58#8 => check host
        | _ => send host) = ok (restoreV4Host host next)
      rw [match_u8_58] at before ⊢
      by_cases icmp : protocol = 58#u8
      · simp only [icmp, ↓reduceIte, check] at before ⊢
        by_cases bounded : offset < Slice.len invoking
        · simp only [bounded, ↓reduceIte] at before ⊢
          obtain ⟨kind, readKind, output⟩ := Library.bind_ok_inv before
          refine paramBind readKind ?_
          by_cases suppress : (decide (kind < 128#u8) || decide (kind = 137#u8)) = true
          · simp only [suppress, ↓reduceIte] at output ⊢
            exact congrArg ok (unchanged (Library.ok_inj output))
          · simp only [suppress, send, lift, bind_ok] at output ⊢
            exact replay output
        · simp only [bounded, ↓reduceIte, send, lift, bind_ok] at before ⊢
          exact replay before
      · simp only [icmp, ↓reduceIte, send, lift, bind_ok] at before ⊢
        exact replay before

/-- Native IPv6 Parameter Problem reporting uses the exact decoded error
and preserves the original routed path table. -/
theorem native_v6_parameter_routed_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (fits : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2)
    (room : s.host.icmp.len.val < s.host.icmp.count.val) :
    ∃ host' owe sg6,
      v6.parameter (ipMem R MB) s.host now cast p problem = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.reject6 now.val (wire p.val) (castOf cast != .unicast) err owe) next ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now ∧ redirOf host' = redirOf s.host := by
  by_cases normalMtu : 576 ≤ c.mtu.val
  · let sV6 : StackDriven.IpState R MB := { s with host := clearV4Host s.host }
    let qV6 : Whole.State := { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
    have origV6 : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 sV6 qV6 :=
      inv.toEvolvedV6Only.toEvolved (Or.inl normalMtu)
    obtain ⟨native, run, core, _, _, _, result⟩ :=
      v6_parameter_from sV6 qV6 now cast p problem err origV6 clock h40 version addressed decoded code pointer group
    rcases result with ⟨owe, sg6, qV6', routeOk, nativeStep, nativeInv⟩ | ⟨_, full⟩
    swap
    · exact False.elim (Nat.ne_of_lt room full)
    let host' : StackHost R MB := restoreV4Host s.host native
    let next : Whole.State := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
    obtain ⟨rejected, stateEq⟩ := nativeStep
    have qV6Eq : qV6' = { qV6.owe qV6.paths owe with errors6 := qV6.errors6 ++ (owe.map (fun _ => now.val)).toList } :=
      stateEq
    have redir : redirOf host' = redirOf s.host := by
      unfold redirOf host' restoreV4Host
      dsimp only
      rw [core.redirect4_src, core.redirect4_dst, core.redirect4_tos, core.redirect4_gw]
      rfl
    have step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.reject6 now.val (wire p.val) (castOf cast != .unicast) err owe) next := by
      refine ⟨?_, rfl⟩
      rcases rejected with emitted | ⟨empty, addr, suppressed⟩
      · exact Or.inl emitted
      · refine Or.inr ⟨empty, addr, ?_⟩
        rcases suppressed with noUnicast | ⟨frame, answer, noHop⟩
        · exact Or.inl noUnicast
        · refine Or.inr ⟨frame, answer, ?_⟩
          rintro ⟨hop, found⟩
          exact noHop ⟨hop, (firstHop_v6_filter_iff (st := q.paths) (by rfl)).mpr found⟩
    have checked := nativeInv
    rw [qV6Eq] at checked
    have kept : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } next := {
      memLaws := checked.memLaws, within := checked.within, stored := checked.stored, cfgOk := inv.cfgOk
      pmax := checked.pmax.frame rfl rfl rfl, addr4 := checked.addr4, addr6 := checked.addr6
      groups4Len := checked.groups4Len, groups4Take := checked.groups4Take
      groups6Len := checked.groups6Len, groups6Take := checked.groups6Take
      last4 := inv.last4, last4Redir := inv.last4Redir
      redirGateway := fun hset => by
        change s.host.redirect4_set = true at hset
        change bcastHop4 e4 native.redirect4_gw = false
        rw [core.redirect4_gw]; exact inv.redirGateway hset
      routeCache := {
        last4_empty := inv.routeCache.last4_empty
        last6_valid := checked.routeCache.last6_valid }
      slots := checked.slots, owed := checked.owed
      icmpCountHalf := checked.icmpCountHalf, icmpSizeMtu := checked.icmpSizeMtu, icmpSizeMax := checked.icmpSizeMax
      owedWire := checked.owedWire, limit := checked.limit, limit4 := checked.limit4
      limitLeNow := checked.limitLeNow, nowBelowMax := checked.nowBelowMax
      paths := by rw [redir]; simpa [next, Whole.State.owe] using inv.paths
      ident4Valid := checked.ident4Valid, ident4Clock := checked.ident4Clock
      ident4Deadline := checked.ident4Deadline, sent4Ids := checked.sent4Ids
      heldNone := checked.heldNone
      routes4Len := checked.routes4Len, routes4Take := checked.routes4Take
      routes6Len := checked.routes6Len, routes6Take := checked.routes6Take
      expiry6Min := checked.expiry6Min, expiry4Min := checked.expiry4Min, agedLe := checked.agedLe
      slotsFrozen := checked.slotsFrozen, ringFrozen := checked.ringFrozen
      dataRoom := checked.dataRoom, reassemblyData4 := checked.reassemblyData4
      sound := checked.sound, v4Live := checked.v4Live
      pmtu := checked.pmtu, pmtu4 := checked.pmtu4, acquiring4 := checked.acquiring4
      sixLen := checked.sixLen, six := checked.six, sixValid := checked.sixValid, holdNone := checked.holdNone }
    refine ⟨host', owe, sg6, v6_parameter_clearV4 s.host native now cast p problem run, ?_, step, kept, core.now, redir⟩
    intro gw selected
    simpa only [clock, sV6, clearV4Host] using routeOk gw selected
  · have low : c.mtu.val < 1280 := by omega
    obtain ⟨empty, zero⟩ := inv.toEvolvedV6Only.e6_nil_and_v6_len_zero_of_lt_1280 low
    obtain rfl : taken6 = none := by
      cases taken6 with
      | none => rfl
      | some _ => exact absurd empty (fits.router rfl)
    simp only [hostConfigTaking_none, takenStep_self] at addressed ⊢
    obtain ⟨addresses, read, _, _⟩ := inv.addr6
    have same := v6_parameter_eq_host_of_v6_len_zero (ipMem R MB) s.host addresses now cast p problem read zero
    have silent := v6_parameter_step_of_e6_nil empty q now.val (wire p.val) (castOf cast != .unicast) err addressed
    have facts := Whole.step_reject6_facts silent
    have sameModel : { q.owe q.paths none with errors6 := q.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => now.val)).toList } = q :=
      facts.state_eq.symm
    refine ⟨s.host, none, none, same, (fun _ impossible => by cases impossible), ?_⟩
    rw [sameModel]
    exact ⟨silent, inv, rfl, rfl⟩

/-- The same with nothing taken in. -/
theorem native_v6_parameter_routed_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2)
    (room : s.host.icmp.len.val < s.host.icmp.count.val) :
    ∃ host' owe sg6,
      v6.parameter (ipMem R MB) s.host now cast p problem = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.reject6 now.val (wire p.val) (castOf cast != .unicast) err owe) next ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now ∧ redirOf host' = redirOf s.host := by
  have law := native_v6_parameter_routed_taking (TakenAddress.fits6_none e6)
    inv now clock cast p problem err h40 version (by rw [hostConfigTaking_none]; exact addressed)
    decoded code pointer group room
  simpa only [hostConfigTaking_none, takenStep_self] using law

theorem native_v6_parameter_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (h40 : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (decoded : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3)
    (pointer : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2)
    (room : s.host.icmp.len.val < s.host.icmp.count.val) :
    ∃ host' owe sg6,
      v6.parameter (ipMem R MB) s.host now cast p problem = ok host' ∧
      (∀ gw, sg6 = some gw →
        ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)) ∧
      let next := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList }
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
        (.reject6 now.val (wire p.val) (castOf cast != .unicast) err owe) next ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } next ∧
      host'.now = s.host.now := by
  obtain ⟨host', owe, sg6, actual, selected, step, kept, nowEq, _⟩ :=
    native_v6_parameter_routed_redirect inv now clock cast p problem err h40 version addressed decoded code pointer group room
  exact ⟨host', owe, sg6, actual, selected, step, kept, nowEq⟩

end StackGlue.Poll
