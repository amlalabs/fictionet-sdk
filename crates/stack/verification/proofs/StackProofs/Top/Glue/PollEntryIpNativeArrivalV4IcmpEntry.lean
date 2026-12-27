import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An addressed whole ICMPv4 delivery that either waits for a pending response
or takes a silent receive step. `full` is the handler's check on the arriving
host: it settles pending responses exactly when the check holds. -/
def NativeSilentIcmp4Delivery
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (full : StackHost R MB → Prop)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4) : Prop :=
  let t := max now.val s.host.now.val
  ∃ host state pre host',
    ((full s.host ∧ NativeArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre) ∨
      (¬ full s.host ∧ host = s.host ∧ state = q ∧ pre = [])) ∧
    v4.deliver (ipMem R MB) s.host now header { cast := cast, link := link } p = ok (.Done, host') ∧
    ((host' = host ∧ LeftOwed (ipMem R MB) s.host now ∧
        Whole.controlOnly (hostOf c e4 e6 g4 g6) [] (.input (.ipv4 (wire p.val) (castOf link)))) ∨
      ∃ sg action owe paths owed,
        (∀ gw, sg = some gw → ∃ dst,
          LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
        Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices state
          (.icmp4 t (wire p.val) (castOf link) .none action owe) { state with paths := paths, owed := owed } ∧
        host'.now.val = t ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with paths := paths, owed := owed })

private theorem arrival_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

private theorem latest_of_timed {E B U W D : Type} {r : Machines.Rfc E B U W D}
    {es : List E} {t : Nat} (atTime : ∀ ev ∈ es, r.time ev = some t) :
    r.latest es = if es = [] then 0 else t := by
  induction es with
  | nil => simp [Machines.Rfc.latest]
  | cons ev es ih =>
    simp only [Machines.Rfc.latest, atTime ev (List.mem_cons_self), ih (fun x hx =>
      atTime x (List.mem_cons_of_mem _ hx)), List.cons_ne_nil, ↓reduceIte, Option.getD_some]
    split <;> omega

private theorem reasm_of_silent_run {cfg : HostConfig} {start endState : Whole.State} {es : List Whole.Ev}
    (run : Machines.Rfc.Runs (· = start) (Whole.Step cfg ipChoices) es endState)
    (preserves : ∀ ev ∈ es, ∀ {q q'}, Whole.Step cfg ipChoices q ev q' → q'.reasm = q.reasm) :
    endState.reasm = start.reasm := by
  induction run with
  | nil same => rw [same]
  | snoc prior step ih =>
    exact (preserves _ (List.mem_append_right _ (by simp)) step).trans
      (ih (fun ev mem => preserves ev (List.mem_append_left _ mem)))

private theorem leftOwed_of_entered {s : StackDriven.IpState R MB} {hE : StackHost R MB} {now : U64}
    (entered : (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
      else ok s.host) = ok hE)
    (left : LeftOwed (ipMem R MB) hE (callNow now)) : LeftOwed (ipMem R MB) s.host (callNow now) := by
  have hmax : 0 < U64.max := by simp [U64.max, U64.numBits]
  split_ifs at entered
  · exact native_leftOwed_of_set_now entered (by rw [callNow_val]; omega) left
  · cases Result.ok_injective entered; exact left

/-- A stale-route check holds at the entered layer when it held before: entering keeps the
Redirect and the spec's routes. -/
theorem noStaleRoute4_entered {r4 : List routes.Route4} {redir redirE : Option (U32 × U32 × U8 × U32)}
    {paths pathsE : HostPaths} (sameRedir : redirE = redir) (sameRoutes : pathsE.routes = paths.routes)
    (before : r4 = [] ∨ NoStaleRoute4 redir paths) : r4 = [] ∨ NoStaleRoute4 redirE pathsE := by
  rcases before with empty | clean
  · exact Or.inl empty
  · right; unfold NoStaleRoute4 at clean ⊢; rw [sameRoutes, sameRedir]; exact clean

/-- Replay settlement and the receive step into the native arrival history. With IPv4 routes the
call first sets the host clock to the later of itself and the call's time; the delivery is read at
that entered layer. -/
theorem ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {full : StackHost R MB → Prop}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val))
    (deliver : ∀ (sE : StackDriven.IpState R MB) (qE : Whole.State),
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 sE qE → qE.aged = sE.host.now.val →
      redirOf sE.host = redirOf s.host → qE.paths.routes = st.q.paths.routes →
      ∀ (header : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4),
      v4.taken_ingress p = ok (some header) → TakenPost p header →
      (IsLocal4 e4 header.destination → link ≠ .Broadcast → cast = .Ours) →
      NativeSilentIcmp4Delivery (c := c) (e4 := e4) (e6 := e6)
        (r4 := r4) (r6 := r6) (g4 := st.groups4) (g6 := st.groups6) (s := sE) (q := qE)
        full (callNow now) link p header cast)
    (waiting : LeftOwed (ipMem R MB) s.host (callNow now) →
      OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    obtain ⟨sE, qE, preN, entered, sEEq, atE, atN, clockN, routesN, redirN, _⟩ :=
      ipNativeEvolvedAt_v4_enter_at now atSt
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let t := r.clock l now
    let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
    let cfg := hostOf c e4 e6 st.groups4 st.groups6
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have cfg576 := atSt.inv.cfgOk.liftConfigOk_576 (show c.mtu.val < 576 by rwa [mtu])
    have time : t = max (callNow now).val sE.host.now.val := by
      have hcE : r.clock (l ++ preN) now = max (min now.val (U64.max - 1)) sE.host.now.val := by
        simp only [r, Machines.Rfc.clock, Machines.callTime, atE.now_eq]
      show r.clock l now = _
      rw [← clockN, hcE, callNow_val]
    have clockLe : sE.host.now.val ≤ t := by rw [time]; exact Nat.le_max_right _ _
    have atN' : r.At t preN := atN
    obtain ⟨addresses, read, bound, same⟩ := atE.inv.addr4
    obtain ⟨wellFormed, clean, _, meaning, head, total, _, _, _, more, offset, _, protocol, src, dst⟩ := info.1
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_none_taken (ipMem R MB) rfl cfg576 sE.host rfl atE.inv.cfgEq atE.inv.routes4Take plain4 atE.inv.addr4 atE.inv.addr6
        atE.inv.groups4Len atE.inv.groups4Take
        header.source header.destination link)
    have castSpec := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 cfg576
      (wire p.val) wellFormed.1 header.source header.destination src dst link
    rw [← castEq] at castSpec
    have addressMtu := hostOf_with_mtu_addressed4 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)
    have classAccepted : cast ≠ .Not := castSpec.1.mpr (addressMtu.mpr addressed)
    have ours (localHeader : IsLocal4 e4 header.destination) (unicast : link ≠ .Broadcast) : cast = .Ours :=
      castSpec.2.1.mpr ⟨addressMtu.mpr addressed, localHeader, unicast⟩
    have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
      have noneMore := more.trans whole.1
      have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offset.trans whole.2)
      simp [noneMore, zero]
    obtain ⟨host, state, pre, host', settledOr, delivery, result⟩ :=
      deliver sE qE atE.inv atE.aged redirN routesN header cast taken info.1 ours
    -- What the proof reads of the settlement: the native one, or none when the call did not settle.
    obtain ⟨sOrdinary, sRuns, sShape, sTimed, _, sUnchanged, sAdvanced, sInv, sAged, sClockLe⟩ :
        (∀ ev ∈ pre, ¬ ev.Reconfig) ∧
        Machines.Rfc.Runs (· = qE) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) pre state ∧
        (pre = [] ∨ ∃ keep4 keep6 drops, drops ≠ [] ∧
          pre = .age (max (callNow now).val sE.host.now.val) keep4 keep6 ::
            drops.map (Whole.Ev.outTooBig (max (callNow now).val sE.host.now.val))) ∧
        (∀ ev ∈ pre, (Whole.wholeAnyIds4 (hostsOfConfig c c.gateway4 e4 st.groups4 st.groups6 qE.six qE.slots) ipChoices).time ev =
          some (max (callNow now).val sE.host.now.val)) ∧
        state.six = qE.six ∧
        (pre = [] → host = sE.host ∧ state = qE) ∧
        (pre ≠ [] → host.now.val = max (callNow now).val sE.host.now.val) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { sE with host := host } state ∧
        state.aged = host.now.val ∧
        host.now.val ≤ max (callNow now).val sE.host.now.val := by
      rcases settledOr with ⟨_, settled⟩ | ⟨_, rfl, rfl, rfl⟩
      · exact ⟨settled.ordinary, settled.runs, settled.eventsShape, settled.timed, settled.keepsSix,
          settled.unchanged, settled.advanced, settled.inv, settled.aged, settled.clock_le⟩
      · exact ⟨fun _ no => (by cases no), .nil rfl, Or.inl rfl, fun _ no => (by cases no), rfl,
          fun _ => ⟨rfl, rfl⟩, fun no => absurd rfl no, atE.inv, atE.aged, Nat.le_max_right _ _⟩
    let preE := pre.map IpEvolvedEv.normal
    let s' := { sE with host := host' }
    have ran : (ipTakes R MB).arrive s now b = ok (.Done, s') := by
      dsimp only [ipTakes, b]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      rw [entered, bind_ok, ← sEEq]
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok]
      refine arrival_bind (match_cast_not cast classAccepted) ?_
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, delivery]
      rfl
    have notSets : ∀ ev ∈ pre, ¬ ev.SetsHost := fun ev mem sets => by
      have te := sTimed ev mem
      cases ev <;> first | exact sets.elim | cases te
    have readsNone : ∀ ev ∈ pre, ev.readsIds4 = false := by
      rcases sShape with rfl | ⟨_, _, drops, _, rfl⟩
      · exact List.forall_mem_nil _
      · exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_map.mpr fun _ _ => rfl⟩
    have stays : ∀ ev ∈ pre, ∀ st q, IpEvolvedState.after st ev q = { st with q := q } := fun ev mem _ _ => by
      rcases sShape with rfl | ⟨_, _, drops, _, rfl⟩
      · cases mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          rfl
    have nativePre := runs_normal_of_whole atE.hostConfig_eq sOrdinary notSets sRuns readsNone stays
    have reasmPre : state.reasm = qE.reasm := by
      refine reasm_of_silent_run sRuns ?_
      intro ev member before after step
      rcases sShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at member
        cases member
      · rw [shape] at member
        rcases List.mem_cons.mp member with rfl | drop
        · rw [step.2.2]
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
          obtain ⟨rest, _, _, _, eq⟩ := step
          rw [eq]
    have runsPre := IpLayerTop.runs_append_list atE.runs nativePre
    have timePre : ∀ ev ∈ preE, r.time ev = some t := by
      intro ev mem
      obtain ⟨base, inBase, rfl⟩ := List.mem_map.mp mem
      rw [time]
      exact sTimed base inBase
    have atPre : r.At t preE := fun ev mem te ht => Option.some.inj (ht.symm.trans (timePre ev mem))
    have cfgEq : ({ st with q := state } : IpEvolvedState).hostConfig c₀ = cfg := by
      have keepNow : ∀ {es qx}, Machines.Rfc.Runs (· = qE) (Whole.Step cfg ipChoices) es qx →
          (∀ ev ∈ es, ¬ ev.SetsHost) →
          (({ st with q := qE } : IpEvolvedState).hosts c₀).now qx =
            (({ st with q := qE } : IpEvolvedState).hosts c₀).now qE := by
        intro es qx runs sets
        induction runs with
        | nil start => rw [start]
        | @snoc _ _ _ e _ step ih =>
          exact (Whole.step_now step (sets e (List.mem_append_right _ (List.mem_singleton_self _)))).trans
            (ih fun ev mem => sets ev (List.mem_append_left _ mem))
      have same : ({ st with q := state } : IpEvolvedState).hostConfig c₀ =
          (({ st with q := qE } : IpEvolvedState).hosts c₀).now state := by
        simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now]
      rw [same, keepNow sRuns notSets]
      exact atE.hostConfig_eq
    have silent : ∀ e ∈ preE, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
        ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] := by
      intro e mem
      obtain ⟨ev, inBase, rfl⟩ := List.mem_map.mp mem
      rcases sShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at inBase
        cases inBase
      · rw [shape] at inBase
        rcases List.mem_cons.mp inBase with rfl | rest
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp rest
          exact ⟨rfl, rfl, rfl, rfl⟩
    have belowPre : preE.flatMap (ipEvolvedBelow c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).1
    have abovePre : preE.flatMap (ipEvolvedAbove c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.1
    have upPre : preE.flatMap (ipEvolvedUp c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.1
    have downPre : preE.flatMap (ipEvolvedDown c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.2
    have initRuns {lg endState} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpEvolvedStep c₀) lg endState) :
        IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ lg endState :=
      runs_any_start runs
    have finalize {hostF qF es xs}
        (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          (l ++ es) { st with q := qF })
        (inv : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 { sE with host := hostF } qF)
        (reasmEq : qF.reasm = qE.reasm)
        (kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
        (nowEq : hostF.now.val = r.latest (l ++ es)) (ageEq : qF.aged = hostF.now.val)
        (atTime : r.At t es) (places : IpPlaces six₀ { sE with host := hostF }) :
        IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor { sE with host := hostF } (l ++ es) (h ++ xs) ∧
        OnTime r l es t t := by
      refine ⟨⟨c, e4, e6, r4, r6, { st with q := qF }, {
        atSt with places := places, runs := runs, inv := inv, now_eq := nowEq, kept := kept
                  aged := ageEq, v6_entries := by change IpLayerV6.ReasmV6Inv cfg qF.reasm; rw [reasmEq]; exact atE.v6_entries }⟩, ?_⟩
      exact ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k value mem _ => atSt.inv.sound k value mem)
        (initRuns runs) inv.heldNone (inv.owedFits mtu) atTime
    refine ⟨.Done, s', ran, trivial, ?_⟩
    rcases result with ⟨sameHost, left, control⟩ | ⟨sg, action, owe, paths, owed, selected, received, clock, inv⟩
    · subst host'
      have kept : Kept r RfcFormIpReading.ipReading ((l ++ preN) ++ preE) (h ++ [.offered b]) := by
        refine kept_native_evolved_append (initRuns runsPre) atE.kept ?_ ?_ ?_ ?_
        · simp [belowPre, tookBelow]
        · simp [abovePre, tookAbove]
        · rw [upPre]; exact .nil
        · rw [downPre]; exact .nil
      have latest : host.now.val = r.latest ((l ++ preN) ++ preE) := by
        rw [IpLayerTop.latest_append, latest_of_timed timePre, ← atE.now_eq]
        by_cases empty : pre = []
        · have noPre : preE = [] := by simp [preE, empty]
          rw [ite_eq_left noPre, Nat.max_zero, (sUnchanged empty).1]
        · have nonempty : preE ≠ [] := by simpa [preE]
          rw [ite_eq_right nonempty, sAdvanced empty, ← time, Nat.max_eq_right clockLe]
      rw [List.append_assoc] at runsPre kept latest
      obtain ⟨related, onTime⟩ :=
        finalize runsPre sInv reasmPre kept latest sAged (Machines.Calls.at_append atN' atPre)
          (atSt.places.kept (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran)).settled.limits)
      exact Or.inr ⟨rfl, waiting (leftOwed_of_entered entered left), preN ++ preE, (fun _ runs => by
        rw [ipNativeEvolvedRuns_hostConfig_det runs (initRuns runsPre), cfgEq]; exact control), related,
        Machines.Calls.at_append atN' atPre, onTime⟩
    · let q1 := { state with paths := paths, owed := owed }
      let recv := Whole.Ev.icmp4 t (wire p.val) (castOf link) .none action owe
      let ev := IpEvolvedEv.routed recv t sg none
      have ranIcmp : IpEvolvedStep c₀ { st with q := state } ev { st with q := q1 } := by
        refine ⟨by simp [recv, Whole.Ev.SetsHost], by simp [recv, Whole.Ev.Reconfig], Or.inr rfl, ?_, ?_, q1, ?_, rfl⟩
        · intro gw isGateway
          rw [time]
          exact (selected gw isGateway).imp fun _ best => longest4_set (atSt.routes4Eq ▸ best)
        · intro gw impossible
          cases impossible
        · refine .quiet ?_ rfl
          change Whole.Step (hostConfigWithStatic ({ st with q := state }.hostConfig c₀) sg none) ipChoices state recv q1
          rw [cfgEq]
          change Whole.Step (hostConfigWithStatic cfg sg none) ipChoices state (.icmp4 t (wire p.val) (castOf link) .none action owe) q1
          rw [time]
          exact received
      have clockT : host'.now.val = t := clock.trans time.symm
      obtain ⟨k4, k6, qa, ageStep, agedInv, ageShape⟩ :=
        inv.age_step t (by rw [sAged]; exact sClockLe.trans (Nat.le_of_eq time.symm)) (by rw [clockT])
      let age := IpEvolvedEv.normal (.age t k4 k6)
      let es0 := preE ++ [ev, age]
      have ageCfg : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = cfg := cfgEq
      have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
          ((l ++ preN) ++ es0) { st with q := qa } := by
        rw [show (l ++ preN) ++ es0 = (((l ++ preN) ++ preE) ++ [ev]) ++ [age] by simp [es0, List.append_assoc]]
        refine .snoc (.snoc runsPre ranIcmp) (IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) ?_)
        change Whole.Step ({ st with q := q1 }.hostConfig c₀) ipChoices q1 (.age t k4 k6) qa
        rw [ageCfg]
        exact ageStep
      have timeAll : ∀ x ∈ es0, r.time x = some t := by
        intro x mem
        rcases List.mem_append.mp mem with before | after
        · exact timePre x before
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
          rcases after with rfl | rfl <;> rfl
      have atAll : r.At t es0 := fun x mem te ht => Option.some.inj (ht.symm.trans (timeAll x mem))
      have kept : Kept r RfcFormIpReading.ipReading ((l ++ preN) ++ es0) (h ++ [.below b]) := by
        refine kept_native_evolved_append (initRuns runs) atE.kept ?_ ?_ ?_ ?_
        · simp [es0, ev, age, recv, ipEvolvedBelow, belowPre, b, tookBelow, RfcFormIpReading.ipReading, Whole.whole,
            Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev]
        · simp [es0, ev, age, recv, ipEvolvedAbove, abovePre, tookAbove, Whole.whole, Machines.Rfc.ofSteps]
        · rw [show es0.flatMap (ipEvolvedUp c₀) = [] by
              simp [es0, ev, age, recv, ipEvolvedUp, upPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
        · rw [show es0.flatMap (ipEvolvedDown c₀) = [] by
              simp [es0, ev, age, recv, ipEvolvedDown, downPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
      have latest : host'.now.val = r.latest ((l ++ preN) ++ es0) := by
        have nonempty : es0 ≠ [] := by simp [es0]
        rw [clockT, IpLayerTop.latest_append, latest_of_timed timeAll, ite_eq_right nonempty, ← atE.now_eq,
          Nat.max_eq_right clockLe]
      have reasmEq : qa.reasm = qE.reasm := by rw [ageShape]; exact reasmPre
      rw [List.append_assoc] at runs kept latest
      obtain ⟨related, onTime⟩ :=
        finalize runs agedInv reasmEq kept latest (by rw [ageShape, clockT]) (Machines.Calls.at_append atN' atAll)
          (atSt.places.kept (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran)).settled.limits)
      exact Or.inl ⟨preN ++ es0, fun _ => related, Machines.Calls.at_append atN' atAll, onTime, (fun impossible => by cases impossible),
        (fun _ impossible => by cases impossible)⟩

end StackGlue.Poll
