import StackProofs.Top.Glue.PollNativeRoutedLiftIcmpV6Replay
import StackProofs.Top.Glue.PollAnyIpV6ArrivalTransport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Gather
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Gather

/-! Native IPv6 fragment gathering on the live routed state, at every MTU.
The checked gathering theorems run on the state with its IPv4 Redirect, last
IPv4 route and IPv4 route entries cleared. The native run and each model
event are the same with them, so they are put back here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-! ## Native replay: IPv6 gathering never reads or writes the IPv4 Redirect -/

/-- The native IPv4 Redirect slot and last IPv4 route of a host. -/
structure V4Slot where
  set : Bool
  source : U32
  destination : U32
  tos : U8
  gateway : U32
  last : U32 × Option U32

abbrev v4SlotOf (h : StackHost R MB) : V4Slot :=
  ⟨h.redirect4_set, h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw, h.last4⟩

abbrev withV4Slot (h : StackHost R MB) (v : V4Slot) : StackHost R MB :=
  { h with redirect4_set := v.set, redirect4_src := v.source, redirect4_dst := v.destination
           redirect4_tos := v.tos, redirect4_gw := v.gateway, last4 := v.last }

abbrev withV4SlotIp (s : StackDriven.IpState R MB) (v : V4Slot) : StackDriven.IpState R MB :=
  { s with host := withV4Slot s.host v }

private theorem gatherPairCongr {α β γ : Type} {x : Result (α × β)} {f g : α × β → Result γ}
    (h : ∀ a b, f (a, b) = g (a, b)) : Std.bind x f = Std.bind x g := by
  congr 1; funext p; exact h p.1 p.2

private theorem v6_send_v4Slot (h : StackHost R MB) (ends : U128 × U128)
    (msg : fictionet_proto_ip.icmp.Message) (body : Std.Array (Slice U8) 3#usize) (room : Usize) (v : V4Slot) :
    v6.send (ipMem R MB) (withV4Slot h v) ends msg body room =
      Std.bind (v6.send (ipMem R MB) h ends msg body room) (fun r => ok (withV4Slot r v)) := by
  unfold v6.send; frame_steps

private theorem v6_report_v4Slot (h : StackHost R MB) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Std.Array (Slice U8) 3#usize)
    (kind : v6.Report6) (v : V4Slot) :
    v6.report (ipMem R MB) (withV4Slot h v) now cast invoking kind =
      Std.bind (v6.report (ipMem R MB) h now cast invoking kind) (fun r => ok (withV4Slot r v)) := by
  unfold v6.report
  frame_steps [← v6_send_v4Slot]

private theorem v6_echo_v4Slot (h : StackHost R MB) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) (v : V4Slot) :
    v6.echo (ipMem R MB) (withV4Slot h v) header offset request p =
      Std.bind (v6.echo (ipMem R MB) h header offset request p) (fun r => ok (withV4Slot r v)) := by
  unfold v6.echo
  frame_steps [v6_send_v4Slot]

private theorem v6_echo_whole_v4Slot (h : StackHost R MB) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (p : Slice U8) (v : V4Slot) :
    v6.echo_whole (ipMem R MB) (withV4Slot h v) header offset p =
      Std.bind (v6.echo_whole (ipMem R MB) h header offset p) (fun r => ok (withV4Slot r v)) := by
  unfold v6.echo_whole
  frame_steps [v6_echo_v4Slot]

private theorem v6_parameter_v4Slot (h : StackHost R MB) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (problem : v6.Problem) (v : V4Slot) :
    v6.parameter (ipMem R MB) (withV4Slot h v) now cast p problem =
      Std.bind (v6.parameter (ipMem R MB) h now cast p problem) (fun r => ok (withV4Slot r v)) := by
  unfold v6.parameter
  frame_steps [v6_report_v4Slot]

private theorem v6_timed_out_v4Slot (h : StackHost R MB) (gathered : IpReasmLowV6 R MB)
    (idx : Usize) (now : U64) (v : V4Slot) :
    v6.timed_out (ipMem R MB) (withV4Slot h v) gathered idx now =
      Std.bind (v6.timed_out (ipMem R MB) h gathered idx now) (fun r => ok (withV4Slot r v)) := by
  unfold v6.timed_out
  frame_steps [v6_report_v4Slot]

private theorem v6_reassembled_v4Slot (s : StackDriven.IpState R MB) (now : U64) (idx : Usize) (v : V4Slot) :
    v6.reassembled (ipMem R MB) (withV4SlotIp s v) now idx =
      Std.bind (v6.reassembled (ipMem R MB) s now idx) (fun p => ok (p.1, withV4SlotIp p.2 v)) := by
  unfold v6.reassembled
  frame_steps [v6_echo_whole_v4Slot, v6_parameter_v4Slot]

private theorem v6_reassembled_v4Slot_eq {s1 s2 : StackDriven.IpState R MB} {now : U64} {idx : Usize} {v : V4Slot}
    (same : s1 = withV4SlotIp s2 v) :
    v6.reassembled (ipMem R MB) s1 now idx =
      Std.bind (v6.reassembled (ipMem R MB) s2 now idx) (fun p => ok (p.1, withV4SlotIp p.2 v)) := by
  rw [same]; exact v6_reassembled_v4Slot s2 now idx v

/-- Expiring the slot of an IPv6 key reaches only the IPv6 timeout report. -/
private theorem ip_expire_key_v6_v4Slot
    {rCfg : HostConfig} {table : List (Key × Reassembly)}
    (s : StackDriven.IpState R MB) (key : reasm.Key) (now : U64) (v : V4Slot)
    (table_ok : ReasmInv (ipMem R MB) rCfg s.reasm table)
    (canonical : KeyCanonical key) (version : key.version = .V6) :
    Ip.expire_key (ipMem R MB) (withV4SlotIp s v) key now =
      Std.bind (Ip.expire_key (ipMem R MB) s key now) (fun r => ok (withV4SlotIp r v)) := by
  obtain ⟨slots, bytes, idx, post⟩ := reasm_find_spec (ipMem R MB) rCfg s.reasm table key table_ok canonical
  unfold Ip.expire_key
  rw [show reasm.Reassembly.find (ipMem R MB) (withV4SlotIp s v).reasm key = ok idx from post.ok_eq, bind_ok, bind_ok]
  by_cases found : idx < s.reasm.count
  swap
  · rw [ite_eq_right (show ¬ idx < (withV4SlotIp s v).reasm.count from found), ite_eq_right found, bind_ok]
  rw [ite_eq_left (show idx < (withV4SlotIp s v).reasm.count from found), ite_eq_left found]
  obtain ⟨_, slot⟩ := post.found_at found
  obtain ⟨_, slotRead⟩ := reasm_slot_spec (ipMem R MB) s.reasm idx table_ok.wf found slots post.slots_ref
  have version6 := (congrArg reasm.Key.version slot.key_eq).trans version
  have ended : Ip.end_slot (ipMem R MB) (withV4SlotIp s v) idx now =
      Std.bind (Ip.end_slot (ipMem R MB) s idx now) (fun r => ok (withV4SlotIp r v)) := by
    unfold Ip.end_slot
    simp only [slotRead, bind_ok, version6, Std.bind_assoc]
    frame_steps [v6_timed_out_v4Slot]
    · rw [show ∀ time : U64, v6.timed_out (ipMem R MB) { (withV4SlotIp s v).host with now := time } s.reasm idx time =
          Std.bind (v6.timed_out (ipMem R MB) { s.host with now := time } s.reasm idx time) (fun r => ok (withV4Slot r v)) from
        fun time => v6_timed_out_v4Slot { s.host with now := time } s.reasm idx time v]
      frame_steps
    · apply IpLayerTop.bind_congr_fun; intro _; rfl
  frame_steps [ended]

/-- Native IPv6 fragment gathering runs the same for any IPv4 Redirect slot
and last IPv4 route, and leaves both as they were. -/
theorem v6_gather_v4Slot
    {rCfg : HostConfig} {table : List (Key × Reassembly)}
    (s : StackDriven.IpState R MB) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize) (v : V4Slot)
    (table_ok : ReasmInv (ipMem R MB) rCfg s.reasm table) :
    v6.gather (ipMem R MB) (withV4SlotIp s v) now cast p header offset =
      Std.bind (v6.gather (ipMem R MB) s now cast p header offset) (fun p => ok (p.1, withV4SlotIp p.2 v)) := by
  have expire (source destination : U128) (id : U32) (eff : U64) :=
    ip_expire_key_v6_v4Slot s { source := source, destination := destination, id := id, version := .V6, protocol := 0#u8 }
      eff v table_ok rfl rfl
  unfold v6.gather
  frame_steps [expire, v6_reassembled_v4Slot]
  repeat (any_goals first
    | (apply gatherPairCongr; intro _ _; try dsimp only)
    | (apply IpLayerTop.bind_congr_fun; intro _)
    | (apply IpLayerTop.ite_same <;> intro _))
  all_goals first
    | rfl
    | (apply v6_reassembled_v4Slot_eq (v := v); rfl)

/-- An updated IP state with the IPv4 Redirect and last IPv4 route of `orig`. -/
abbrev restoreV4Ip (orig s' : StackDriven.IpState R MB) : StackDriven.IpState R MB :=
  { s' with host := restoreV4Host orig.host s'.host }

/-- A gathering run from the host with its IPv4 Redirect and last route
cleared is the run from the host itself, which keeps both. -/
theorem v6_gather_clearV4
    {rCfg : HostConfig} {table : List (Key × Reassembly)}
    {s s' : StackDriven.IpState R MB} {now : U64} {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} {a : RoutedV6IcmpArrival}
    (table_ok : ReasmInv (ipMem R MB) rCfg s.reasm table)
    (run : v6.gather (ipMem R MB) { s with host := clearV4Host s.host } now cast p header offset = ok (a, s')) :
    v6.gather (ipMem R MB) s now cast p header offset = ok (a, restoreV4Ip s s') ∧
      v4SlotOf (restoreV4Host s.host s'.host) = v4SlotOf s.host := by
  let slot := v4SlotOf s.host
  have cleared := v6_gather_v4Slot s now cast p header offset { slot with set := false, last := (0#u32, none) } table_ok
  have actual : Std.bind (v6.gather (ipMem R MB) s now cast p header offset)
      (fun r => ok (r.1, withV4SlotIp r.2 { slot with set := false, last := (0#u32, none) })) = ok (a, s') :=
    cleared.symm.trans run
  obtain ⟨⟨b, s0⟩, first, rest⟩ := Library.bind_ok_inv actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  have same := v6_gather_v4Slot s now cast p header offset slot table_ok
  have again : (ok (b, s0) : Result (RoutedV6IcmpArrival × StackDriven.IpState R MB)) =
      ok (b, withV4SlotIp s0 slot) := by
    have direct : v6.gather (ipMem R MB) s now cast p header offset =
        Std.bind (v6.gather (ipMem R MB) s now cast p header offset) (fun r => ok (r.1, withV4SlotIp r.2 slot)) := same
    rw [first, bind_ok] at direct
    exact direct
  have kept : s0 = withV4SlotIp s0 slot := (Prod.mk.inj (Library.ok_inj again)).2
  have back : restoreV4Ip s (withV4SlotIp s0 { slot with set := false, last := (0#u32, none) }) = s0 := kept.symm
  exact ⟨by rw [back]; exact first, rfl⟩

/-! ## Put the live IPv4 route entries back into the model run -/

/-- The state with its route entries replaced. -/
abbrev withRoutes (routes : List RouteEntry) (q : Whole.State) : Whole.State :=
  { q with paths := { q.paths with routes := routes } }

/-- IPv6 fragment, receive, drop, expiry, age and oversized-drop events never
read the route entries. -/
theorem step_withRoutes {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (routes : List RouteEntry)
    (step : Whole.Step cfg ipChoices q ev q')
    (blind : (∃ p group, ev = .recv6 p group .none) ∨ (∃ t p group pos field, Whole.Frag6Ev t p group pos field ev) ∨
      (∃ k, ev = .dropReasm6 k) ∨ (∃ t k owe, ev = .expireReasm6 t k owe) ∨ (∃ t k4 k6, ev = .age t k4 k6) ∨
      (∃ k full group out, ev = .completeReasm6 k full group out)) :
    Whole.Step cfg ipChoices (withRoutes routes q) ev (withRoutes routes q') ∧ q'.paths.routes = q.paths.routes := by
  rcases blind with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · obtain ⟨rule, rfl⟩ := step; exact ⟨⟨rule, rfl⟩, rfl⟩
  · obtain ⟨held, wf, addr, walk, queue, r', entry, next⟩ := step
    rcases next with ⟨open_, rfl⟩ | ⟨done, rfl⟩
    · exact ⟨⟨held, wf, addr, walk, queue, r', entry, Or.inl ⟨open_, rfl⟩⟩, rfl⟩
    · exact ⟨⟨held, wf, addr, walk, queue, r', entry, Or.inr ⟨done, rfl⟩⟩, rfl⟩
  · obtain ⟨held, wf, addr, walk, queue, fresh, full, oldest, next⟩ := step
    rcases next with ⟨open_, rfl⟩ | ⟨done, rfl⟩
    · exact ⟨⟨held, wf, addr, walk, queue, fresh, full, oldest, Or.inl ⟨open_, rfl⟩⟩, rfl⟩
    · exact ⟨⟨held, wf, addr, walk, queue, fresh, full, oldest, Or.inr ⟨done, rfl⟩⟩, rfl⟩
  · obtain ⟨r, mem, key, reason, rfl⟩ := step; exact ⟨⟨r, mem, key, reason, rfl⟩, rfl⟩
  · obtain ⟨r, mem, key, due, unfinished, reply, rfl⟩ := step
    exact ⟨⟨r, mem, key, due, unfinished, reply, rfl⟩, rfl⟩
  · obtain ⟨drop4, drop6, rfl⟩ := step; exact ⟨⟨drop4, drop6, rfl⟩, rfl⟩
  · obtain ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, full, group, recv, other, rfl⟩ := step
    exact ⟨⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, full, group, recv, other, rfl⟩, rfl⟩

/-- A reassembled ICMPv6 answer sees the same IPv6 next hops with the IPv4
route entries put back. -/
theorem answer6_reassembled_restore_routes
    {cfg : HostConfig} {paths next : HostPaths} {past : List (List UInt8 × List UInt8)}
    {fragments fragments' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    {p : List UInt8} {now position slots : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    {routes : List RouteEntry} (only6 : paths.routes = routes.filter (fun e => e.key.ipv6))
    (answer : Answer6 cfg ipChoices now paths past fragments p position act owe fragments' next true slots) :
    Answer6 cfg ipChoices now { paths with routes := routes } past fragments p position act owe fragments'
      { paths with routes := routes } true slots ∧ next = paths := by
  classical
  have validated : ipChoices.transportValidatedPmtu = true := rfl
  have hops (k : PathKey) (hop : List UInt8) (six : k.ipv6 = true) :
      FirstHop cfg { paths with routes := routes } k hop → FirstHop cfg paths k hop := by
    intro found
    have := (firstHop_v6_filter_iff (st := { paths with routes := routes }) six).mpr found
    simpa only [← only6] using this
  let msg := slice p position (limit6 p - position)
  by_cases valid : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) msg e
  · obtain ⟨parsed, refused, meaning, condition, allowed, outcome⟩ := answer.1 valid
    have same : next = paths := by
      cases act with
      | reply _ => exact outcome.2
      | discard => simpa only [validated, ↓reduceIte] using outcome.2.2
      | toUpperLayer _ message =>
        cases message <;> simpa only [validated, ↓reduceIte] using outcome.2.2
      | toIcmpUser _ | toTypeHandler _ => exact outcome.2.2
    refine ⟨⟨fun _ => ⟨parsed, refused, meaning, condition, allowed, ?_⟩,
      fun ⟨e, rejected⟩ => False.elim (valid e rejected)⟩, same⟩
    cases act with
    | reply output =>
      refine ⟨?_, rfl⟩
      rcases outcome.1 with emitted | ⟨empty, kept, silent | large⟩
      · exact Or.inl emitted
      · exact Or.inr ⟨empty, kept, Or.inl fun ⟨hop, found⟩ => silent ⟨hop, hops _ hop rfl found⟩⟩
      · exact Or.inr ⟨empty, kept, Or.inr large⟩
    | discard => exact ⟨outcome.1, outcome.2.1, by rw [validated]; rfl⟩
    | toUpperLayer _ message => cases message <;> exact ⟨outcome.1, outcome.2.1, rfl⟩
    | toIcmpUser _ | toTypeHandler _ => exact ⟨outcome.1, outcome.2.1, rfl⟩
  · have err : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) msg e := by
      by_contra none
      exact valid (fun e found => none ⟨e, found⟩)
    obtain ⟨discarded, empty, kept, same⟩ := answer.2 err
    exact ⟨⟨fun good => by obtain ⟨e, bad⟩ := err; exact False.elim (good e bad),
      fun _ => ⟨discarded, empty, kept, rfl⟩⟩, same⟩

/-- The four events that end an IPv6 reassembly run the same once the IPv4
route entries are put back. -/
theorem step_end6_withRoutes {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {routes : List RouteEntry}
    (only6 : q.paths.routes = routes.filter (fun e => e.key.ipv6))
    (step : Whole.Step cfg ipChoices q ev q') (ends : ReasmEnd6 ev) :
    Whole.Step cfg ipChoices (withRoutes routes q) ev (withRoutes routes q') ∧ q'.paths.routes = q.paths.routes := by
  cases ev <;> try exact False.elim ends
  case completeReasm6 k full group out =>
    exact step_withRoutes routes step (by simp)
  case dropReasm6 k =>
    exact step_withRoutes routes step (by simp)
  case completeReasmIcmp6 now k full group out act owe =>
    obtain ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, upward,
      position, paths, fragments, accepted, answer, rfl⟩ := step
    obtain ⟨answer', kept⟩ := answer6_reassembled_restore_routes only6 answer
    subst kept
    exact ⟨⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, upward,
      position, _, fragments, accepted, answer', rfl⟩, rfl⟩
  case completeReasmReject6 now k full group e owe =>
    obtain ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, rejected, rfl⟩ := step
    refine ⟨⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, ?_, rfl⟩, rfl⟩
    rcases rejected with emitted | ⟨empty, addr, suppressed⟩
    · exact Or.inl emitted
    · refine Or.inr ⟨empty, addr, ?_⟩
      rcases suppressed with noUnicast | ⟨frame, answer, noHop⟩
      · exact Or.inl noUnicast
      · refine Or.inr ⟨frame, answer, ?_⟩
        rintro ⟨hop, found⟩
        refine noHop ⟨hop, ?_⟩
        have := (firstHop_v6_filter_iff (st := { q.paths with routes := routes }) (k := key6 frame.bytes) rfl).mpr found
        simpa only [← only6] using this

/-- A silent timed event either ages or moves only path estimates, or it takes
a reassembly or an owed frame away for good. -/
private theorem silent_timed_step {cfg : HostConfig} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev} {t : Nat}
    (routes : List RouteEntry) (step : Whole.Step cfg ipChoices q ev q')
    (below : (Whole.whole H ipChoices).below ev = []) (above : (Whole.whole H ipChoices).above ev = [])
    (down : (Whole.whole H ipChoices).down ev = []) (timed : (Whole.whole H ipChoices).time ev = some t) :
    q'.reasm.length < q.reasm.length ∨ (q'.reasm = q.reasm ∧ q'.owed.length < q.owed.length) ∨
    (q'.reasm = q.reasm ∧ q'.owed = q.owed ∧ q'.paths.routes = q.paths.routes ∧
      Whole.Step cfg ipChoices (withRoutes routes q) ev (withRoutes routes q')) := by
  have removed {k : Key} (ends : IpLayerRuns.removes ev = some k) : q'.reasm.length < q.reasm.length := by
    obtain ⟨table, _, r, mem⟩ := IpLayerRuns.step_remove step ends
    rw [table]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨_, mem, by simp⟩
  cases ev <;> simp only [Whole.whole, Machines.Rfc.ofSteps, reduceCtorEq, List.cons_ne_nil] at below above down timed
  case outTooBig now f =>
    obtain ⟨rest, owed, _, _, rfl⟩ := step
    exact Or.inr (Or.inl ⟨rfl, by rw [owed]; simp⟩)
  case age now k4 k6 =>
    obtain ⟨lifted, kept⟩ := step_withRoutes routes step (by simp)
    obtain ⟨_, _, rfl⟩ := step
    exact Or.inr (Or.inr ⟨rfl, rfl, kept, lifted⟩)
  case raise now k pmtu =>
    obtain ⟨paths, ⟨discovers, allowed, below, bounded, kept, others, table, failed, positive⟩, rfl⟩ := step
    exact Or.inr (Or.inr ⟨rfl, rfl, table, { paths with routes := routes },
      ⟨discovers, allowed, below, bounded, kept, others, rfl, failed, positive⟩, rfl⟩)
  case forget now k =>
    obtain ⟨paths, ⟨allowed, gone, others, table, failed, positive⟩, rfl⟩ := step
    exact Or.inr (Or.inr ⟨rfl, rfl, table, { paths with routes := routes },
      ⟨allowed, gone, others, rfl, failed, positive⟩, rfl⟩)
  all_goals exact Or.inl (removed rfl)

/-- The silent ageing run before an answered reassembly lifts as a whole. -/
theorem agedRun6_withRoutes {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {q qa : Whole.State} {ag : List Whole.Ev} (routes : List RouteEntry)
    (aged : AgedRun6 c e4 e6 g4 g6 t q ag qa) :
    Machines.Rfc.Runs (· = withRoutes routes q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag (withRoutes routes qa) ∧
      qa.paths.routes = q.paths.routes := by
  have walk : ∀ {es : List Whole.Ev} {last : Whole.State},
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es last → (∀ e ∈ es, e ∈ ag) →
      last.reasm.length ≤ q.reasm.length ∧ (last.reasm.length = q.reasm.length → last.reasm = q.reasm ∧
        last.owed.length ≤ q.owed.length ∧ (last.owed.length = q.owed.length → last.paths.routes = q.paths.routes ∧
          Machines.Rfc.Runs (· = withRoutes routes q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es (withRoutes routes last))) := by
    intro es last runs
    induction runs with
    | nil same => subst same; exact fun _ => ⟨le_rfl, fun _ => ⟨rfl, le_rfl, fun _ => ⟨rfl, .nil rfl⟩⟩⟩
    | @snoc es mid last e before step ih =>
      intro within
      obtain ⟨fewer, rest⟩ := ih fun x mem => within x (List.mem_append_left _ mem)
      obtain ⟨below, above, _, down, timed⟩ := aged.silent e (within e (List.mem_append_right _ (List.mem_singleton_self _)))
      rcases silent_timed_step routes step below above down timed with gone | ⟨table, paid⟩ | ⟨table, owed, paths, lifted⟩
      · exact ⟨by omega, fun same => by omega⟩
      · refine ⟨by rw [table]; exact fewer, fun same => ?_⟩
        obtain ⟨table', owed', _⟩ := rest (by rw [← table]; exact same)
        exact ⟨table.trans table', by omega, fun same => by omega⟩
      · refine ⟨by rw [table]; exact fewer, fun same => ?_⟩
        obtain ⟨table', owed', tail⟩ := rest (by rw [← table]; exact same)
        refine ⟨table.trans table', by rw [owed]; exact owed', fun same => ?_⟩
        obtain ⟨paths', runs'⟩ := tail (by rw [← owed]; exact same)
        exact ⟨paths.trans paths', runs'.snoc lifted⟩
  have shape := aged.state_eq
  obtain ⟨_, rest⟩ := walk aged.runs fun _ mem => mem
  obtain ⟨_, _, tail⟩ := rest (by rw [shape])
  obtain ⟨paths, runs⟩ := tail (by rw [shape])
  exact ⟨runs, paths⟩

/-! ## The routed invariant after an IPv6-only update -/

/-- Put the live IPv4 Redirect, last IPv4 route and route entries back on an
IPv6-only update of a cleared routed state. -/
theorem IpNativeRoutedInv.restore_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q q' : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (checked : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q')
    (slot : v4SlotOf (restoreV4Host s.host s'.host) = v4SlotOf s.host) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 (restoreV4Ip s s') (withRoutes q.paths.routes q') := by
  have source : s'.host.redirect4_src = s.host.redirect4_src := congrArg V4Slot.source slot
  have destination : s'.host.redirect4_dst = s.host.redirect4_dst := congrArg V4Slot.destination slot
  have tos : s'.host.redirect4_tos = s.host.redirect4_tos := congrArg V4Slot.tos slot
  have gateway : s'.host.redirect4_gw = s.host.redirect4_gw := congrArg V4Slot.gateway slot
  have redirect : redirOf (restoreV4Ip s s').host = redirOf s.host := by
    change (if s.host.redirect4_set = true then
      some (s'.host.redirect4_src, s'.host.redirect4_dst, s'.host.redirect4_tos, s'.host.redirect4_gw) else none) = _
    rw [source, destination, tos, gateway]
    rfl
  exact { checked with
    pmax := checked.pmax.frame rfl rfl rfl
    last4 := inv.last4, last4Redir := inv.last4Redir
    redirGateway := fun active => by
      change bcastHop4 e4 s'.host.redirect4_gw = false
      rw [gateway]; exact inv.redirGateway active
    routeCache := ⟨inv.routeCache.last4_empty, checked.routeCache.last6_valid⟩
    paths := by
      rw [redirect]
      exact { inv.paths with failed := checked.paths.failed, learned := checked.paths.learned } }

/-- Everything the held IPv6 reassembly carries on the routed invariant:
the native slot, the RFC reassembly data, what goes up, and the invariant
once the slot is free again. -/
structure RoutedV6Held
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) where
  rCfg : HostConfig
  rCfgTimeout : ∀ k, timeout rCfg k = timeout (hostOf c e4 e6 g4 g6) k
  idx : Usize
  k : Key
  r : Reassembly
  n : Nat
  z : Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv (ipMem R MB) rCfg s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit (ipMem R MB) s.reasm idx = ok unit
  heldOk : v6.held cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV6 : ∃ sv dv i, k = .v6 sv dv i
  notAbandoned : r.abandoned = false
  notTooLong : ¬ r.TooLong
  finished : Finished r n z
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = rebuildEcn6 z body code
  linkEq : (IpLayerV4.castOf cast != .unicast) = z.linkGroup
  outcome :
    (∃ pr rec6,
      Recv6 wide (wire unit.val) (IpLayerV4.castOf cast != .unicast) (.transport pr rec6) ∧
      (¬ ∃ pos, Accepted6 wide (wire unit.val) 58 pos) ∧
      ReadUp6 u (.upward (.transport pr rec6)) ∧
      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
        wire dg'.packet.val = wire unit.val ∧ dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
    (∃ pos out pr x,
      Accepted6 wide (wire unit.val) 58 pos ∧
      RecvIcmp6 wide (wire unit.val) out true ∧
      ReadUp6 u (.upward out) ∧
      (∀ (q0 : Whole.State) now st sent6 sent6Frag,
        Answer6 (q0.cfg6 wide) ipChoices now st sent6 sent6Frag (wire unit.val) pos
          (.toUpperLayer pr x) [] sent6Frag st true q0.pmtu6Slots) ∧
      Icmp6Reads (wire unit.val) pos x)
  inv_on_free : ∀ r_f : IpReasmLowV6 R MB,
    ReasmInv (ipMem R MB) rCfg r_f (q.reasm.filter (fun e => decide (e.1 ≠ k))) →
    r_f.count = s.reasm.count → r_f.data_max = s.reasm.data_max → r_f.holding = r_f.count →
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r_f }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Inv : ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- Carry a held reassembly of the cleared state to the live routes. -/
def RoutedV6Held.ofCleared
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : StackDriven.IpState R MB} {q q' : Whole.State} {wide : HostConfig}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (slot : v4SlotOf (restoreV4Host s.host s'.host) = v4SlotOf s.host)
    (held : V6HeldNative c e4 e6 r4 r6 g4 g6 s' q' wide) :
    RoutedV6Held c e4 e6 r4 r6 g4 g6 (restoreV4Ip s s') (withRoutes q.paths.routes q') wide :=
  {
    rCfg := held.rCfg, rCfgTimeout := held.rCfgTimeout, idx := held.idx, k := held.k
    r := held.r, n := held.n, z := held.z, body := held.body
    code := held.code, cast := held.cast, unit := held.unit, u := held.u
    heldInv := held.heldInv, idxLt := held.idxLt, holdingEq := held.holdingEq, slotV6 := held.slotV6
    unitOk := held.unitOk, heldOk := held.heldOk, memQ := held.memQ, heldEq := held.heldEq
    kV6 := held.kV6, notAbandoned := held.notAbandoned, notTooLong := held.notTooLong, finished := held.finished
    reasmBody := held.reasmBody, reasmEcn := held.reasmEcn, fullEq := held.fullEq, linkEq := held.linkEq
    outcome := held.outcome, reasm6Inv := held.reasm6Inv
    inv_on_free := fun free table count room holding =>
      inv.restore_v6 (s' := { s' with reasm := free }) (held.inv_on_free free table count room holding) slot }

/-- A held reassembly of the checked 576-octet model, on the native invariant. -/
def V6HeldEvolved.toNative
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {wide : HostConfig}
    (held : V6HeldEvolved c e4 e6 r4 r6 g4 g6 s q wide) : V6HeldNative c e4 e6 r4 r6 g4 g6 s q wide :=
  {
    rCfg := held.rCfg, rCfgTimeout := held.rCfgTimeout, idx := held.idx, k := held.k
    r := held.r, n := held.n, z := held.z, body := held.body
    code := held.code, cast := held.cast, unit := held.unit, u := held.u
    heldInv := held.heldInv, idxLt := held.idxLt, holdingEq := held.holdingEq, slotV6 := held.slotV6
    unitOk := held.unitOk, heldOk := held.heldOk, memQ := held.memQ, heldEq := held.heldEq
    kV6 := held.kV6, notAbandoned := held.notAbandoned, notTooLong := held.notTooLong, finished := held.finished
    reasmBody := held.reasmBody, reasmEcn := held.reasmEcn, fullEq := held.fullEq, linkEq := held.linkEq
    outcome := held.outcome, reasm6Inv := held.reasm6Inv
    inv_on_free := fun free table count room holding =>
      (held.inv_on_free free table count room holding).toNative }

/-! ## Routed model runs, with what each event shows -/

/-- The routed event of a model step whose IPv6 hop used static gateway `sg6`. -/
def routedEv6 (ev : Whole.Ev) (t : Nat) (sg6 : Option U128) : IpNativeRoutedEv :=
  match sg6 with
  | none => .evolved (.normal ev)
  | some gw => .evolved (.routed ev t none (some gw))

/-- A relative routed run from `st` at time `t`: what it shows below, that it
shows nothing else, and what it keeps. -/
structure RoutedRun6 (c₀ : Config) (t : Nat)
    (st : IpEvolvedState) (es : List IpNativeRoutedEv) (q : Whole.State) (below : List Whole.Below) : Prop where
  runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q }
  below : es.flatMap (ipNativeRoutedBelow c₀) = below
  above : es.flatMap (ipNativeRoutedAbove c₀) = []
  up : es.flatMap (ipNativeRoutedUp c₀) = []
  down : es.flatMap (ipNativeRoutedDown c₀) = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t
  preservesSix : ∀ e ∈ es, e.PreservesSix
  routes : q.paths.routes = st.q.paths.routes
  six : q.six = st.q.six

theorem RoutedRun6.nil {c₀ : Config} {t : Nat} {st : IpEvolvedState} :
    RoutedRun6 c₀ t st [] st.q [] :=
  { runs := .nil rfl, below := rfl, above := rfl, up := rfl, down := rfl, timed := (fun _ h => by cases h)
    preservesSix := (fun _ h => by cases h), routes := rfl, six := rfl }

/-- Append one model step that shows nothing above, up or down. -/
theorem RoutedRun6.snoc {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State} {below : List Whole.Below}
    {H : Whole.Hosts} (run : RoutedRun6 c₀ t st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (ev : Whole.Ev) (sg6 : Option U128) (ordinary : ¬ ev.Reconfig)
    (selected : ∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t (some gw.bv))
    (routed : sg6 ≠ none → (Whole.whole H ipChoices).time ev = some t)
    (step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (routes : q'.paths.routes = q.paths.routes)
    (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
    (down : (Whole.whole H ipChoices).down ev = [])
    (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t) :
    RoutedRun6 c₀ t st (es ++ [routedEv6 ev t sg6]) q' (below ++ (Whole.whole H ipChoices).below ev) := by
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [run.six]
  have next : IpNativeRoutedStep c₀ { st with q := q } (routedEv6 ev t sg6) { st with q := q' } := by
    cases sg6 with
    | none =>
      refine ⟨q', (Whole.hostStep_iff ordinary).2 ?_, rfl⟩
      change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
      rw [here]; simpa [hostConfigWithStatic] using step
    | some gw =>
      refine ⟨ordinary, Or.inr (routed (by simp)), (fun _ none => by cases none), selected, q', ?_, rfl⟩
      rw [here]; exact step
  have reads : ipNativeRoutedBelow c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).below ev ∧
      ipNativeRoutedAbove c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).above ev ∧
      ipNativeRoutedUp c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).up ev ∧
      ipNativeRoutedDown c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).down ev ∧
      ipNativeRoutedTime c₀ (routedEv6 ev t sg6) = (Whole.whole H ipChoices).time ev := by
    cases sg6 <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨readBelow, readAbove, readUp, readDown, readTime⟩ := reads
  exact {
    runs := run.runs.snoc next
    below := by simp [List.flatMap_append, run.below, readBelow]
    above := by simp [List.flatMap_append, run.above, readAbove, above]
    up := by simp [List.flatMap_append, run.up, readUp, up]
    down := by simp [List.flatMap_append, run.down, readDown, down]
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · rw [List.mem_singleton.mp last, readTime]; exact timed
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · rw [List.mem_singleton.mp last]; cases sg6 <;> first | exact ordinary | trivial
    routes := routes.trans run.routes
    six := (Whole.step_six step).trans run.six }

/-- Append a silent run at time `t`. -/
theorem RoutedRun6.age {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State} {below : List Whole.Below}
    {H : Whole.Hosts} {ag : List Whole.Ev} (run : RoutedRun6 c₀ t st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (steps : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag q')
    (silent : ∀ e ∈ ag, (Whole.whole H ipChoices).below e = [] ∧ (Whole.whole H ipChoices).above e = [] ∧
      (Whole.whole H ipChoices).up e = [] ∧ (Whole.whole H ipChoices).down e = [] ∧ (Whole.whole H ipChoices).time e = some t)
    (routes : q'.paths.routes = q.paths.routes) :
    RoutedRun6 c₀ t st (es ++ ag.map (fun e => .evolved (.normal e))) q' below := by
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [run.six]
  have ordinary : ∀ e ∈ ag, ¬ e.Reconfig := fun e mem =>
    Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (silent e mem).1
  have six : q'.six = q.six := by
    clear silent routes ordinary
    induction steps with
    | nil same => rw [same]
    | snoc _ step ih => exact (Whole.step_six step).trans ih
  exact {
    runs := IpLayerTop.runs_append_list run.runs (runs_native_normal_to_routed here steps ordinary)
    below := by
      have quiet : (ag.map fun e => IpNativeRoutedEv.evolved (.normal e)).flatMap (ipNativeRoutedBelow c₀) = [] := by
        rw [List.flatMap_map]
        exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).1
      rw [List.flatMap_append, run.below, quiet, List.append_nil]
    above := by
      rw [List.flatMap_append, run.above, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.1
    up := by
      rw [List.flatMap_append, run.up, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.1
    down := by
      rw [List.flatMap_append, run.down, List.flatMap_map, List.nil_append]
      exact List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.2.1
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · obtain ⟨ev, within, rfl⟩ := List.mem_map.mp last
        exact Or.inr (silent ev within).2.2.2.2
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · obtain ⟨ev, within, rfl⟩ := List.mem_map.mp last
        exact ordinary ev within
    routes := routes.trans run.routes
    six := six.trans run.six }

/-! ## Native gathering on the routed invariant -/

/-- What gathering did on the cleared state, for every MTU: an optional
expiry of the key's old reassembly, then a dropped fragment, or the fragment
event followed by nothing, by the end of its reassembly, or by a hold. -/
def ClearedGather6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : StackDriven.IpState R MB) (q : Whole.State) (a : RoutedV6IcmpArrival) (s' : StackDriven.IpState R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop :=
  let cfg := hostOf c e4 e6 g4 g6
  let reads := Whole.whole (.fixed cfg) ipChoices
  let selected (sg6 : Option U128) := ∀ gw, sg6 = some gw →
    ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst t (some gw.bv)
  let kept (s0 : StackDriven.IpState R MB) (q0 : Whole.State) :=
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s0 q0 ∧ ReasmV6Inv cfg q0.reasm
  ∃ s1 q0,
    ((s1 = s ∧ q0 = q) ∨ (s1.host.now.val = t ∧ ∃ k owe sg6, selected sg6 ∧
      Whole.Step (hostConfigWithStatic cfg none sg6) ipChoices q (.expireReasm6 t k owe) q0)) ∧
    ((a = .Done ∧ s' = s1 ∧ kept s1 q0 ∧
      Whole.Step wide ipChoices q0 (.recv6 (wire p.val) (castOf cast != .unicast) .none) q0) ∨
     (s'.host.now.val = t ∧ ∃ q1 ev pos field,
      Whole.Frag6Ev t (wire p.val) (castOf cast != .unicast) pos field ev ∧ Whole.Step wide ipChoices q0 ev q1 ∧
      ((a = .Done ∧ kept s' q1) ∨
       (a = .Done ∧ ∃ ag qa ends sg6 q2, AgedRun6 c e4 e6 g4 g6 t q1 ag qa ∧ ReasmEnd6 ends ∧ ¬ ends.Reconfig ∧
          selected sg6 ∧
          TakenStep (hostConfigWithStatic wide none sg6) (hostConfigWithStatic cfg none sg6) ipChoices qa ends q2 ∧
          reads.below ends = [] ∧ reads.above ends = [] ∧ reads.up ends = [] ∧ reads.down ends = [] ∧
          (reads.time ends = none ∨ reads.time ends = some t) ∧ (sg6 ≠ none → reads.time ends = some t) ∧ kept s' q2) ∨
       (a = .Held ∧ Nonempty (V6HeldNative c e4 e6 r4 r6 g4 g6 s' q1 wide)))))

/-- The two checked gathering theorems cover every native MTU. -/
theorem cleared_gather6_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (fits : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (bounded : now.val < U64.max) (admitted : s.host.now.val ≤ now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val)) :
    ∃ a s', v6.gather (ipMem R MB) s now cast p header offset = ok (a, s') ∧
      ClearedGather6 c e4 e6 r4 r6 g4 g6 now.val cast p s q a s'
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) := by
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  have long : 40 ≤ p.length := by simpa [wire_length] using wf.1
  have time : now.val = max now.val s.host.now.val := (Nat.max_eq_left admitted).symm
  have clock : (if now > s.host.now then now else s.host.now).val = now.val := by
    split_ifs with later
    · rfl
    · exact Nat.le_antisymm admitted (Nat.le_of_not_lt later)
  by_cases normal : 576 ≤ c.mtu.val
  · obtain ⟨a, s', post⟩ := v6_gather_taking fits s q (inv.toEvolved (Or.inl normal)) entries unfinished now now.val time
      bounded cast p header offset decode fragment long wf.2.1 addressed source destination
    refine ⟨a, s', post.gather_ok, ?_⟩
    obtain ⟨s1, q0, pre, first, inv1, entries1, _, body⟩ := post.arrival
    refine ⟨s1, q0, ?_, ?_⟩
    · rcases first with ⟨_, rfl, rfl⟩ | ⟨k, owe, sg6, _, selected, step, time1, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [clock] at step
        exact Or.inr ⟨by rw [time1]; exact clock, k, owe, sg6, fun gw chosen => by rw [← clock]; exact selected gw chosen, step⟩
    · rcases body with ⟨done, same, drop⟩ | ⟨done, time1, _, _, _, _, q1, ev, frag, step, rest⟩ |
          ⟨held, time1, _, _, _, _, q1, ev, frag, step, ⟨payload⟩, _⟩
      · exact Or.inl ⟨done, same, ⟨inv1.toNative, entries1⟩, drop⟩
      · refine Or.inr ⟨time1, q1, ev, _, _, frag, step, ?_⟩
        rcases rest with ⟨inv2, entries2, _⟩ | ⟨ag, qa, ends, sg6, q2, aged, silent⟩
        · exact Or.inl ⟨done, inv2.toNative, entries2⟩
        · exact Or.inr (Or.inl ⟨done, ag, qa, ends, sg6, q2, aged, silent.reasm6_end, silent.not_reconfig, silent.route_ok,
            silent.takes, silent.below, silent.above, silent.up, silent.down, silent.time, silent.time_if_routed,
            silent.inv.toNative, silent.table⟩)
      · exact Or.inr ⟨time1, q1, ev, _, _, frag, step, Or.inr (Or.inr ⟨held, ⟨payload.toNative⟩⟩)⟩
  · obtain ⟨empty, _⟩ := inv.e6_nil_and_v6_len_zero_of_lt_1280 (by omega)
    obtain rfl : taken6 = none := by
      cases taken6 with
      | none => rfl
      | some _ => exact absurd empty (fits.router rfl)
    simp only [hostConfigTaking_none] at addressed ⊢
    obtain ⟨a, s', post⟩ := v6_gather_native_of_lt_576 s q inv (Nat.lt_of_not_le normal) entries unfinished now now.val time
      bounded cast p header offset decode fragment long wf.2.1 addressed source destination
    refine ⟨a, s', post.gather_ok, ?_⟩
    have plain : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := by
      simp [hostConfigWithStatic]
    obtain ⟨s1, q0, pre, first, inv1, entries1, body⟩ := post.arrival
    refine ⟨s1, q0, ?_, ?_⟩
    · rcases first with ⟨_, rfl, rfl⟩ | ⟨k, _, step, time1⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [clock] at step
        exact Or.inr ⟨by rw [time1]; exact clock, k, none, none, (fun _ none => by cases none), by rw [plain]; exact step⟩
    · rcases body with ⟨done, same, drop⟩ | ⟨done, _, time1, q1, ev, frag, step, rest⟩ |
          ⟨held, _, time1, q1, ev, frag, step, payload⟩
      · exact Or.inl ⟨done, same, ⟨inv1, entries1⟩, drop⟩
      · refine Or.inr ⟨time1, q1, ev, _, _, frag, step, ?_⟩
        rcases rest with ⟨inv2, entries2⟩ | ⟨ag, qa, ends, q2, aged, silent⟩
        · exact Or.inl ⟨done, inv2, entries2⟩
        · exact Or.inr (Or.inl ⟨done, ag, qa, ends, none, q2, aged, silent.reasm6_end, silent.not_reconfig,
            (fun _ none => by cases none), by rw [plain]; exact takenStep_self.2 silent.step, silent.below, silent.above, silent.up, silent.down,
            silent.time, (fun no => absurd rfl no), silent.inv, silent.table⟩)
      · exact Or.inr ⟨time1, q1, ev, _, _, frag, step, Or.inr (Or.inr ⟨held, payload⟩)⟩

/-- The same with nothing taken in. -/
theorem cleared_gather6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (bounded : now.val < U64.max) (admitted : s.host.now.val ≤ now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a s', v6.gather (ipMem R MB) s now cast p header offset = ok (a, s') ∧
      ClearedGather6 c e4 e6 r4 r6 g4 g6 now.val cast p s q a s' := by
  have law := cleared_gather6_taking (TakenAddress.fits6_none e6) inv entries unfinished now bounded admitted cast p
    header offset decode fragment (by rw [hostConfigTaking_none]; exact addressed)
  rwa [hostConfigTaking_none] at law

/-- Native gathering of an addressed fragment on the live routed state: the
actual result, the exact model run that ends at it, and what it keeps. -/
structure RoutedGather6 (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (a : RoutedV6IcmpArrival) (s' : StackDriven.IpState R MB)
    (es : List IpNativeRoutedEv) (q' : Whole.State) : Prop where
  run : RoutedRun6 c₀ now.val st es q' [.input (.ipv6 (wire p.val) (castOf cast != .unicast))]
  slot : v4SlotOf s'.host = v4SlotOf s.host
  outcome :
    (a = .Done ∧ IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
      ((s' = s ∧ q' = st.q ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now.val = now.val)) ∨
    (a = .Held ∧ s'.host.now.val = now.val ∧ (∃ e ∈ es, ipNativeRoutedTime c₀ e = some now.val) ∧
      Nonempty (RoutedV6Held c e4 e6 r4 r6 g4 g6 s' q'))

theorem native_v6_gather_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routes6 : st.routes6 = r6)
    (now : U64) (bounded : now.val < U64.max) (admitted : s.host.now.val ≤ now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a s' es q', v6.gather (ipMem R MB) s now cast p header offset = ok (a, s') ∧
      RoutedGather6 c₀ c e4 e6 r4 r6 g4 g6 now cast p s st a s' es q' := by
  let rs := st.q.paths.routes
  let only6 := rs.filter (fun e => e.key.ipv6)
  let W := withRoutes rs
  obtain ⟨a, s', cleared, body⟩ := cleared_gather6 inv.toEvolvedV6Only entries unfinished now bounded admitted
    cast p header offset decode fragment addressed
  obtain ⟨_, _, table⟩ := inv.reasm
  obtain ⟨actual, slot⟩ := v6_gather_clearV4 table cleared
  have restore {x : Whole.State} (checked : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' x) :
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 (restoreV4Ip s s') (W x) := inv.restore_v6 checked slot
  subst routes6
  have plain : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := by
    simp [hostConfigWithStatic]
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 g4 g6)
  have append {es : List IpNativeRoutedEv} {x y : Whole.State} {shown : List Whole.Below} {ev : Whole.Ev}
      (run : RoutedRun6 c₀ now.val st es (W x) shown) (ordinary : ¬ ev.Reconfig)
      (step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices (W x) ev (W y))
      (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
      (down : (Whole.whole H ipChoices).down ev = [])
      (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some now.val) :
      RoutedRun6 c₀ now.val st (es ++ [routedEv6 ev now.val none]) (W y) (shown ++ (Whole.whole H ipChoices).below ev) :=
    run.snoc host ev none ordinary (fun _ none => by cases none) (fun no => absurd rfl no) (by rw [plain]; exact step) rfl
      above up down timed
  obtain ⟨s1, q0, first, rest⟩ := body
  obtain ⟨pre, run0, routes0, start⟩ : ∃ pre, RoutedRun6 c₀ now.val st pre (W q0) [] ∧ q0.paths.routes = only6 ∧
      ((s1 = { s with host := clearV4Host s.host } ∧ W q0 = st.q ∧ pre = []) ∨ s1.host.now.val = now.val) := by
    rcases first with ⟨rfl, rfl⟩ | ⟨time1, k, owe, sg6, selected, step⟩
    · exact ⟨[], .nil, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨lifted, kept⟩ := step_withRoutes rs step (by simp)
      refine ⟨_, RoutedRun6.nil.snoc (H := H) host _ sg6 (by simp [Whole.Ev.Reconfig]) selected (fun _ => rfl)
        lifted rfl rfl rfl rfl (Or.inr rfl), kept, Or.inr time1⟩
  rcases rest with ⟨rfl, rfl, ⟨kept, entries1⟩, drop⟩ | ⟨time1, q1, ev, pos, field, frag, step, rest⟩
  · obtain ⟨lifted, _⟩ := step_withRoutes rs drop (by simp)
    have run1 := append run0 (by simp [Whole.Ev.Reconfig]) lifted rfl rfl rfl (Or.inl rfl)
    refine ⟨.Done, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries1, ?_⟩ }⟩
    rcases start with ⟨rfl, same, rfl⟩ | time1
    · refine Or.inl ⟨rfl, same, fun e mem => ?_⟩
      rw [List.nil_append, List.mem_singleton] at mem
      subst e; rfl
    · exact Or.inr time1
  · obtain ⟨lifted, routes1⟩ := step_withRoutes rs step (Or.inr (Or.inl ⟨_, _, _, _, _, frag⟩))
    obtain ⟨shows, above, up, down, timed⟩ := frag.io (H := H) (ch := ipChoices)
    have ordinary : ¬ ev.Reconfig := by rcases frag with rfl | ⟨_, rfl⟩ <;> simp [Whole.Ev.Reconfig]
    have run1 := append run0 ordinary lifted above up down (Or.inr timed)
    rw [shows, List.nil_append] at run1
    rcases rest with ⟨rfl, kept, entries1⟩ | ⟨rfl, ag, qa, ends, sg6, q2, aged, ending, ordinary2, selected, step2,
        below2, above2, up2, down2, timed2, routed2, kept, entries2⟩ | ⟨rfl, ⟨held⟩⟩
    · exact ⟨.Done, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries1, Or.inr time1⟩ }⟩
    · obtain ⟨agedRuns, routesA⟩ := agedRun6_withRoutes rs aged
      have run2 := run1.age host agedRuns aged.silent (by exact rfl)
      obtain ⟨lifted2, _⟩ := step_end6_withRoutes (routes := rs) (routesA.trans (routes1.trans routes0))
        (takenStep_self.1 step2) ending
      have run3 := run2.snoc (H := H) host ends sg6 ordinary2 selected routed2 lifted2 rfl above2 up2 down2 timed2
      rw [below2, List.append_nil] at run3
      exact ⟨.Done, _, _, _, actual, { run := run3, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries2, Or.inr time1⟩ }⟩
    · exact ⟨.Held, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inr ⟨rfl, time1,
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), timed⟩, ⟨.ofCleared inv slot held⟩⟩ }⟩

#print axioms v6_gather_v4Slot
#print axioms v6_gather_clearV4
#print axioms IpNativeRoutedInv.restore_v6
#print axioms cleared_gather6_taking
#print axioms cleared_gather6
#print axioms native_v6_gather_routed

end StackGlue.Poll
