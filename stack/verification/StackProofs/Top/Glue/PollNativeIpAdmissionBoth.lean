import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! `configure` and `set_any_ip`: the settings of both families change, then every owed
message is checked again, IPv4 first. Each message left has both decisions from the settings
of the host on return. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}

/-- A check leaves decisions that hold, and the message's family. -/
theorem IpOwedEntry.recheck_decided {view : IpAdmissionView} {family : reasm.Version} {clock : U64}
    {entry kept : IpOwedEntry} (decided : entry.Decided) (passes : entry.recheck view family clock = some kept) :
    kept.Decided ∧ owedFamily kept.frame = owedFamily entry.frame ∧
      (owedFamily entry.frame = family → kept.source = view ∧ kept.route = view) ∧
      (owedFamily entry.frame ≠ family → kept = entry) := by
  rcases IpOwedEntry.recheck_of passes with ⟨other, rfl⟩ | ⟨same, frame, checked, rfl⟩
  · exact ⟨decided, rfl, fun is => (other is).elim, fun _ => rfl⟩
  · obtain ⟨whole, source, route, bytes, tos, is⟩ := IpAdmissionView.recheckBoth_decided checked
    exact ⟨⟨whole, source, route, bytes.trans decided.bytes, tos.trans decided.tos⟩, is, fun _ => ⟨rfl, rfl⟩,
      fun other => (other same).elim⟩

/-- The book after both checks: `first` is the reading at the IPv4 check, `second` at the
IPv6 one, and each has the settings of its family that the host has at the end. -/
theorem IpOwedBook.At.rechecked_both {book : IpOwedBook} (here : book.At host) {first second : IpAdmissionView}
    {clock4 clock6 : U64} (settings4 : first.SameSettings .V4 (ipAdmissionView after))
    (settings6 : second.SameSettings .V6 (ipAdmissionView after)) (fits4 : after.v4_len.val ≤ 4)
    (fits6 : after.v6_len.val ≤ 4) (count : after.icmp.count = host.icmp.count)
    (ring : Owes (ipMem R MB) after.icmp
      (((book.recheck first .V4 clock4).recheck second .V6 clock6).pending.map (·.frame))) :
    ((book.recheck first .V4 clock4).recheck second .V6 clock6).At after := by
  obtain ⟨split4, order4⟩ := IpOwedEntry.recheck_ids first .V4 clock4 book.pending
  obtain ⟨split6, order6⟩ := IpOwedEntry.recheck_ids second .V6 clock6
    (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4))
  have decided4 : ∀ kept ∈ book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4), kept.Decided ∧
      (owedFamily kept.frame = .V4 → kept.Current (ipAdmissionView after)) := by
    intro kept listed
    obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
    obtain ⟨decided, is, taken, _⟩ := IpOwedEntry.recheck_decided (here.decided entry there) passes
    refine ⟨decided, fun four => ?_⟩
    obtain ⟨source, route⟩ := taken (is.symm.trans four)
    rw [IpOwedEntry.Current, four, source, route]
    exact ⟨settings4, settings4⟩
  have done := here.leave (after := after)
    (gone := (book.pending.filter fun entry => (entry.recheck first .V4 clock4).isNone).map
        (⟨·, .rejected, clock4, first⟩) ++
      ((book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filter
        fun entry => (entry.recheck second .V6 clock6).isNone).map (⟨·, .rejected, clock6, second⟩))
    (rest := (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filterMap
      (IpOwedEntry.recheck second .V6 clock6))
    (by
      rw [List.map_append, List.map_map, List.map_map, List.append_assoc]
      exact (split6.append_left _).trans split4)
    (order6.trans order4)
    (by
      intro one listed
      rcases List.mem_append.mp listed with listed | listed
      · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
        exact here.decided entry (List.mem_of_mem_filter there)
      · obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
        exact (decided4 entry (List.mem_of_mem_filter there)).1)
    (by
      intro one listed sent
      rcases List.mem_append.mp listed with listed | listed <;>
        (obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed; cases sent))
    (by
      intro kept listed
      obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
      exact (IpOwedEntry.recheck_decided (decided4 entry there).1 passes).1)
    (by
      intro kept listed
      obtain ⟨entry, there, passes⟩ := List.mem_filterMap.mp listed
      obtain ⟨_, is, taken, untouched⟩ := IpOwedEntry.recheck_decided (decided4 entry there).1 passes
      cases family : owedFamily entry.frame with
      | V4 => rw [untouched (by rw [family]; decide)]; exact (decided4 entry there).2 family
      | V6 =>
        obtain ⟨source, route⟩ := taken family
        rw [IpOwedEntry.Current, is, family, source, route]
        exact ⟨settings6, settings6⟩)
    fits4 fits6 count ring
  have same : ((book.recheck first .V4 clock4).recheck second .V6 clock6) = ⟨book.births, book.left ++
      ((book.pending.filter fun entry => (entry.recheck first .V4 clock4).isNone).map
        (⟨·, .rejected, clock4, first⟩) ++
      ((book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filter
        fun entry => (entry.recheck second .V6 clock6).isNone).map (⟨·, .rejected, clock6, second⟩)),
      (book.pending.filterMap (IpOwedEntry.recheck first .V4 clock4)).filterMap
        (IpOwedEntry.recheck second .V6 clock6)⟩ := by
    simp only [IpOwedBook.recheck, List.append_assoc]
  rw [same]; exact done

/-- Two checks one after the other, IPv4 at `changed4` and IPv6 at `changed6`, and then the end of
the call, which writes nothing a message is checked against. -/
theorem IpOwedKept.both {now : U64} {changed4 middle changed6 last : StackDifftest.StackHost R MB}
    (stage4 : IpOwedRecheck call .V4 host changed4 middle now) (stage6 : IpOwedRecheck call .V6 middle changed6 last now)
    (tail : after = last ∨ IpOwedPause call last after)
    (ring4 : changed4.icmp = host.icmp) (clock4 : changed4.now = host.now)
    (check4 : changed4.v4_len.val ≤ 4 ∧ changed4.v6_len.val ≤ 4)
    (run4 : Host.revalidate_owed (ipMem R MB) changed4 now .V4 = ok middle)
    (ring6 : changed6.icmp = middle.icmp) (clock6 : changed6.now = host.now)
    (check6 : changed6.v4_len.val ≤ 4 ∧ changed6.v6_len.val ≤ 4)
    (run6 : Host.revalidate_owed (ipMem R MB) changed6 now .V6 = ok last ∨
      (changed6.icmp.len = 0#usize ∧ last = changed6))
    (settings4 : (ipAdmissionView changed4).SameSettings .V4 (ipAdmissionView after))
    (view6 : ipAdmissionView changed6 = ipAdmissionView after)
    (ring : after.icmp = last.icmp) (fits : after.v4_len.val ≤ 4 ∧ after.v6_len.val ≤ 4) :
    IpOwedKept call host after [.family .V4, .family .V6] := by
  intro book here now_
  have frame4 := revalidate_ring_only run4
  have viewMiddle : ipAdmissionView middle = ipAdmissionView changed4 := by rw [frame4]; rfl
  obtain ⟨_, ran4, _, count4, _, _, owes4, _⟩ := (ipAdmissionView_reads changed4 check4.1 check4.2).recheck_run
    ipMem_laws now .V4 (book.pending.map fun entry => (entry, entry.frame))
    (by rw [ring4, List.map_map]; exact here.ring) (by rw [ring4]; exact here.count)
  cases Library.ok_inj (ran4.symm.trans run4)
  rw [IpAdmissionView.survivors_frames, List.map_map] at owes4
  have now4 : middle.now = host.now := (congrArg IpAdmissionView.stored viewMiddle).trans clock4
  have first : IpOwedStep call host book middle _ _ := .rechecked stage4
  -- The ring after the IPv4 check is that of the book after it.
  have owed : Owes (ipMem R MB) changed6.icmp ((book.recheck (ipAdmissionView middle) .V4
      (core.cmp.impls.OrdU64.max now middle.now)).pending.map (·.frame)) := by
    rw [ring6]
    change Owes _ _ ((book.pending.filterMap (IpOwedEntry.recheck _ _ _)).map _)
    rw [IpOwedEntry.recheck_frames, viewMiddle, show middle.now = changed4.now by rw [now4, clock4]]
    exact owes4
  have placesMiddle : changed6.icmp.count = host.icmp.count := by rw [ring6, count4, ring4]
  -- The ring after the IPv6 check, whether it ran or had nothing to do.
  have done : last.icmp.count = host.icmp.count ∧ ipAdmissionView last = ipAdmissionView changed6 ∧
      Owes (ipMem R MB) last.icmp (((book.recheck (ipAdmissionView middle) .V4
        (core.cmp.impls.OrdU64.max now middle.now)).recheck (ipAdmissionView last) .V6
        (core.cmp.impls.OrdU64.max now last.now)).pending.map (·.frame)) := by
    rcases run6 with run6 | ⟨empty, rfl⟩
    · have frame6 := revalidate_ring_only run6
      have viewLast : ipAdmissionView last = ipAdmissionView changed6 := by rw [frame6]; rfl
      obtain ⟨_, ran6, _, count6, _, _, owes6, _⟩ :=
        (ipAdmissionView_reads changed6 check6.1 check6.2).recheck_run ipMem_laws now .V6
          ((book.recheck (ipAdmissionView middle) .V4 (core.cmp.impls.OrdU64.max now middle.now)).pending.map
            fun entry => (entry, entry.frame))
          (by rw [List.map_map]; exact owed) (by rw [placesMiddle]; exact here.count)
      cases Library.ok_inj (ran6.symm.trans run6)
      rw [IpAdmissionView.survivors_frames, List.map_map] at owes6
      refine ⟨by rw [count6, placesMiddle], viewLast, ?_⟩
      change Owes _ _ ((List.filterMap (IpOwedEntry.recheck _ _ _) _).map _)
      rw [IpOwedEntry.recheck_frames, viewLast, show last.now = changed6.now from
        congrArg IpAdmissionView.stored viewLast]
      exact owes6
    · have none : (book.recheck (ipAdmissionView middle) .V4
          (core.cmp.impls.OrdU64.max now middle.now)).pending = [] := by
        have len := owed.frames_len
        rw [empty] at len
        simpa using len
      refine ⟨placesMiddle, rfl, ?_⟩
      rw [none] at owed
      change Owes _ _ ((List.filterMap (IpOwedEntry.recheck _ _ _) (IpOwedBook.pending (book.recheck _ _ _))).map _)
      rw [none]; exact owed
  obtain ⟨count6, viewLast, owes⟩ := done
  have second := IpOwedStep.rechecked (book := book.recheck (ipAdmissionView middle) .V4
    (core.cmp.impls.OrdU64.max now middle.now)) (call := call) stage6
  have view : ipAdmissionView last = ipAdmissionView after := viewLast.trans view6
  have third : IpOwedRun call last ((book.recheck (ipAdmissionView middle) .V4
      (core.cmp.impls.OrdU64.max now middle.now)).recheck (ipAdmissionView last) .V6
      (core.cmp.impls.OrdU64.max now last.now)) after
      ((book.recheck (ipAdmissionView middle) .V4 (core.cmp.impls.OrdU64.max now middle.now)).recheck
        (ipAdmissionView last) .V6 (core.cmp.impls.OrdU64.max now last.now)) [] := by
    rcases tail with rfl | stage
    · exact .refl _ _
    · exact .one (.quiet stage (fun family => by rw [view]; exact .refl family _)
        (.inl (congrArg IpAdmissionView.stored view).symm) (.inl (congrArg IpAdmissionView.redirect4 view).symm))
        (by rw [ring]; exact owes)
  have clock : after.now = host.now :=
    (congrArg IpAdmissionView.stored (view.symm.trans viewLast)).trans clock6
  refine ⟨_, .step first (by rw [← ring6]; exact owed) (.step second owes third), here.rechecked_both ?_ ?_ fits.1 fits.2
    (by rw [ring]; exact count6) (by rw [ring]; exact owes), by rw [clock]; exact now_, ?_⟩
  · rw [viewMiddle]; exact settings4
  · rw [view]; exact .refl _ _
  · rw [IpOwedBook.recheck_sent, IpOwedBook.recheck_sent]

/-- The host at which the IPv4 check of `configure` ran has the IPv4 settings of the host on
return: the two differ only in the IPv6 addresses and router. -/
theorem NativeStackConfigureStages.settings4 {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    (ipAdmissionView stages.gw.kept).SameSettings .V4 (ipAdmissionView out.ip.host) := by
  have rechecked := revalidate_ring_only stages.recheckKept
  have configured := IpLayerDropTo.native_configure6_field_frame (ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  rw [stages.returned_layers.2.1, configured, rechecked]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `set_any_ip`, on or off, also to the value it had. -/
theorem IpCallKeeps.set_any_ip {before out : Stack R MB} {anyIp : Bool}
    (run : Stack.set_any_ip before anyIp = ok out) :
    IpCallKeeps (.setAnyIp anyIp) before.last_now before.ip out.ip := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at run
  obtain ⟨_, passes, run⟩ := Library.bind_ok_inv run
  obtain ⟨middle, run4, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨last, run6, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have kept : out.ip.host = last := by
    unfold Stack.copied at run
    iterate 8 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
  let changed : StackDifftest.StackHost R MB :=
    { before.ip.host with config := { before.ip.host.config with any_ip := anyIp } }
  have frame4 : middle = { changed with icmp := middle.icmp } := revalidate_ring_only run4
  have frame6 : last = { middle with icmp := last.icmp } := revalidate_ring_only run6
  refine .of (checks := [.family .V4, .family .V6]) rfl ?_
  rw [kept]
  refine .withReads fun reads => ?_
  obtain ⟨_, fits4, fits6⟩ := ipAdmissionView_of_reads reads
  have viewMiddle : ipAdmissionView middle = ipAdmissionView changed := by rw [frame4]; rfl
  have viewLast : ipAdmissionView last = ipAdmissionView middle := by rw [frame6]; rfl
  have lenMiddle : middle.v4_len.val ≤ 4 ∧ middle.v6_len.val ≤ 4 := by rw [frame4]; exact ⟨fits4, fits6⟩
  have lenLast : last.v4_len.val ≤ 4 ∧ last.v6_len.val ≤ 4 := by rw [frame6]; exact lenMiddle
  refine .both (changed4 := changed) (changed6 := middle) (last := last) (.anyIp4 rfl run4) (.anyIp6 rfl run4 run6)
    (.inl rfl) rfl rfl ⟨fits4, fits6⟩ run4
    rfl (by rw [frame4]) lenMiddle (.inl run6) ?_ viewLast.symm rfl lenLast
  rw [viewLast, viewMiddle]
  exact .refl _ _

/-- `configure`, accepted or refused. -/
theorem IpCallKeeps.configure {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {accepted : Bool}
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (accepted, out)) :
    IpCallKeeps (.configure v4 n4 v6 n6 routing accepted) before.last_now before.ip out.ip := by
  cases accepted with
  | false => exact .same (by rw [stack_configure_false_eq run]) rfl
  | true =>
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨six, there, last, run6, counted⟩ := native_configure6_recheck_stages stages.configure6
  obtain ⟨fits4, len6, clock4⟩ := stages.recheck4_host
  have frame4 := revalidate_ring_only stages.recheckKept
  have same := stages.returned_layers.2.1
  have view6 : ipAdmissionView six.routed = ipAdmissionView out.ip.host := by rw [same]; exact there.reading
  have clockMiddle : stages.gatewaySet.host.now = before.ip.host.now := by
    have e := congrArg (fun host : StackDifftest.StackHost R MB => host.now) frame4
    exact e.trans clock4
  have lenMiddle : stages.gatewaySet.host.v4_len.val ≤ 4 := by
    have e := congrArg (fun host : StackDifftest.StackHost R MB => host.v4_len) frame4
    rw [show stages.gatewaySet.host.v4_len = stages.gw.kept.v4_len from e]; exact fits4
  have fitsOut : out.ip.host.v4_len.val ≤ 4 ∧ out.ip.host.v6_len.val ≤ 4 := by
    rw [same, there.returnedCounts.1, there.returnedCounts.2, there.count4]
    exact ⟨lenMiddle, there.fits⟩
  refine .of (checks := [.family .V4, .family .V6]) rfl ?_
  refine .withReads fun reads => ?_
  obtain ⟨_, _, fits6⟩ := ipAdmissionView_of_reads reads
  have ends : { last with six := { last.six with
      changes := core.num.U64.wrapping_add last.six.changes 1#u64 } } = out.ip.host := by rw [same]; exact counted.symm
  have stage6 : IpOwedRecheck ⟨.configure v4 n4 v6 n6 routing true, before.last_now, before.ip, out.ip⟩ .V6
      stages.gatewaySet.host six.routed last before.last_now := .configure6 rfl rfl rfl rfl stages six run6
  exact .both (.configure4 rfl rfl rfl rfl stages) stage6 (.inr (.counted stage6 rfl ends))
    (stages.keeps_owed_before_recheck stages.gw) clock4 ⟨fits4, by rw [len6]; exact fits6⟩ stages.recheckKept
    there.ring (there.clock.trans clockMiddle) ⟨by rw [there.count4]; exact lenMiddle, there.fits⟩ run6
    stages.settings4 view6 (by rw [← ends]) fitsOut

end StackGlue.Poll
