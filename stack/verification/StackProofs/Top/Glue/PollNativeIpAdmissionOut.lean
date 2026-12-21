import StackProofs.Top.Glue.PollNativeIpAdmissionKept
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import StackProofs.Top.Glue.PollNativeIpAdmissionCalls
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import IpLayer.Top.Join.ToldPathsOnly

/-! The book over the calls by which the layer above sends and asks, and over those that only
note when to try again: no message changes in any of them, and none is sent. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip IpLayerTop
open fictionet_interface_datagrams (IpSend TooBig)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {ip after : StackDriven.IpState R MB}

/-- The clocks of a call asked at `now`, from a host whose clock was `start`. -/
theorem ipCallClock_cut (asked start : U64) : IpClocksCut (IpCallClock asked start) := by
  intro now here clock cutting
  rw [Machines.call_time_eq] at cutting
  obtain rfl := Library.ok_inj cutting
  have cut : ∀ value : U64, (Machines.callNow value).val = min value.val (U64.max - 1) := Machines.callNow_val
  rcases here with rfl | rfl | same | same
  · exact .inr (.inr (.inl (cut _)))
  · exact .inr (.inr (.inr (cut _)))
  · exact .inr (.inr (.inl (by rw [cut, same]; omega)))
  · exact .inr (.inr (.inr (by rw [cut, same]; omega)))

theorem IpOwedKept.header {request : IpSend U32 Unit} {answer : _}
    (run : (ipLayer R MB).header ip request = ok (answer, after)) : IpOwedKept call ip.host after.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (ipMem R MB) ip request = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← (Library.ok_pair_inj run).2]; exact .refl _ _

theorem IpOwedKept.pull {now : U64} {answer : _} (run : (ipTakes R MB).pull ip now = ok (answer, after)) :
    IpOwedKept call ip.host after.host := by
  rw [← (Library.ok_pair_inj ((IpLayerSend.pull_spec (ipMem R MB) ip now).symm.trans run)).2]; exact .refl _ _

theorem IpOwedKept.take_failed_v6 {answer : Option U64}
    (run : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (answer, after)) : IpOwedKept call ip.host after.host := by
  rw [ip_take_failed_v6_keeps_now run]; exact .refl _ _

theorem IpOwedKept.lower_progress (run : (ipTakes R MB).LayerInst.lower_progress ip = ok after) :
    IpOwedKept call ip.host after.host := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) ip with same | cleared
  · cases Library.ok_inj (same.symm.trans run); exact .refl _ _
  · cases Library.ok_inj (cleared.symm.trans run); exact .refl _ _

theorem IpOwedKept.acquiring {enabled : Bool} (plain : call.op.Plain) (mine : ip.host = call.before.host)
    (ends : after.host = call.after.host)
    (run : Ip.set_acquiring4 (ipMem R MB) ip enabled = ok after) :
    IpOwedKept call ip.host after.host := by
  unfold Ip.set_acquiring4 at run
  split at run <;> cases Library.ok_inj run <;>
    exact IpOwedQuiet.kept (.whole (host := ip.host) plain mine ends rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- `want`: the host only notes when the sender can try again. -/
theorem IpOwedKept.want {now : U64} {request : IpSend U32 Unit} (plain : call.op.Plain)
    (mine : ip.host = call.before.host) (ends : after.host = call.after.host)
    (run : (ipLayer R MB).want ip now request = ok after) : IpOwedKept call ip.host after.host := by
  obtain ⟨_, _, rfl⟩ := ip_want_wake_fields run
  exact IpOwedQuiet.kept (.whole (host := ip.host) plain mine ends rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem IpOwedKept.unblocked (run : (ipTakes R MB).LayerInst.unblocked ip = ok after) :
    IpOwedKept call ip.host after.host := by
  change ok { ip with deferred_at := core.num.U64.MAX, retry := none } = ok after at run
  cases Library.ok_inj run
  exact .refl _ _

theorem ip_deferred_keeps_host {now : U64} (run : (ipTakes R MB).LayerInst.deferred ip now = ok after) :
    after.host = ip.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred (ipMem R MB) ip now = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (cases Library.ok_inj run; rfl)

theorem IpOwedKept.deferred {now : U64} (run : (ipTakes R MB).LayerInst.deferred ip now = ok after) :
    IpOwedKept call ip.host after.host := by
  rw [ip_deferred_keeps_host run]; exact .refl _ _

theorem IpOwedKept.deferred_for {now : U64} {retry : layer.Retry}
    (run : (ipTakes R MB).LayerInst.deferred_for ip now retry = ok after) : IpOwedKept call ip.host after.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for (ipMem R MB) ip now retry = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at run
  obtain ⟨held, first, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  have same : after.host = held.host := by
    cases front <;> (cases Library.ok_inj run; rfl)
  rw [same]
  exact .deferred first

private theorem cache_hop4_redirect {host next : StackDifftest.StackHost R MB} {source destination : U32} {tos : U8}
    (run : Host.cache_hop4 (ipMem R MB) host source destination tos = ok next) :
    next.redirect4_set = true → host.redirect4_set = true := by
  unfold Host.cache_hop4 at run
  obtain ⟨⟨_, set⟩, chosen, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have kept : set = true → host.redirect4_set = true := by
    intro on
    split at chosen
    · assumption
    · rw [(Library.ok_pair_inj chosen).2]; exact on
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; exact kept
  · cases Library.ok_inj run; exact kept

/-- `wrap` learns no Redirect. -/
theorem ip_wrap_redirect {now : U64} {request : IpSend U32 Unit} {out written : Slice U8}
    (run : (ipLayer R MB).wrap ip now request out = ok (after, written)) :
    after.host.redirect4_set = true → ip.host.redirect4_set = true := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) ip now request out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases from_ : request.source <;> cases to_ : request.destination <;> simp only [from_, to_] at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨host, cached, run⟩ := Library.bind_ok_inv run
    have kept : host.redirect4_set = true → ip.host.redirect4_set = true := by
      split at cached
      · have kept := cache_hop4_redirect cached
        exact kept
      · cases Library.ok_inj cached; exact id
    have same : after.host.redirect4_set = host.redirect4_set := by
      obtain ⟨df, _, run⟩ := Library.bind_ok_inv run
      cases df with
      | Set =>
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        rw [← (Library.ok_pair_inj run).1]
      | Clear =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨taken, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases taken with
        | none =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · rw [← (Library.ok_pair_inj run).1]
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            rw [← (Library.ok_pair_inj run).1]
        | some _ =>
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          rw [← (Library.ok_pair_inj run).1]
    rw [same]; exact kept
  · rw [← (Library.ok_pair_inj run).1]; exact id
  · rw [← (Library.ok_pair_inj run).1]; exact id
  · obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨next, _⟩, written, run⟩ := Library.bind_ok_inv run
    rw [← (Library.ok_pair_inj run).1]
    intro on
    have first : host.redirect4_set = ip.host.redirect4_set := by
      split at moved
      · unfold Host.set_now at moved
        obtain ⟨_, _, moved⟩ := Library.bind_ok_inv moved
        obtain ⟨_, _, moved⟩ := Library.bind_ok_inv moved
        obtain ⟨⟨_, _⟩, _, moved⟩ := Library.bind_ok_inv moved
        simp only [Std.uncurry_apply_pair] at moved
        split at moved <;> (cases Library.ok_inj moved; rfl)
      · cases Library.ok_inj moved; rfl
    have second : next.redirect4_set = host.redirect4_set := by
      unfold wrap6 at written
      obtain ⟨_, _, written⟩ := Library.bind_ok_inv written
      obtain ⟨_, _, written⟩ := Library.bind_ok_inv written
      obtain ⟨⟨_, _, _, _⟩, _, written⟩ := Library.bind_ok_inv written
      simp only [Std.uncurry_apply_pair] at written
      obtain ⟨⟨_, _⟩, _, written⟩ := Library.bind_ok_inv written
      simp only [Std.uncurry_apply_pair] at written
      rw [← (Library.ok_pair_inj written).1]
    rw [← first, ← second]; exact on

/-- `wrap`: the clock, and the routes it remembers. A learned Redirect may be forgotten. -/
theorem IpOwedKept.wrap {now : U64} {request : IpSend U32 Unit} {out written : Slice U8}
    (plain : call.op.Plain) (mine : ip.host = call.before.host) (ends : after.host = call.after.host)
    (cut : IpClocksCut call.clock) (time : call.clock now) (late : ip.host.now.val ≤ Machines.callTime now)
    (run : (ipLayer R MB).wrap ip now request out = ok (after, written)) : IpOwedKept call ip.host after.host := by
  have fields := ip_wrap_fields_preserved run
  refine (IpOwedQuiet.of_fields (mine ▸ ends ▸ .whole plain) ?_ ?_ fields.icmp fields.v4 fields.v4_len fields.v6 fields.v6_len fields.routes4
    fields.routes4_len fields.routes6 fields.routes6_len fields.config).kept
  · refine .inr (cut now time _ ?_)
    rw [Machines.call_time_eq, fields.now_eq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU64.max_val, Machines.callNow_val]
    exact (Nat.max_eq_left late).symm
  · have forgets := ip_wrap_redirect run
    unfold IpLayerHost.redirOf
    rw [fields.redirect4_src, fields.redirect4_dst, fields.redirect4_tos, fields.redirect4_gw]
    cases set : after.host.redirect4_set with
    | false => exact .inr rfl
    | true => exact .inl (by rw [forgets set])

/-- A path report told to IP: the clock and the path limits. -/
theorem IpOwedKept.path_too_big {now : U64} {report : TooBig} (plain : call.op.Plain)
    (mine : ip.host = call.before.host) (ends : after.host = call.after.host) (cut : IpClocksCut call.clock) (time : call.clock now)
    (run : Ip.path_too_big (ipMem R MB) ip now report = ok after) : IpOwedKept call ip.host after.host := by
  unfold Ip.path_too_big at run
  obtain ⟨⟨clock, moved⟩, ticked, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have quiet := IpOwedQuiet.tick (call := call) cut time ticked
  have frame : moved = { ip.host with now := moved.now } := by
    unfold Host.tick at ticked
    obtain ⟨_, _, ticked⟩ := Library.bind_ok_inv ticked
    split at ticked <;> rw [← (Library.ok_pair_inj ticked).2]
  have paths {next : StackDifftest.StackHost R MB} (same : withPaths moved (hostPaths next) = next)
      (ends : next = call.after.host) :
      IpOwedKept call ip.host next := by
    have whole : IpOwedPause call ip.host next := mine ▸ ends ▸ .whole plain
    rw [← same] at whole ⊢
    exact IpOwedQuiet.kept (.of_fields whole quiet.moved quiet.redirect quiet.ring (by rw [frame])
      (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame])
      (by rw [frame]) (by rw [frame]) (by rw [frame]))
  cases toward : report.destination with
  | V4 _ =>
    simp only [toward] at run
    obtain ⟨to_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have only_ := lower_path_paths_only (ipMem R MB) moved to_ report
    rw [lowered, Std.bind_ok, ok.injEq] at only_
    exact paths only_.symm ends
  | V6 _ =>
    simp only [toward] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨to_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have only_ := too_big6_paths_only (ipMem R MB) moved clock to_ report.mtu
      rw [lowered, Std.bind_ok, ok.injEq] at only_
      exact paths only_.symm ends
    · cases Library.ok_inj run; exact quiet.kept

end StackGlue.Poll
