import IpLayer.Effect.Settled.Host
import IpLayer.Effect.Ip.Emit
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.Ip.Wrap
import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Lemmas.Expire
import IpLayer.Top.Arrive.Settings
import IpLayer.Top.Arrive.Limit4

/-! # What only a configuration and the setters write, through each call of IP

Every call of IP but a configuration and the setters keeps `fitted` of its host (`SameFit`). An
arrival can change the IPv6 addresses, and keeps the rest of it. A datagram that is refused, by `refused` or by `release`, can
count in the rate limit of IPv4 error
messages, and keeps `settled` (`SameSettled`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire IpLayerQueue

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem apply6_fit {mem : Mem} {ip next : IpState} {now : U64} (run : Ip.apply6 mem ip now = ok next) :
    SameSettled ip.host next.host ∧ next.host.limit4 = ip.host.limit4 := by
  rw [IpLayerDropTo.native_apply6_field_frame mem now run]
  exact ⟨rfl, rfl⟩

theorem arrive_fit {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now below = ok (taken, next)) :
    SameSettled ip.host next.host ∧ next.host.limit4 = ip.host.limit4 := by
  obtain ⟨config, v4, -, table4, count4, table6, count6, routes, addresses, groups4, joined4, groups6, joined6, reports, -,
    configured⟩ := IpLayerTop.arrive_settings laws run
  refine ⟨?_, IpLayerTop.arrive_limit4 laws run⟩
  unfold SameSettled settled
  rw [v4, table4, count4, table6, count6, routes, addresses, groups4, joined4, groups6, joined6, reports, configured,
    show next.host.config.mtu = ip.host.config.mtu from congrArg (·.mtu) config,
    show next.host.config.any_ip = ip.host.config.any_ip from congrArg (·.any_ip) config]

theorem end_slot_fit {mem : Mem} {ip next : IpState} {slot : Usize} {now : U64}
    (run : Ip.end_slot mem ip slot now = ok next) : SameFit ip.host next.host := by
  unfold Ip.end_slot at run
  pop run
  pop run
  obtain ⟨ended, -, run⟩ := Library.bind_ok_inv run
  pop run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  pop run
  cases Library.ok_inj run
  split at told
  · cases family : ended.key.version with
    | V4 => simp only [family] at told; have same := v4_timed_out_fit told; exact same
    | V6 => simp only [family] at told; have same := v6_timed_out_fit told; exact same
  · cases Library.ok_inj told; exact .refl _

theorem expire_fit {mem : Mem} {ip next : IpState} {now : U64} (run : Ip.expire mem ip now = ok next) :
    SameFit ip.host next.host := by
  have loop : ∀ (clock : U64) (ip : IpState) (slot : Usize) answer,
      Ip.expire_loop mem ip clock slot = ok answer → SameFit ip.host answer.1 := by
    intro clock
    apply Ip.expire_loop.fixpoint_induct mem clock
      (motive := fun loop => ∀ ip slot answer, loop ip slot = ok answer → SameFit ip.host answer.1)
    · exact Loop.answers_admissible2 _
    · intro loop rest ip slot answer run
      dsimp only at run
      split at run
      · pop run
        obtain ⟨ended, end_, run⟩ := Library.bind_ok_inv run
        pop run
        have step : SameFit ip.host ended.host := by
          split at end_
          · exact end_slot_fit end_
          · cases Library.ok_inj end_; exact .refl _
        exact step.trans (rest ended _ answer run)
      · cases Library.ok_inj run; exact .refl _
  unfold Ip.expire at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨clock, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, looped, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact loop clock ip 0#usize _ looped

theorem unblocked_fit {mem : Mem} {ip next : IpState}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
      mem ip = ok next) :
    SameFit ip.host next.host := by
  cases Library.ok_inj ((ip_unblocked_effect mem ip).symm.trans run)
  exact .refl _

theorem lower_progress_fit {mem : Mem} {ip next : IpState}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress
      mem ip = ok next) :
    SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress at run
  pop2 run
  split at run
  · exact unblocked_fit (mem := mem) run
  · cases Library.ok_inj run; exact .refl _

theorem deferred_fit {mem : Mem} {ip next : IpState} {now : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred
      mem ip now = ok next) :
    SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred at run
  pop run
  split at run <;> (cases Library.ok_inj run; exact .refl _)

theorem deferred_for_fit {mem : Mem} {ip next : IpState} {now : U64} {retry : layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for
      mem ip now retry = ok next) : SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for at run
  obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
  have first := deferred_fit deferred
  obtain ⟨wake, -, run⟩ := Library.bind_ok_inv run
  cases wake <;> (cases Library.ok_inj run; exact first)

theorem set_acquiring4_fit {mem : Mem} {ip next : IpState} {enabled : Bool}
    (run : Ip.set_acquiring4 mem ip enabled = ok next) : SameFit ip.host next.host := by
  unfold Ip.set_acquiring4 at run
  cases enabled <;> (cases Library.ok_inj run; exact .refl _)

/-- The report that goes first is due no longer. -/
theorem emit_fit {mem : Mem} {ip next : IpState} {now : U64} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit
      mem ip now out = ok (next, out')) : SameFit { ip.host with reports := next.host.reports } next.host := by
  obtain ⟨_, _, _, _, _, tick, rfl⟩ := emit_writes run
  cases Library.ok_inj ((IpLayerHost.host_tick_spec mem ip.host now).symm.trans tick)
  rfl

theorem unsent_fit {mem : Mem} {ip next : IpState} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent
      mem ip now why = ok next) : SameFit { ip.host with reports := next.host.reports } next.host := by
  obtain ⟨_, _, rfl⟩ := unsent_writes run
  exact .refl _

theorem wrap_fit {mem : Mem} {ip next : IpState} {now : U64} {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
      mem ip now send out = ok (next, out')) :
    SameFit ip.host next.host := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := wrap_writes run
  exact rfl

theorem path_too_big_fit {mem : Mem} {ip next : IpState} {now : U64} {told : fictionet_interface_datagrams.TooBig}
    (run : Ip.path_too_big mem ip now told = ok next) : SameFit ip.host next.host := by
  unfold Ip.path_too_big at run
  obtain ⟨⟨clock, host⟩, tick, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have first := tick_fit tick
  cases family : told.destination with
  | V4 _ =>
    simp only [family] at run; pop run
    obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact first.trans (.of_paths (IpLayerTop.lower_path_paths_only mem host _ told) lowered)
  | V6 _ =>
    simp only [family] at run; pop run
    split at run
    · pop run
      obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact first.trans (.of_paths (IpLayerTop.too_big6_paths_only mem host clock _ told.mtu) lowered)
    · cases Library.ok_inj run; exact first

theorem refused_settled {mem : Mem} {ip next : IpState} {now : U64} {why}
    (run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok next) : SameSettled ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused at run
  obtain ⟨held, -, run⟩ := Library.bind_ok_inv run
  cases held with
  | none => cases Library.ok_inj run; exact .refl _
  | some pair =>
    rcases pair with ⟨datagram, which⟩
    obtain ⟨⟨clock, host⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have first := (tick_fit tick).settled
    pop run; pop run
    split at run
    · obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact first.trans (.of_owed (IpLayerTop.v6_refused_owed mem host clock datagram.link datagram.packet which (IpLayerMoves.host_tick_reached tick)) told)
    · obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact first.trans (.of_owed (IpLayerTop.v4_refused_owed mem host clock datagram.link false datagram.packet which
          (IpLayerMoves.host_tick_reached tick)) told)

theorem release_settled {mem : Mem} {ip next : IpState} {now : U64} {refused : Option (Option Refused)}
    (run : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now refused = ok next) :
    SameSettled ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at run
  obtain ⟨host, told, run⟩ := Library.bind_ok_inv run
  pop run; cases Library.ok_inj run
  split at told
  · obtain ⟨slot, -, told⟩ := Library.bind_ok_inv told
    obtain ⟨octets, -, told⟩ := Library.bind_ok_inv told
    cases refused with
    | none => cases Library.ok_inj told; exact .refl _
    | some answer =>
      cases answer with
      | none => cases Library.ok_inj told; exact .refl _
      | some which =>
        obtain ⟨⟨clock, ticked⟩, tick, told⟩ := Library.bind_ok_inv told
        simp only [Std.uncurry_apply_pair] at told
        have first := (tick_fit tick).settled
        cases family : slot.key.version with
        | V4 =>
          simp only [family] at told
          exact first.trans (.of_owed (IpLayerTop.v4_refused_owed mem ticked clock slot.cast false octets which
              (IpLayerMoves.host_tick_reached tick)) told)
        | V6 =>
          simp only [family] at told
          exact first.trans (.of_owed (IpLayerTop.v6_refused_owed mem ticked clock slot.cast octets which (IpLayerMoves.host_tick_reached tick)) told)
  · cases Library.ok_inj told; exact .refl _

end IpEffect
