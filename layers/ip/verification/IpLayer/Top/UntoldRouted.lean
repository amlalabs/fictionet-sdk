import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.ToldPathsOnly
import IpLayer.Top.RecordHop4
import IpLayer.Top.Rfc.NoticeAddress

/-! # The calls after which IP's next hops are what they were

`RecordHop4.lean` has the calls that send. Here are the others that the stack makes without telling the transports: an
arrival that IP hands up or holds, the end of what it held, a refusal of what it handed up, a path MTU, and the start and
end of a wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

/-- An arrival that IP does not answer itself keeps every next hop: IP takes a Redirect and a report of the link for
itself. -/
theorem arrive_routed (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Takes mem).arrive ip now below = ok (a, next)) (open_ : a ≠ .Done) : Keeps IpHostView.Routed mem ip next := by
  have moved := (ip_arrive_moves laws run).2
  cases below with
  | Packet packet =>
    have settings := moved.host.settings
    have redirect := moved.host.redirect.resolve_right fun learned => open_ learned.1.2
    simp only [hostSettings, Prod.mk.injEq] at settings
    refine keeps_routed laws ?_
    simp only [routing, Prod.mk.injEq]
    grind
  | _ => exact absurd moved.1 open_

private theorem owed_keeps {run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : run = Std.bind run fun r => ok (withOwed host (hostOwed r))) (ran : run = ok after) :
    KeepsRouting host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  exact ⟨by constructor <;> rfl, rfl⟩

private theorem paths_keep {run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : run = Std.bind run fun r => ok (withPaths host (hostPaths r))) (ran : run = ok after) :
    KeepsRouting host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame]
  exact ⟨by constructor <;> rfl, rfl⟩

/-- A transport's refusal of a datagram keeps every next hop. -/
theorem refused_routed (laws : MemLaws mem) {why} (run : (Takes mem).refused ip now why = ok next) :
    Keeps IpHostView.Routed mem ip next := by
  refine keeps_routed laws (?_ : KeepsRouting _ _).routing
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused mem ip now why = ok next at run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at run
  obtain ⟨held, -, run⟩ := Library.bind_ok_inv run
  cases held with
  | none => cases Library.ok_inj run; exact .refl _
  | some =>
    obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;>
    · obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      first
      | exact (tick_keeps tick).trans (owed_keeps (v6_refused_owed ..) told)
      | exact (tick_keeps tick).trans (owed_keeps (v4_refused_owed ..) told)

/-- The end of a datagram IP held keeps every next hop. -/
theorem release_routed (laws : MemLaws mem) {refused : Option (Option Refused)}
    (run : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now refused = ok next) :
    Keeps IpHostView.Routed mem ip next := by
  refine keeps_routed laws (?_ : KeepsRouting _ _).routing
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at run
  obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  split at told
  · obtain ⟨_, -, told⟩ := Library.bind_ok_inv told
    obtain ⟨_, -, told⟩ := Library.bind_ok_inv told
    rcases refused with _ | _ | _
    iterate 2 cases Library.ok_inj told; exact .refl _
    obtain ⟨⟨_, _⟩, tick, told⟩ := Library.bind_ok_inv told
    simp only [Std.uncurry_apply_pair] at told
    split at told
    · exact (tick_keeps tick).trans (owed_keeps (v4_refused_owed ..) told)
    · exact (tick_keeps tick).trans (owed_keeps (v6_refused_owed ..) told)
  · cases Library.ok_inj told; exact .refl _

/-- A path MTU that a transport learned keeps every next hop. -/
theorem path_too_big_routed (laws : MemLaws mem) {told : fictionet_interface_datagrams.TooBig}
    (run : Ip.path_too_big mem ip now told = ok next) : Keeps IpHostView.Routed mem ip next := by
  refine keeps_routed laws (?_ : KeepsRouting _ _).routing
  unfold Ip.path_too_big at run
  obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  refine (tick_keeps tick).trans ?_
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact paths_keep (lower_path_paths_only ..) lowered
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, lowered, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact paths_keep (too_big6_paths_only ..) lowered
    · cases Library.ok_inj run; exact .refl _

/-- To let IP take in answers for an address it has yet to hold keeps every next hop. -/
theorem set_acquiring4_routed (laws : MemLaws mem) {enabled : Bool} (run : Ip.set_acquiring4 mem ip enabled = ok next) :
    Keeps IpHostView.Routed mem ip next := by
  unfold Ip.set_acquiring4 at run
  cases enabled <;> (cases Library.ok_inj run; exact keeps_routed laws rfl)

/-- Asking for a transport's packet keeps every next hop. -/
theorem want_routed (laws : MemLaws mem) {send : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem ip now send = ok next) :
    Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (want_keeps_routing run).routing

/-- Giving up a packet IP owes keeps every next hop. -/
theorem unsent_routed (laws : MemLaws mem) {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok next) :
    Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (unsent_keeps_routing run).routing

/-- The clock of the path MTUs moved keeps every next hop. -/
theorem path_mtu_clock_routed (laws : MemLaws mem) (run : Host.path_mtu_clock mem ip.host now = ok after) :
    Keeps IpHostView.Routed mem ip { ip with host := after } :=
  keeps_routed laws (path_mtu_clock_keeps_routing run).routing

/-- The start of a wait for the link, and its end, keep every next hop. -/
theorem deferred_for_routed (laws : MemLaws mem) {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem ip now retry = ok next) :
    Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (congrArg routing (deferred_for_host run))

theorem lower_progress_routed (laws : MemLaws mem)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem ip = ok next) :
    Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (congrArg routing (lower_progress_host run))

/-- The end of reassemblies keeps every next hop. -/
theorem expire_keeps_routed (laws : MemLaws mem) (run : Ip.expire mem ip now = ok next) : Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (expire_keeps_routing run).routing

#print axioms arrive_routed
#print axioms refused_routed
#print axioms release_routed
#print axioms path_too_big_routed
#print axioms set_acquiring4_routed
#print axioms want_routed
#print axioms unsent_routed
#print axioms path_mtu_clock_routed
#print axioms deferred_for_routed
#print axioms lower_progress_routed
#print axioms expire_keeps_routed

end IpLayerTop
