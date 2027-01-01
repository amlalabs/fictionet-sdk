import IpLayer.Effect.Settled.Reads
import IpLayer.Effect.Settled.Send
import IpLayer.Effect.Apply6Loop
import IpLayer.Top.LocalCall

/-! # What each call of IP does to what its caller knows

`IpReads mem ip view` says `view` (`IpHostView`) is the reading of the IP value `ip` in the memory
`mem`. An IP value in a lawful memory has one reading. Each call of IP has one statement here, of
what it keeps of the reading: `Keeps kept mem ip next` says `next` has a reading, and `kept` holds
from any reading of `ip` to it. A caller follows IP through its calls by these statements alone. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Layer" => Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

/-- `view` is what a caller can know of the IP value `ip` in memory `mem`. -/
def IpReads (mem : Mem) (ip : IpState) (view : IpHostView) : Prop := IpEffect.HostReads mem ip.host view

/-- An IP value in a lawful memory has a reading. -/
theorem IpReads.exists {mem : Mem} (laws : MemLaws mem) (ip : IpState) : ∃ view, IpReads mem ip view :=
  IpEffect.HostReads.exists laws ip.host

/-- The reading of an IP value, from what its four tables read as. -/
theorem IpReads.of_tables {mem : Mem} {ip : IpState} {addresses4 : Slice Cidr4} {addresses6 : Slice Cidr6}
    {routes4 : Slice routes.Route4} {routes6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok addresses4)
    (read6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok addresses6)
    (readRoutes4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok routes4)
    (readRoutes6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref ip.host.routes6 = ok routes6) :
    IpReads mem ip (tablesView ip.host addresses4 addresses6 routes4 routes6) :=
  IpEffect.HostReads.of_tables read4 read6 readRoutes4 readRoutes6

/-- An IP value has at most one reading. -/
theorem IpReads.unique {mem : Mem} {ip : IpState} {view other : IpHostView} (first : IpReads mem ip view)
    (second : IpReads mem ip other) : view = other :=
  IpEffect.HostReads.unique first second

/-- From `ip` to `next` the reading keeps `kept`: `next` has a reading, and `kept` holds from any reading of
`ip` to it. -/
def Keeps (kept : IpHostView → IpHostView → Prop) (mem : Mem) (ip next : IpState) : Prop :=
  ∀ view, IpReads mem ip view → ∃ after, IpReads mem next after ∧ kept view after

/-- A step that leaves every reading keeps any `kept` that holds from a view to itself. -/
theorem Keeps.of_reads {kept : IpHostView → IpHostView → Prop} {mem : Mem} {ip next : IpState}
    (same : ∀ view, kept view view) (reads : ∀ view, IpReads mem ip view → IpReads mem next view) :
    Keeps kept mem ip next := fun view read => ⟨view, reads view read, same view⟩

theorem Keeps.mono {kept wider : IpHostView → IpHostView → Prop} {mem : Mem} {ip next : IpState}
    (keeps : Keeps kept mem ip next) (wide : ∀ view after, kept view after → wider view after) :
    Keeps wider mem ip next := fun view reads =>
  let ⟨after, read, held⟩ := keeps view reads
  ⟨after, read, wide view after held⟩

theorem Keeps.trans {kept : IpHostView → IpHostView → Prop} {mem : Mem} {ip middle next : IpState}
    (chain : ∀ a b c, kept a b → kept b c → kept a c) (first : Keeps kept mem ip middle)
    (second : Keeps kept mem middle next) : Keeps kept mem ip next := fun view reads =>
  let ⟨between, read, held⟩ := first view reads
  let ⟨after, read', held'⟩ := second between read
  ⟨after, read', chain view between after held held'⟩

private theorem keeps_rate {mem : Mem} (laws : MemLaws mem) {ip next : IpState}
    (same : IpEffect.SameSettled ip.host next.host ∧ next.host.limit4 = ip.host.limit4) :
    Keeps IpHostView.Fitted mem ip next := fun _ reads =>
  let ⟨after, read⟩ := IpReads.exists laws next
  ⟨after, read, IpEffect.HostReads.fitted reads read same.1 same.2⟩

private theorem keeps_fitted {mem : Mem} (laws : MemLaws mem) {ip next : IpState}
    (same : IpEffect.SameFit ip.host next.host) : Keeps IpHostView.Fitted mem ip next :=
  keeps_rate laws ⟨same.settled, same.limit4⟩

/-- What a host keeps of what only a configuration and the setters write, its reading keeps. -/
theorem keeps_settled {mem : Mem} (laws : MemLaws mem) {ip next : IpState}
    (same : IpEffect.SameSettled ip.host next.host) : Keeps IpHostView.Settled mem ip next := fun _ reads =>
  let ⟨after, read⟩ := IpReads.exists laws next
  ⟨after, read, IpEffect.HostReads.settled reads read same⟩

/-- `Layer::unblocked` leaves all a caller can know of IP. -/
theorem unblocked_reads {mem : Mem} {ip next : IpState} {view : IpHostView}
    (run : (Layer mem).unblocked ip = ok next)
    (reads : IpReads mem ip view) : IpReads mem next view := by
  cases Library.ok_inj ((IpEffect.ip_unblocked_effect mem ip).symm.trans run)
  exact reads

/-- `Host::add_route4` on IP's host: a route that is added is the last of the IPv4 routes and one more
is installed, the stored clock is not behind `now`, and the IPv6 hop last chosen is forgotten if its time has
come by `now`; a route that is refused leaves the reading. Nothing else a caller can know changes. -/
theorem add_route4_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {view : IpHostView}
    {route : routes.Route4} {added : Bool} {now : U64}
    (run : Host.add_route4 mem ip.host now route = ok (added, next))
    (reads : IpReads mem ip view) :
    IpReads mem { ip with host := next }
      (if added then
        { view with
          routes4 := view.routes4 ++ [route], routeCount := (view.routeCount.1 + 1, view.routeCount.2),
          stored := if Machines.callNow now > view.stored then Machines.callNow now else view.stored
          lastHop6 := if view.lastHop6.2 ≤ now then ((0#u128, 0#u128, none), core.num.U64.MAX) else view.lastHop6 }
      else view) := by
  unfold IpReads at reads ⊢
  obtain ⟨places, back, law⟩ := laws.lawR4.fields_at ip.host.routes4
  obtain ⟨slice, readRoutes, sameRoutes⟩ := reads.routes4
  obtain rfl := Library.ok_inj (law.ref_eq.symm.trans readRoutes)
  unfold Host.add_route4 at run
  rw [law.mut_eq, bind_ok] at run
  change (if (decide (ip.host.routes4_len >= Slice.len places) ||
      decide (ip.host.routes4_len >= ip.host.route_limits.1)) = true then _ else _) = _ at run
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact { reads with
      redirect4 := reads.redirect4
      router4 := reads.router4
      routes4 := ⟨places, law.back_ref places rfl, sameRoutes⟩ }
  · rename_i room
    have fits : ip.host.routes4_len.val < places.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
      have := room.1
      scalar_tac
    obtain ⟨written, write, isWritten⟩ := ok_of_spec (Slice.update_spec places ip.host.routes4_len route fits)
    have counted : ip.host.routes4_len + 1#usize ⦃ n => n.val = ip.host.routes4_len.val + 1 ⦄ := by
      step as ⟨n, isN⟩; omega
    obtain ⟨count, add, isCount⟩ := ok_of_spec counted
    rw [write, bind_ok, add, bind_ok] at run
    dsimp only at run
    rw [set_now_route_cache_eq, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    have sameLength : written.length = places.length := by rw [isWritten]; simp [Slice.set, Slice.length]
    have value : written.val = places.val.set ip.host.routes4_len.val route := by
      simp only [isWritten, Slice.set, Slice.setAtNat, Slice.from_val]
    exact {
      config := reads.config
      stored := by simp only [reads.stored, ↓reduceIte]
      redirect4 := reads.redirect4
      router4 := reads.router4
      addresses4 := reads.addresses4
      addresses6 := reads.addresses6
      routes4 := ⟨written, law.back_ref written sameLength, by
        rw [isCount, value, sameRoutes]
        exact (IpLayerSix.take_set_succ places.val ip.host.routes4_len.val route fits).symm⟩
      routes6 := reads.routes6
      default4 := reads.default4
      default6 := reads.default6
      routeCount := by rw [reads.routeCount, isCount]; rfl
      routeRoom := reads.routeRoom
      addressRoom := reads.addressRoom
      configured6 := reads.configured6
      groups4 := reads.groups4
      groups6 := reads.groups6
      groupCount := reads.groupCount
      errors4 := reads.errors4
      acquiring4 := reads.acquiring4
      lastHop6 := by simp only [reads.lastHop6, ↓reduceIte]; split <;> rfl }

/-- `Host::add_route6` on IP's host: a route that is added is the last of the IPv6 routes and one more
is installed, the stored clock is not behind `now`, and the IPv6 hop last chosen is forgotten; a route that is
refused leaves the reading. Nothing else a caller can know changes. -/
theorem add_route6_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {view : IpHostView}
    {route : routes.Route6} {added : Bool} {now : U64}
    (run : Host.add_route6 mem ip.host now route = ok (added, next))
    (reads : IpReads mem ip view) :
    IpReads mem { ip with host := next }
      (if added then
        { view with
          routes6 := view.routes6 ++ [route], routeCount := (view.routeCount.1, view.routeCount.2 + 1),
          stored := if Machines.callNow now > view.stored then Machines.callNow now else view.stored
          lastHop6 := ((0#u128, 0#u128, none), core.num.U64.MAX) }
      else view) := by
  unfold IpReads at reads ⊢
  obtain ⟨places, back, law⟩ := laws.lawR6.fields_at ip.host.routes6
  obtain ⟨slice, readRoutes, sameRoutes⟩ := reads.routes6
  obtain rfl := Library.ok_inj (law.ref_eq.symm.trans readRoutes)
  unfold Host.add_route6 at run
  rw [law.mut_eq, bind_ok] at run
  change (if (decide (ip.host.routes6_len >= Slice.len places) ||
      decide (ip.host.routes6_len >= ip.host.route_limits.2)) = true then _ else _) = _ at run
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact { reads with
      redirect4 := reads.redirect4
      router4 := reads.router4
      routes6 := ⟨places, law.back_ref places rfl, sameRoutes⟩ }
  · rename_i room
    have fits : ip.host.routes6_len.val < places.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
      have := room.1
      scalar_tac
    obtain ⟨written, write, isWritten⟩ := ok_of_spec (Slice.update_spec places ip.host.routes6_len route fits)
    have counted : ip.host.routes6_len + 1#usize ⦃ n => n.val = ip.host.routes6_len.val + 1 ⦄ := by
      step as ⟨n, isN⟩; omega
    obtain ⟨count, add, isCount⟩ := ok_of_spec counted
    rw [write, bind_ok, add, bind_ok] at run
    dsimp only at run
    rw [set_now_route_cache_eq, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    have sameLength : written.length = places.length := by rw [isWritten]; simp [Slice.set, Slice.length]
    have value : written.val = places.val.set ip.host.routes6_len.val route := by
      simp only [isWritten, Slice.set, Slice.setAtNat, Slice.from_val]
    exact {
      config := reads.config
      stored := by simp only [reads.stored, ↓reduceIte]
      redirect4 := reads.redirect4
      router4 := reads.router4
      addresses4 := reads.addresses4
      addresses6 := reads.addresses6
      routes6 := ⟨written, law.back_ref written sameLength, by
        rw [isCount, value, sameRoutes]
        exact (IpLayerSix.take_set_succ places.val ip.host.routes6_len.val route fits).symm⟩
      routes4 := reads.routes4
      default4 := reads.default4
      default6 := reads.default6
      routeCount := by rw [reads.routeCount, isCount]; rfl
      routeRoom := reads.routeRoom
      addressRoom := reads.addressRoom
      configured6 := reads.configured6
      groups4 := reads.groups4
      groups6 := reads.groups6
      groupCount := reads.groupCount
      errors4 := reads.errors4
      acquiring4 := reads.acquiring4
      lastHop6 := by simp only [ite_self, ↓reduceIte] }

/-! ## The calls that keep all a configuration and the setters decide, and the IPv4 error rate limit -/

theorem set_now_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {now : U64}
    (run : Host.set_now mem ip.host now = ok next) : Keeps IpHostView.Fitted mem ip { ip with host := next } :=
  keeps_fitted laws (IpEffect.set_now_fit run)

theorem path_mtu_clock_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {now : U64}
    (run : Host.path_mtu_clock mem ip.host now = ok next) : Keeps IpHostView.Fitted mem ip { ip with host := next } :=
  keeps_fitted laws (IpEffect.path_mtu_clock_fit run)

theorem link_parameters_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState}
    {parameters : fictionet_interface_packets.LinkParameters}
    (run : Host.link_parameters mem ip.host parameters = ok next) :
    Keeps IpHostView.Fitted mem ip { ip with host := next } :=
  keeps_fitted laws (IpEffect.link_parameters_fit run)

theorem revalidate_owed_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {now : U64}
    {family : reasm.Version} (run : Host.revalidate_owed mem ip.host now family = ok next) :
    Keeps IpHostView.Fitted mem ip { ip with host := next } :=
  keeps_fitted laws (IpEffect.revalidate_owed_fit run)

theorem apply6_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    (run : Ip.apply6 mem ip now = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_rate laws (IpEffect.apply6_fit run)

theorem arrive_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now below = ok (taken, next)) : Keeps IpHostView.Fitted mem ip next :=
  keeps_rate laws (IpEffect.arrive_fit laws run)

theorem expire_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    (run : Ip.expire mem ip now = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.expire_fit run)

theorem lower_progress_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState}
    (run : (Layer mem).lower_progress ip = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.lower_progress_fit (mem := mem) run)

theorem deferred_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    (run : (Layer mem).deferred ip now = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.deferred_fit (mem := mem) run)

theorem deferred_for_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64} {retry : layer.Retry}
    (run : (Layer mem).deferred_for ip now retry = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.deferred_for_fit (mem := mem) run)

theorem set_acquiring4_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {enabled : Bool}
    (run : Ip.set_acquiring4 mem ip enabled = ok next) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.set_acquiring4_fit run)

theorem emit_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64} {out out' : Slice U8}
    (run : (Layer mem).emit ip now out = ok (next, out')) : Keeps IpHostView.Fitted mem ip next := fun view reads =>
  keeps_fitted (ip := { ip with host := { ip.host with reports := next.host.reports } }) laws
    (IpEffect.emit_fit (mem := mem) run) view { reads with }

theorem unsent_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : (Layer mem).unsent ip now why = ok next) :
    Keeps IpHostView.Fitted mem ip next := fun view reads =>
  keeps_fitted (ip := { ip with host := { ip.host with reports := next.host.reports } }) laws
    (IpEffect.unsent_fit (mem := mem) (now := now) (why := why) run) view { reads with }

theorem want_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : (Layer mem).want ip now send = ok next) :
    Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.want_fit (mem := mem) run)

theorem prepare_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : (Layer mem).prepare ip now = ok (header, next)) : Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.prepare_fit (mem := mem) run)

theorem path_too_big_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {told : fictionet_interface_datagrams.TooBig} (run : Ip.path_too_big mem ip now told = ok next) :
    Keeps IpHostView.Fitted mem ip next :=
  keeps_fitted laws (IpEffect.path_too_big_fit run)

/-! ## A refused datagram can count in the IPv4 error rate limit -/

theorem refused_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64} {why}
    (run : (Takes mem).refused ip now why = ok next) : Keeps IpHostView.Settled mem ip next :=
  keeps_settled laws (IpEffect.refused_settled (mem := mem) run)

theorem release_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {refused : Option (Option Refused)}
    (run : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release ip now refused = ok next) :
    Keeps IpHostView.Settled mem ip next :=
  keeps_settled laws (IpEffect.release_settled (mem := mem) run)

/-- So can a call for a packet that stays inside. -/
theorem local_reads {mem : Mem} (laws : MemLaws mem) {ip : IpState} {next : HostState} {now : U64}
    (call : LocalCall mem now ip.host next) {reasm} : Keeps IpHostView.Settled mem ip { ip with host := next, reasm } :=
  keeps_settled laws call.kept.settled

/-! ## A wrap -/

/-- What a wrap at `now` of `send` keeps of the reading, and where it leaves the clock: the later of the
stored clock and the call's time. The IPv6 next hop last chosen stays under an IPv4 source. -/
structure Wrapped (now : U64) (send : fictionet_interface_datagrams.IpSend U32 Unit) (view after : IpHostView) :
    Prop where
  fitted : view.Fitted after
  acquiring4 : after.acquiring4 = view.acquiring4
  clock : after.stored.val = max view.stored.val (Machines.callNow now).val
  lastHop6 : ∀ source, send.source = .V4 source → after.lastHop6 = view.lastHop6

theorem wrap_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : (Layer mem).wrap ip now send out = ok (next, out')) : Keeps (Wrapped now send) mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  refine ⟨after, read, (IpEffect.HostReads.fitted reads read (IpEffect.wrap_fit (mem := mem) run).settled
    (IpEffect.wrap_fit (mem := mem) run).limit4), ?_, ?_, ?_⟩
  all_goals obtain ⟨clock, _, _, _, _, _, later, last6, rfl⟩ := IpEffect.wrap_writes (mem := mem) run
  · rw [read.acquiring4, reads.acquiring4]
  · rw [read.stored, reads.stored]; exact later
  · intro source v4
    rw [read.lastHop6, reads.lastHop6, (last6 source v4).1, (last6 source v4).2]

end IpLayerTop
