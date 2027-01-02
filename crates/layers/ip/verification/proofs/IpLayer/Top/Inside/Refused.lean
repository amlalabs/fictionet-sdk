import IpLayer.Top.Inside.Arrive
import IpLayer.Top.Inside.Hop6
import IpLayer.Top.Inside.Refused4
import IpLayer.Top.Routed.Refused6
import FictionetLayerIp.Groups.Host_refused_local

/-! # The layer above hands back what the host sent to itself

`Host::refused_local` answers a datagram that arrived inside the host, for a protocol or a port the host does not have.
The error owed for it is for the host itself, or lost when the memory refuses its octets (`RoutedAt.lost_inside`). Before it the
messages go that make room for the error (`RefusedInside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerV4 IpLayerV6 IpLayerSend IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {why : fictionet_core.layer.PairRefusal
    (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8)))}
  {d : fictionet_interface_datagrams.Datagram (Slice U8)} {which : Refused}

/-- The call at `now` left `host`. Of the messages owed the first ones, `drops`, went to make room, each too long for its path
and with the rest of its datagram, and `left` stay. None goes when the queue has a place free or its first message fits. Then
comes one event inside the host, which leaves the rules in `st'`. -/
structure RefusedInside (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (now : U64) (ev : Whole.Ev) (taken : TakenAddress)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left drops : List StackBoundary.Frame) (st' : IpEvolvedState) : Prop where
  at_ : RoutedAt mem c₀ h { s with host } st'
  redirect : redirOf host = redirOf s.host
  clock : host.now = now
  before : ReasonedRun c₀ st (hostIds s.host) (drops.map fun f => .evolved (.normal (.outTooBig now.val f)))
    { st with q := { st.q with owed := left } } (hostIds s.host)
  went : WholeDrops (outgrown (st.q.cfg6 h.host) st.q.paths ·) st.q.owed drops left
  none_ : RoomOrFits mem { s.host with now } st.q.owed → drops = []
  /-- What is owed then has a place in the ring, or no error came. -/
  free : st'.q.owed = left ∨ st'.q.messages ≤ st'.q.ring
  step : IpNativeRoutedStep c₀ { st with q := { st.q with owed := left } } (.inHost now.val ev taken) st'
  ids : RoutedIds c₀ { st with q := { st.q with owed := left } } (hostIds s.host) (.inHost now.val ev taken) st' (hostIds host)

/-- All that was owed stays when nothing had to go. -/
theorem RefusedInside.stays {ev : Whole.Ev} {taken : TakenAddress} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {left drops : List StackBoundary.Frame} {st' : IpEvolvedState}
    (inside : RefusedInside mem c₀ h s st now ev taken host left drops st')
    (fits : RoomOrFits mem { s.host with now } st.q.owed) : left = st.q.owed :=
  (inside.none_ fits ▸ inside.went).owed_of_nil.symm

private theorem refused_local_run {host ticked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : U64}
    (names : refusal_of why = ok (some (d, which))) (some_ : 0 < d.packet.length)
    (tick : Host.tick mem host now = ok (at_, ticked)) :
    Host.refused_local mem host now why =
      if byteAt (wire d.packet.val) 0 / 16 = 6 then v6.refused mem ticked at_ d.link d.packet which
      else v4.refused mem ticked at_ d.link true d.packet which := by
  obtain ⟨first, version, read⟩ := ip_refused_version d.packet some_
  have six : version = 6#u8 ↔ byteAt (wire d.packet.val) 0 / 16 = 6 := by
    rw [← read.ver_val]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (show _ = (6#u8).val from e)⟩
  unfold Host.refused_local
  simp only [names, tick, read.not_empty, read.first_eq, read.shift_eq, six, bind_ok, Bool.false_eq_true, ↓reduceIte,
    Std.uncurry_apply_pair]

/-- The first hop inside the host is the destination itself. -/
private theorem first_hop_inside4 {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths : HostPaths} {t : Nat} {source destination hop : List UInt8} (own : cfg.local4 source = true) :
    OrderedFirstHopWithStatic (insideHost cfg) r4 r6 paths t ⟨false, source, destination, 0⟩ hop ↔ hop = destination := by
  have here : direct (insideHost cfg) false source destination = true := by
    simp [direct, direct4, connected4, sameNet4, insideHost, own]
  refine ⟨fun first => ?_, fun same => by subst same; exact .onLink here⟩
  cases first with
  | onLink => rfl
  | cached _ remote | static4 _ _ remote | byDefault _ remote => cases here.symm.trans remote
  | static6 _ six => cases six

/-- The memory refused by `no` the octets of the error about the datagram `p` to an address of the host. -/
private theorem RoutedAt.lost_inside (at_ : RoutedAt mem c₀ h s st) (at1 : RoutedAt mem c₀ h { s with host := { s.host with now } } st)
    (forward : s.host.now.val ≤ now.val) {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {no : Machines.Storage.Refusal}
    {left drops : List StackBoundary.Frame} {p : List UInt8}
    (room : RoomMade h.host now.val h.config.path_mtu_expiry_ms.2 st.q drops left False)
    (none_ : RoomOrFits mem { s.host with now } st.q.owed → drops = [])
    (asks : ({ st.q with owed := left } : Whole.State).Asks (longestError p) ∧ ({ st.q with owed := left } : Whole.State).MayAsk
      (({ st.q with owed := left } : Whole.State).kept + longestError p) no)
    (inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 { s with host }
      { st.q with owed := left, refused := st.q.refused ++ [no] })
    (kept : host = { s.host with now, icmp := host.icmp }) {lacks : HandBack}
    {taken : TakenAddress} {address : List UInt8} (takes : st.Taking c₀ now taken none) (self : st.ToSelf c₀ now.val address)
    (came : cameTo (.refused (.handedBack now.val p .unicast lacks) no) = some address)
    (own : (hostConfigTaking (st.hostConfig c₀) taken).local4 address = true ∨
      (hostConfigTaking (st.hostConfig c₀) taken).own6 address = true) :
    RefusedInside mem c₀ h s st now (.refused (.handedBack now.val p .unicast lacks) no) taken host left drops
      { st with q := { st.q with owed := left, refused := st.q.refused ++ [no] } } where
  at_ := { at1 with inv, entries4 := by rw [kept]; exact at1.entries4 }
  redirect := by rw [kept]; rfl
  clock := by rw [kept]
  before := at_.drops_run (room.run _) _
  went := room.went
  none_
  free := .inl rfl
  step := inHost_step (st := { st with q := { st.q with owed := left } }) at1.inv.agedLe (fun _ same => (Option.some.inj same).symm)
    ⟨takes.v4, takes.v6, takes.source⟩ self came own ⟨asks.1, asks.2, rfl⟩
  ids := .silent rfl (by rw [kept]; exact hostIds_idle rfl forward)

/-- **An IPv4 datagram that the host sent to itself is handed back.** -/
theorem RoutedAt.refused_inside4 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (names : refusal_of why = ok (some (d, which))) {p : List UInt8}
    (handed : HandedInside c₀ h st (callNow now) d (.input (.ipv4 p .unicast))) :
    let taken := takenInside4 h.addresses4 (wireDestination4 (wire d.packet.val))
    ∃ host left drops, Host.refused_local mem s.host now why = ok host ∧
      ((∃ owe, RefusedInside mem c₀ h s st (callNow now)
          (.handBack4 (callNow now).val (wire d.packet.val) .unicast (handBackOf which) owe) taken host left drops
          { st with q := { st.q with owed := left ++ owe } } ∧ (∀ f ∈ owe, taken.OnlySelf4 f.bytes) ∧
        RefusedMessage4 (insideHost (hostConfigTaking h.host taken)) h.routes4 h.routes6 { st.q with owed := left } (callNow now).val
          (wire d.packet.val) .unicast true s.host.limit4 host.limit4 owe) ∨
      ∃ no, RefusedInside mem c₀ h s st (callNow now)
          (.refused (.handedBack (callNow now).val (wire d.packet.val) .unicast (handBackOf which)) no) taken host left drops
          { st with q := { st.q with owed := left, refused := st.q.refused ++ [no] } } ∧ host.limit4 = s.host.limit4 ∧
        ¬ NoErrorBack4 (insideHost (hostConfigTaking h.host taken)) h.routes4 h.routes6 { st.q with owed := left } (callNow now).val
          (wire d.packet.val) .unicast true []) := by
  cases handed with
  | four alone packet handed self _ =>
  obtain ⟨long', four, -⟩ := handed.well_formed
  have long : 20 ≤ d.packet.length := by rwa [wire_length] at long'
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain ⟨at1, rfl, value⟩ := at_.ticked tick.run
  obtain rfl : eff = callNow now := UScalar.eq_of_val_eq (by omega)
  have to_ : destination4 (wire d.packet.val) = natBytes 4 (wireDestination4 (wire d.packet.val)).val :=
    slice4_word (by omega) (wireDestination4_val _)
  obtain ⟨own, takes, named⟩ := at1.own_inside4 (.inr rfl) (to_ ▸ self)
  have hops : HopsBack4 h.config h.addresses4 h.addresses6 h.routes4 h.routes6
      { s with host := { s.host with now := callNow now } } st.q
      (insideHost (hostConfigTaking h.host (takenInside4 h.addresses4 (wireDestination4 (wire d.packet.val))))) (callNow now) true
      d.packet := fun h' read _ hop => by
    rw [first_hop_inside4 (by rw [at_.host] at named; rw [to_]; exact named),
      show source4 (wire d.packet.val) = natBytes 4 _ from slice4_word (by omega) read.source_eq]
    simp [errorHop4]
  have called {host} (run : v4.refused mem { s.host with now := callNow now } (callNow now) .Unicast true d.packet which = ok host) :
      Host.refused_local mem s.host now why = ok host := by
    rw [refused_local_run names (by omega) tick.run, ite_eq_right (by omega), alone]
    exact run
  obtain ⟨host, owe, left, drops, refused⟩ | ⟨host, no, left, drops, refused⟩ :=
    at1.inv.refused_local4 rfl which (wireDestination4_val _) own
  swap
  · exact ⟨host, left, drops, called refused.run, .inr ⟨no,
      at_.lost_inside at1 forward refused.room refused.has_room refused.asks refused.inv refused.kept ⟨takes.v4, takes.v6, takes.source⟩ self
      (by simp only [cameTo]; rw [ite_eq_right (by omega)]) (.inl (to_ ▸ named)), by rw [refused.kept], refused.due hops⟩⟩
  have message := refused.message hops
  refine ⟨host, left, drops, called refused.run, .inl ⟨owe, {
    at_ := at1.with_host refused.inv (by rw [refused.kept]; rfl)
    redirect := by rw [refused.kept]; rfl
    clock := by rw [refused.kept]
    before := at_.drops_run (refused.room.run _) _
    went := refused.room.went
    none_ := refused.has_room
    free := IpLayerQueue.messages_sent (q := { st.q with owed := left }) ((List.length_filter_le _ _).trans message.one) refused.free
    step := inHost_step at1.inv.agedLe (fun _ same => (Option.some.inj same).symm) ⟨takes.v4, takes.v6, takes.source⟩ self rfl
        (.inl (to_ ▸ named)) ?_
    ids := (refused.ids.of_key at_.idKey).after (hostIds_idle rfl forward) },
    fun f inside => ?_, message⟩⟩
  · rw [show ({ st with q := { st.q with owed := left } } : IpEvolvedState).hostConfig c₀ = h.host from at_.host]
    exact ⟨refused.back, rfl⟩
  · unfold takenInside4 TakenAddress.OnlySelf4 TakenAddress.names4
    rw [(message.from_ f inside).1, to_]
    split <;> simp

/-- **An IPv6 datagram that the host sent to itself is handed back.** -/
theorem RoutedAt.refused_inside6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (names : refusal_of why = ok (some (d, which))) {p : List UInt8}
    (handed : HandedInside c₀ h st (callNow now) d (.input (.ipv6 p false))) :
    ∃ host left drops, Host.refused_local mem s.host now why = ok host ∧ host.limit4 = s.host.limit4 ∧
      ((∃ owe errors6, RefusedInside mem c₀ h s st (callNow now)
          (.handBack6 (callNow now).val (wire d.packet.val) .unicast (handBackOf which) owe)
          (st.takenFor6 c₀ (callNow now) (wire d.packet.val)) host left drops
          { st with q := { st.q with owed := left ++ owe.toList, errors6 } } ∧
        (∀ f ∈ owe.toList, byteAt f.bytes 0 / 16 = 6 ∧ OrderedFirstHopWithStatic
          (hostConfigTaking h.host (st.takenFor6 c₀ (callNow now) (wire d.packet.val))) h.routes4 h.routes6 st.q.paths
          (callNow now).val (key6 f.bytes) f.nextHop) ∧
        (owe = none → QuietError6 (insideHost h.host) h.routes4 h.routes6 { st.q with owed := left } (callNow now).val
          (wire d.packet.val) false)) ∨
      ∃ no, RefusedInside mem c₀ h s st (callNow now)
          (.refused (.handedBack (callNow now).val (wire d.packet.val) .unicast (handBackOf which)) no)
          (st.takenFor6 c₀ (callNow now) (wire d.packet.val)) host left drops
          { st with q := { st.q with owed := left, refused := st.q.refused ++ [no] } } ∧
        ¬ QuietError6 (insideHost h.host) h.routes4 h.routes6 { st.q with owed := left, errors6 := [] } (callNow now).val
          (wire d.packet.val) false) := by
  cases handed with
  | six alone _ accepted other self from_ =>
  obtain ⟨long, version, -⟩ := id accepted.1
  obtain ⟨eff, _, tick⟩ := host_tick_val mem s.host now
  obtain ⟨at1, rfl, value⟩ := at_.ticked tick.run
  obtain rfl : eff = callNow now := UScalar.eq_of_val_eq (by omega)
  have word (offset : Nat) (fits : offset + 16 ≤ (wire d.packet.val).length) : ∃ a : U128,
      slice (wire d.packet.val) offset 16 = natBytes 16 a.val := by
    refine ⟨⟨BitVec.ofNat 128 (beNat (wire d.packet.val) offset 16)⟩, ?_⟩
    rw [IpLayerWireFacts.slice_natBytes _ offset 16 fits]
    exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt (wire d.packet.val) offset 16)).symm
  obtain ⟨to_, isTo⟩ := word 24 (by omega)
  obtain ⟨own, takes⟩ := at1.own_inside6 isTo self
  have called {host} (run : v6.refused mem { s.host with now := callNow now } (callNow now) d.link d.packet which = ok host) :
      Host.refused_local mem s.host now why = ok host := by
    rw [refused_local_run names (by rw [wire_length] at long; exact Nat.lt_of_lt_of_le (by decide) long) tick.run,
      ite_eq_left version]
    exact run
  obtain ⟨host, ring, q, drops, ⟨owe, back⟩ | ⟨no, gone⟩⟩ :=
    v6_refused_routed at1.inv at1.entries6 rfl d.link d.packet which takenFor6_unicast accepted
  swap
  · obtain ⟨len, short, lost⟩ := gone.lost
    have due := gone.due
    have place := lost.place at1.inv
    have asks := lost.asks short
    have inv := lost.routed_inv at1.inv
    rw [lost.prefix_.state] at due place asks inv
    rw [alone] at due
    refine ⟨host, q.owed, drops, called gone.run, by rw [lost.same], .inr ⟨no, at_.lost_inside at1 forward (lost.prefix_.room_made at1.inv rfl)
      (lost.prefix_.none_went at1.inv rfl) asks inv (by rw [lost.same])
      ⟨takes.v4, takes.v6, takes.source⟩ self (by simp only [cameTo]; rw [ite_eq_left version]) (.inr own), fun quiet => ?_⟩⟩
    exact quiet.elim (fun none_ => due (none_.imp id (.imp id (.imp
      (absurd ⟨_, .onLink (by simp [direct, direct6, onLinkTo6, insideHost])⟩ ·) id)))) (Nat.not_le.mpr place)
  have prefix_ := back.prefix_
  obtain ⟨left, rfl⟩ : ∃ left, q = { st.q with owed := left } := ⟨_, prefix_.state⟩
  have settled := at1.with_host (prefix_.routed_inv at1.inv) rfl
  have owing := back.toOwing6
  have wrote := kept_of_owed (v6_refused_owed (clock := by rw [callNow_val]; exact Nat.min_le_left _ _) ..) back.run
  have after := owing.at_ (by exact wrote) settled rfl
  refine ⟨host, left, drops, called back.run, back.core.limit4, .inl ⟨owe, st.q.errors6 ++ (owe.map fun _ => (callNow now).val).toList, {
    at_ := after
    redirect := by exact (hostSameCore_redirOf back.core).trans rfl
    clock := back.core.now_eq
    before := at_.report_prefix prefix_
    went := prefix_.went
    none_ := prefix_.none_went at1.inv rfl
    free := IpLayerQueue.messages_sent (q := { st.q with owed := left }) (IpLayerQueue.ends_option owe)
      (owing.room.imp_left fun none_ => by rw [none_]; rfl)
    step := inHost_step at1.inv.agedLe (fun _ same => (Option.some.inj same).symm) ⟨takes.v4, takes.v6, takes.source⟩ self rfl
        (.inr own) ?_
    ids := (IdsOwe.undrawn (c := c₀) (owed := left) (owe := owe.toList)
      (hostIds_idle back.core.ident4 (congrArg _ back.core.now_eq).ge) fun f inside =>
        have ⟨_, _, _, goes⟩ := back.sent f (by simpa using inside)
        ite_eq_left (decide_eq_true ⟨goes.length_ge, goes.version⟩)).after (hostIds_idle rfl forward) },
    fun f inside => ?_, fun none_ => ?_⟩⟩
  · rw [show ({ st with q := { st.q with owed := left } } : IpEvolvedState).hostConfig c₀ = h.host from at_.host]
    have answer := handBack6From_inside.mpr back.answer
    rw [alone] at answer
    exact ⟨.inl (by cases which <;> exact answer), rfl⟩
  · obtain ⟨-, -, _, goes⟩ := back.sent f (by simpa using inside)
    have hop := owing.goes (taken := st.takenFor6 c₀ (callNow now) (wire d.packet.val)) settled f inside
    rw [ite_eq_left goes.version] at hop
    exact ⟨goes.version, hop⟩
  · have quiet := back.quiet none_ _ _ accepted other
    rw [alone] at quiet
    obtain ⟨source, isFrom⟩ := word 8 (by omega)
    exact quiet.imp (.imp id (.imp id (.imp
      (fun no => (no (by rw [show source6 (wire d.packet.val) = _ from isFrom] at from_ ⊢; exact at1.hop_to_self6 from_ _)).elim)
      id))) id

end IpLayerTop
