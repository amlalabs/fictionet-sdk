import IpLayer.Top.Inside.Arrive
import IpLayer.Top.Inside.OnlyErrors
import IpLayer.Top.Inside.Hop6
import IpLayer.Top.Inside.Refused4
import IpLayer.Top.Routed.Refused6
import FictionetLayerIp.Groups.Host_refused_local

/-! # The layer above hands back what the host sent to itself

`Host::refused_local` answers a datagram that arrived inside the host, for a protocol or a port the host does not have.
The error owed for it is for the host itself. Before it the messages go that make room for the error (`RefusedInside`). -/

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

/-- What the transport lacks. -/
def handBackOf : Refused → HandBack
  | .Protocol => .noTransport
  | .Port => .noPort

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

/-- **An IPv4 datagram that the host sent to itself is handed back.** -/
theorem RoutedAt.refused_inside4 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (names : refusal_of why = ok (some (d, which))) {p : List UInt8}
    (handed : HandedInside c₀ h st (callNow now) d (.input (.ipv4 p .unicast))) :
    let taken := takenInside4 h.addresses4 (wireDestination4 (wire d.packet.val))
    ∃ host owe left drops, Host.refused_local mem s.host now why = ok host ∧
      RefusedInside mem c₀ h s st (callNow now)
        (.handBack4 (callNow now).val (wire d.packet.val) .unicast (handBackOf which) owe) taken host left drops
        { st with q := { st.q with owed := left ++ owe } } ∧ (∀ f ∈ owe, taken.OnlySelf4 f.bytes) ∧
      RefusedMessage4 (insideHost (hostConfigTaking h.host taken)) h.routes4 h.routes6 { st.q with owed := left } (callNow now).val
        (wire d.packet.val) .unicast true s.host.limit4 host.limit4 owe ∧
      (PlainUdp (wire d.packet.val) → ∀ f ∈ owe, SelfError c₀ st (callNow now).val f) := by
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
  obtain ⟨host, owe, left, drops, refused⟩ := at1.inv.refused_local4 rfl which (wireDestination4_val _) own
  have message := refused.message fun h' read _ hop => by
    rw [first_hop_inside4 (by rw [at_.host] at named; rw [to_]; exact named),
      show source4 (wire d.packet.val) = natBytes 4 _ from slice4_word (by omega) read.source_eq]
    simp [errorHop4]
  refine ⟨host, owe, left, drops, ?_, {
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
    fun f inside => ?_, message, fun whole f inside => ?_⟩
  · rw [refused_local_run names (by omega) tick.run, ite_eq_right (by omega), alone]
    exact refused.run
  · rw [show ({ st with q := { st.q with owed := left } } : IpEvolvedState).hostConfig c₀ = h.host from at_.host]
    exact ⟨by cases which <;> exact refused.back, rfl⟩
  · unfold takenInside4 TakenAddress.OnlySelf4 TakenAddress.names4
    rw [(message.from_ f inside).1, to_]
    split <;> simp
  · obtain ⟨formed, version, -⟩ := id handed.well_formed
    obtain ⟨plain, udp⟩ | plain := whole
    swap
    · have := plain.formed.2.1; omega
    refine ⟨?_, ?_⟩
    · rw [frameKey4 (message.routed f inside).1]
      show st.ToSelf c₀ _ (source4 f.bytes)
      exact (message.from_ f inside).1 ▸ self
    · obtain ⟨_, out, quoted, carries⟩ := refused.carries (by simp [v4HeaderLen, v4Ihl, plain.first]) f inside
      have same := datagram4_header_eq _ handed.well_formed
      exact udp ▸ same.protocol ▸ carries.about quoted same.well_formed (by rw [same.protocol, udp]; decide)

/-- **An IPv6 datagram that the host sent to itself is handed back.** -/
theorem RoutedAt.refused_inside6 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (names : refusal_of why = ok (some (d, which))) {p : List UInt8}
    (handed : HandedInside c₀ h st (callNow now) d (.input (.ipv6 p false))) :
    ∃ host owe errors6 left drops, Host.refused_local mem s.host now why = ok host ∧
      RefusedInside mem c₀ h s st (callNow now)
        (.handBack6 (callNow now).val (wire d.packet.val) .unicast (handBackOf which) owe)
        (st.takenFor6 c₀ (callNow now) (wire d.packet.val)) host left drops
        { st with q := { st.q with owed := left ++ owe.toList, errors6 } } ∧
      (∀ f ∈ owe.toList, byteAt f.bytes 0 / 16 = 6 ∧ OrderedFirstHopWithStatic
        (hostConfigTaking h.host (st.takenFor6 c₀ (callNow now) (wire d.packet.val))) h.routes4 h.routes6 st.q.paths
        (callNow now).val (key6 f.bytes) f.nextHop) ∧
      (owe = none → QuietError6 (insideHost h.host) h.routes4 h.routes6 { st.q with owed := left } (callNow now).val
        (wire d.packet.val) false) ∧
      host.limit4 = s.host.limit4 ∧
      (PlainUdp (wire d.packet.val) → ∀ f ∈ owe.toList, SelfError c₀ st (callNow now).val f) := by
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
  obtain ⟨host, owe, q, drops, back⟩ := v6_refused_routed at1.inv rfl d.link d.packet which takenFor6_unicast accepted
  obtain ⟨_, prefix_⟩ := back.prefix_
  obtain ⟨left, rfl⟩ : ∃ left, q = { st.q with owed := left } := ⟨_, prefix_.state⟩
  have settled := at1.with_host (prefix_.routed_inv at1.inv) rfl
  have owing := back.owing prefix_
  have wrote := kept_of_owed (v6_refused_owed (clock := by rw [callNow_val]; exact Nat.min_le_left _ _) ..) back.run
  have after := owing.at_ (by exact wrote) settled rfl
  refine ⟨host, owe, st.q.errors6 ++ (owe.map fun _ => (callNow now).val).toList, left, drops, ?_, {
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
    fun f inside => ?_, fun none_ => ?_, back.core.limit4, fun whole f inside => ?_⟩
  · rw [refused_local_run names (by rw [wire_length] at long; exact Nat.lt_of_lt_of_le (by decide) long) tick.run,
      ite_eq_left version]
    exact back.run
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
  · obtain rfl : owe = some f := by simpa using inside
    obtain ⟨plain, -⟩ | plain := whole
    · have := plain.formed.2.1; omega
    refine ⟨?_, back.answer.about plain (by decide) (back.next f rfl)⟩
    obtain ⟨-, -, _, goes⟩ := back.sent f rfl
    rw [frameKey6 goes.length_ge goes.version]
    show st.ToSelf c₀ _ (source6 f.bytes)
    obtain same | held := back.answer.source
    · exact same ▸ self
    · simp only [hostConfigTaking, Bool.or_eq_true] at held
      refine held.elim (fun held => .inr (.inl (at_.host ▸ held))) fun named => ?_
      have same : source6 f.bytes = destination6 (wire d.packet.val) := by
        unfold IpEvolvedState.takenFor6 at named
        dsimp only at named
        split at named
        · rw [eq_of_beq (show (source6 f.bytes == natBytes 16 (addr6 (destination6 (wire d.packet.val))).toNat) = true from named),
            show destination6 (wire d.packet.val) = _ from isTo, addr6, beNat_natBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 256 ^ 16) (u128_lt to_), Nat.mod_eq_of_lt (u128_lt to_)]
        · cases named
      exact same ▸ self

end IpLayerTop
