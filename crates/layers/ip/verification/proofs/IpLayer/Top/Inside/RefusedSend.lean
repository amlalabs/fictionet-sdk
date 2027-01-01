import IpLayer.Top.Inside.Itself
import IpLayer.Top.Inside.Limit
import IpLayer.Top.Inside.Send4
import IpLayer.Top.Inside.Send6
import IpLayer.Top.NotOwnSource6

/-! # The event of a datagram that is refused inside

`inHost_refused4` and `inHost_refused6`: a datagram to one of the host's own addresses that the rules do not let it send, for its
addresses or for its length, is the event `.inHost` of the log, and the state stays. It always has a first hop, its destination.
`RoutedAt.unbuilt_inside4` and `6`: the rules let the host send itself nothing from an address that is not its own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState} {now : U64} {req : SendRequest} {why : StackBoundary.SendRefusal}
  {taken : TakenAddress}

/-- Why the host `cfg`, which receives datagrams of `most` octets, refuses the IPv4 datagram `send` inside: it may not be sent, or
it may be but for its length. -/
def RefusedInside4 (cfg : HostConfig) (most : Nat) (why : StackBoundary.SendRefusal) (send : Send) : Prop :=
  let Built (send : Send) dg := Ipv4Built cfg 0 send dg
  why = .arguments ∧ (¬ ∃ dg, Built send dg) ∨
  why = .tooLarge ∧ (¬ ∃ dg, Built send dg ∧ dg.header.totalLength.toNat ≤ most) ∧
    ((∃ dg, Built send dg) ∨ 20 + send.options.length + send.payload.length > 65535 ∧ ∃ dg, Built { send with payload := [] } dg)

/-- The same for the IPv6 packet `send`. -/
def RefusedInside6 (cfg : HostConfig) (most : Nat) (why : StackBoundary.SendRefusal) (send : Send) : Prop :=
  why = .arguments ∧ (¬ ∃ f, Ipv6Built cfg send f) ∨
  why = .tooLarge ∧ (((∃ f, Ipv6Built cfg send f) ∧ ∀ f, Ipv6Built cfg send f → most < f.bytes.length) ∨
    send.payload.length > 65535 ∧ ∃ f, Ipv6Built cfg { send with payload := [] } f)

/-- **An IPv4 datagram to an address of the host itself that the rules refuse is refused inside.** -/
theorem inHost_refused4 (aged : st.q.aged ≤ now.val) (takes : st.Taking c₀ now taken none)
    (self : st.ToSelf c₀ now.val req.destination)
    (refused : ∀ payload, payload.length = req.length →
      RefusedInside4 (hostConfigTaking (st.hostConfig c₀) taken) (receives4 (st.hostConfig c₀) st.q) why (req.send payload)) :
    IpNativeRoutedStep c₀ st (.inHost now.val (.send4Refused now.val 0 req why) taken) st := by
  refine ⟨aged, nofun, ⟨now, rfl, takes⟩, ⟨req.destination, self, .inl rfl⟩, st.q.withoutSizes, _, [], ⟨rfl, rfl⟩,
    ⟨{ st.q.withoutSizes with sent4 := [] },
      StepSend4RefusedFacts.step (ch := ipChoices) ⟨fun payload length => ?_, uniqueEach_nil, rfl⟩, rfl⟩,
    fun _ => rfl, by simp only [List.append_nil]; rfl⟩
  rcases refused payload length with ⟨rfl, unbuilt⟩ | ⟨rfl, long, built⟩
  · exact ⟨⟨rfl, fun ⟨_, dg, _, may, _⟩ => unbuilt ⟨dg, may.1⟩⟩, .inl ⟨rfl, unbuilt⟩⟩
  · refine ⟨⟨rfl, fun ⟨_, dg, _, may, fits⟩ => long ⟨dg, may.1,
      fits.trans (sendLimit4_withoutSizes (cfg := sizesInside _ _ _) may.1.1 rfl).1⟩⟩, .inr (.inr ⟨rfl, built, _, .onLink ?_⟩)⟩
    rcases built with ⟨_, built⟩ | ⟨-, _, built⟩
    all_goals
      rw [show (sendKey (req.send payload)).ipv6 = false from built.1]
      have near := direct4_inside built
      exact near

/-- **An IPv6 packet to an address of the host itself that the rules refuse is refused inside.** -/
theorem inHost_refused6 (aged : st.q.aged ≤ now.val) (takes : st.Taking c₀ now taken none)
    (self : st.ToSelf c₀ now.val req.destination)
    (six : req.ipv6 = true) (refused : req.optionLength ≠ 0 ∧ why = .arguments ∨ ∀ payload, payload.length = req.length →
      RefusedInside6 (hostConfigTaking (st.hostConfig c₀) taken) (receives6 (st.hostConfig c₀) st.q) why (req.send payload)) :
    IpNativeRoutedStep c₀ st (.inHost now.val (.send6Refused req why) taken) st := by
  refine ⟨aged, nofun, ⟨now, rfl, takes⟩, ⟨req.destination, self, .inl rfl⟩, _, _, [], ⟨rfl, rfl⟩,
    .of_taken (StepSend6RefusedFacts.step (ch := ipChoices) ⟨refused.imp (.intro six) fun refused payload length => ?_, rfl⟩), fun _ => rfl, by rw [List.append_nil]; rfl⟩
  rcases refused payload length with ⟨rfl, unbuilt⟩ | ⟨rfl, built⟩
  · exact ⟨six, nofun, .inr ⟨rfl, .inl ⟨rfl, unbuilt⟩⟩, fun _ _ => .inr (.inl ⟨rfl, rfl⟩), fun _ _ _ no => by cases no⟩
  · refine ⟨six, nofun, .inr ⟨rfl, .inr (.inr (.inl ⟨rfl, built.imp_left (.imp_right fun long f made => ?_), _, .onLink ?_⟩))⟩,
      fun _ _ => .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), fun _ _ _ no => by cases no⟩
    · exact (min_le_left _ _).trans_lt (long f made)
    simp [sendKey, show (req.send payload).ipv6 = true from six, direct, direct6, onLinkTo6]
    exact .inr (.inl (.inl rfl))

section Unbuilt

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Hosted}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {t : Nat}

/-- An IPv4 datagram of the host to itself has an address of the host as its source. -/
theorem RoutedAt.unbuilt_inside4 (at_ : RoutedAt mem c₀ h s st) {da : Std.Array U8 4#usize} (destination : rq.destination = .V4 da)
    (self : st.ToSelf c₀ t (RfcFormIpReading.ipAddrOf rq.destination))
        (foreign : ¬ st.ToSelf c₀ t (RfcFormIpReading.ipAddrOf rq.source))
    (payload : List UInt8) (floorHeld : Bool) :
    ¬ ∃ dg, Ipv4Built (st.hostConfig c₀) 0 (IpLayerSend.sendOf rq payload) dg floorHeld := by
  rintro ⟨dg, built⟩
  have fields := built.fields
  rcases fields.may_send.2.1 with ⟨own, -⟩ | ⟨-, -, all, -⟩
  · have own : (st.hostConfig c₀).local4 (natBytes 4 dg.header.src.toNat) = true := own
    rw [fields.src_eq, natBytes_addr4 _ fields.source_len] at own
    exact foreign (.inl own)
  · have single := at_.self_single4 (d := core.num.U32.from_be_bytes da) (by
      rw [u32_from_be_bytes_wire]; rwa [destination] at self)
    have to_ : dg.header.dst = (core.num.U32.from_be_bytes da).bv := by
      rw [fields.dst_eq, ← addr4_natBytes, u32_from_be_bytes_wire]
      simp [IpLayerSend.sendOf, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    have all : dg.header.dst.toNat = 2 ^ 32 - 1 := all
    rw [to_] at all
    change (core.num.U32.from_be_bytes da).val = _ at all
    omega

/-- An initializing host sends from `::` to a group. -/
private theorem group_of_starting {send : Send} (starting : Initialization6Send send = true) : multicast6 send.destination =
    true := by
  simp only [Initialization6Send, solicitedNode6, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at starting
  rcases starting.2 with ⟨-, first⟩ | all
  · cases to_ : send.destination with
    | nil => rw [to_] at first; cases first
    | cons b rest =>
      rw [to_] at first
      obtain ⟨rfl, -⟩ := List.cons.inj first
      rfl
  · rw [all]; rfl

/-- An IPv6 packet of the host to itself has an address of the host as its source. -/
theorem RoutedAt.unbuilt_inside6 (at_ : RoutedAt mem c₀ h s st) {da : Std.Array U8 16#usize} (destination : rq.destination = .V6 da)
    (self : st.ToSelf c₀ t (RfcFormIpReading.ipAddrOf rq.destination))
        (foreign : ¬ st.ToSelf c₀ t (RfcFormIpReading.ipAddrOf rq.source))
    (payload : List UInt8) : ¬ ∃ f, Ipv6Built (st.hostConfig c₀) (IpLayerSend.sendOf rq payload) f := by
  rintro ⟨f, built⟩
  obtain ⟨_, _, fields⟩ := built.fields
  have single := at_.self_single6 (d := core.num.U128.from_be_bytes da) (by
    rw [u128_from_be_bytes_wire]; rwa [destination] at self)
  have named : unspecified6 (IpLayerSend.sendOf rq payload).source = false := by
    refine Bool.eq_false_iff.mpr fun zero => ?_
    have group := group_of_starting (fields.unspecified_initializing zero)
    rw [u128_from_be_bytes_wire] at single
    simp [IpLayerSend.sendOf, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire,
        single] at group
  cases source : rq.source with
  | V4 _ =>
    have length : (RfcFormIpReading.ipAddrOf rq.source).length = 16 := fields.source_len
    simp [source, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] at length
  | V6 sa =>
    refine not_built6_of_not_held source (fun zero => ?_) (Bool.eq_false_iff.mpr fun held => foreign (.inr (.inl ?_))) payload
      ⟨f, at_.host ▸ built⟩
    · have none_ : unspecified6 (wire sa.val) = true := by rw [← u128_from_be_bytes_wire, zero]; decide
      simp [IpLayerSend.sendOf, RfcFormIpReading.ipSendOf, source, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire,
          none_] at named
    · rw [at_.host, hostOf_own6, source]
      obtain ⟨e, inside, is⟩ := List.any_eq_true.mp held
      refine List.any_eq_true.mpr ⟨e, inside, ?_⟩
      rw [eq_of_beq is, u128_from_be_bytes_wire]
      exact beq_self_eq_true _

end Unbuilt

#print axioms RoutedAt.unbuilt_inside4
#print axioms RoutedAt.unbuilt_inside6
#print axioms inHost_refused4
#print axioms inHost_refused6

end IpLayerTop
