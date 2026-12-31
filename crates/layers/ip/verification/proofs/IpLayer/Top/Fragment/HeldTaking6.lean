import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Top.Admission.Taken6AsHeld

/-! # What `v6.held` reads of a packet put together, to an address held, joined or taken in -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c c' : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}

theorem recvIcmp6_withTaken6 {taken : TakenAddress} {p : List UInt8}
    (loopback : c'.loopback = c.loopback)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p)
    {out : FictionetSpec.Ip.Host.Upward} {hadFrag : Bool}
    (received : RecvIcmp6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6) p out hadFrag) :
    RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p out hadFrag := by
  cases out with
  | transport _ _ => exact received
  | error _ _ =>
    unfold RecvIcmp6 at received ⊢
    simp only [accepted6_withTaken6 (c' := c') accepted loopback, SpecDest, ↓reduceIte] at received ⊢
    exact received
  | none =>
    unfold RecvIcmp6 at received ⊢
    simp only [accepted6_withTaken6 (c' := c') accepted loopback] at received ⊢
    exact received

theorem answer6_up_withTaken6 {taken : TakenAddress} {q : Whole.State} {now : Nat} {st : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)} {p : List UInt8}
    {pos pr : Nat} {x : Icmp6Message}
    (answer : Answer6 (q.cfg6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6)) ipChoices now st sent6
      sent6Frag (room6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6) q) p pos (.toUpperLayer pr x)
          [] sent6Frag st true q.pmtu6Slots
            (heldSource := fun src => q.six.held.any (fun a => src == a.1))) :
    Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now st sent6
      sent6Frag (room6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) q) p pos (.toUpperLayer pr x)
          [] sent6Frag st true q.pmtu6Slots
            (heldSource := fun src => q.six.held.any (fun a => src == a.1)) := by
  obtain ⟨whole, wrong⟩ := answer
  refine ⟨fun none => ?_, wrong⟩
  obtain ⟨y, refused, meaning, small, action, rest⟩ := whole none
  refine ⟨y, refused, meaning, small, ?_, ?_⟩
  · unfold Icmp6AllowedAction Icmp6MessageAction at action ⊢
    cases y <;> first | exact action | simp at action
  · cases x <;> exact rest

open scoped Classical in
/-- `v6_held_spec` for a packet that the host accepts with an address taken in. -/
theorem v6_held_taking {taken : TakenAddress}
    (ok_ : ConfigOk c' e4 (withTaken6 e6 taken) g4 g6) (loopback : c'.loopback = c.loopback)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit.val)) :
    let wide := hostConfigTaking (hostOf c e4 e6 g4 g6) taken
    ∃ ou, v6.held cast unit = ok ou ∧
      match ou with
      | none =>
          limit6 (wire unit.val) ≤ U32.max →
          (¬ ∃ pr pos, Accepted6 wide (wire unit.val) pr pos ∧
              pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ wide.upper6 pr = true) ∧
          (∀ pos, Accepted6 wide (wire unit.val) 58 pos →
              RecvIcmp6 wide (wire unit.val) .none true ∨
              ∃ mtu q0, icmp6Meaning (slice (wire unit.val) pos (limit6 (wire unit.val) - pos)) =
                some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu)
      | some u =>
        (∃ pr rec6,
          Recv6 wide (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
          (¬ ∃ pos, Accepted6 wide (wire unit.val) 58 pos) ∧
          ReadUp6 u (.upward (.transport pr rec6)) ∧
          (∀ pr' dg', u = .Upward (.Transport pr' dg') →
            wire dg'.packet.val = (wire unit.val).take (limit6 (wire unit.val)) ∧
            dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
        (∃ pos out pr x,
          Accepted6 wide (wire unit.val) 58 pos ∧
          RecvIcmp6 wide (wire unit.val) out true ∧
          ReadUp6 u (.upward out) ∧
          (∀ (q : Whole.State) now st sent6 sent6Frag,
            Answer6 (q.cfg6 wide) ipChoices now st sent6 sent6Frag (room6 wide q) (wire unit.val) pos
              (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots
                (heldSource := fun src => q.six.held.any (fun a => src == a.1))) ∧
          Icmp6Reads (wire unit.val) pos x) := by
  dsimp only
  have same {protocol pos : Nat} := accepted6_withTaken6 (c' := c') accepted loopback (protocol := protocol)
    (pos := pos)
  obtain ⟨ou, run, post⟩ := v6_held_spec c' e4 (withTaken6 e6 taken) g4 g6 ok_ cast unit
    (addressed6_withTaken6 accepted loopback)
  refine ⟨ou, run, ?_⟩
  cases ou with
  | none =>
    intro short
    obtain ⟨noUpper, icmp⟩ := post short
    refine ⟨fun ⟨pr, pos, here, rest⟩ => noUpper ⟨pr, pos, same.2 here, rest⟩, fun pos here => ?_⟩
    exact (icmp pos (same.2 here)).imp (recvIcmp6_withTaken6 loopback accepted) id
  | some u =>
    refine post.imp ?_ ?_
    · rintro ⟨pr, record, received, noIcmp, read, delivered⟩
      exact ⟨pr, record, recv6_withTaken6 accepted loopback received, fun ⟨pos, here⟩ => noIcmp ⟨pos, same.2 here⟩, read,
        delivered⟩
    · rintro ⟨pos, out, pr, x, here, received, read, answer, meaning⟩
      exact ⟨pos, out, pr, x, same.1 here, recvIcmp6_withTaken6 loopback accepted received, read,
        fun q now st sent6 sent6Frag => answer6_up_withTaken6 (answer q now st sent6 sent6Frag), meaning⟩

end IpLayerTop
