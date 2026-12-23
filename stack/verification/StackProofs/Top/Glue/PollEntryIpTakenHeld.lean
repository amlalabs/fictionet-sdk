import StackProofs.Top.Glue.PollEntryIpTakenAccept
import IpLayer.Lemmas.V6.Reasm.V6Held

/-! What `v6.held` reads of a completed IPv6 packet to an address held, joined or taken in. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV6 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}

theorem recvIcmp6_withTaken6 {taken : TakenAddress} {p : List UInt8}
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p)
    {out : FictionetSpec.Ip.Host.Upward} {hadFrag : Bool}
    (received : RecvIcmp6 (hostOf c e4 (withTaken6 e6 taken) g4 g6) p out hadFrag) :
    RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p out hadFrag := by
  cases out with
  | transport _ _ => exact received
  | error _ _ =>
    unfold RecvIcmp6 at received ⊢
    simp only [accepted6_withTaken6 (c' := c) accepted rfl, SpecDest, ↓reduceIte] at received ⊢
    exact received
  | none =>
    unfold RecvIcmp6 at received ⊢
    simp only [accepted6_withTaken6 (c' := c) accepted rfl] at received ⊢
    exact received

theorem answer6_up_withTaken6 {taken : TakenAddress} {q : Whole.State} {now : Nat} {st : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {sent6Frag : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)} {p : List UInt8}
    {pos pr : Nat} {x : Icmp6Message}
    (answer : Answer6 (q.cfg6 (hostOf c e4 (withTaken6 e6 taken) g4 g6)) ipChoices now st sent6
      sent6Frag p pos (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots) :
    Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now st sent6
      sent6Frag p pos (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots := by
  obtain ⟨whole, wrong⟩ := answer
  refine ⟨fun none => ?_, wrong⟩
  obtain ⟨y, refused, meaning, small, action, rest⟩ := whole none
  refine ⟨y, refused, meaning, small, ?_, ?_⟩
  · unfold Icmp6AllowedAction Icmp6MessageAction at action ⊢
    cases y <;> first | exact action | simp at action
  · cases x <;> exact rest

open scoped Classical in
/-- `v6_held_spec` for a packet that the host accepts with an address taken in. -/
theorem v6_held_taking (ok_ : ConfigOk c e4 e6 g4 g6) {taken : TakenAddress} (fits : taken.Fits6 e6)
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
            Answer6 (q.cfg6 wide) ipChoices now st sent6 sent6Frag (wire unit.val) pos
              (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots) ∧
          Icmp6Reads (wire unit.val) pos x) := by
  dsimp only
  have same {protocol pos : Nat} := accepted6_withTaken6 (c' := c) accepted rfl (protocol := protocol) (pos := pos)
  obtain ⟨ou, run, post⟩ := v6_held_spec c e4 (withTaken6 e6 taken) g4 g6 (configOk_fits6 ok_ fits) cast unit
    (addressed6_withTaken6 accepted rfl)
  refine ⟨ou, run, ?_⟩
  cases ou with
  | none =>
    intro short
    obtain ⟨noUpper, icmp⟩ := post short
    refine ⟨fun ⟨pr, pos, here, rest⟩ => noUpper ⟨pr, pos, same.2 here, rest⟩, fun pos here => ?_⟩
    exact (icmp pos (same.2 here)).imp (recvIcmp6_withTaken6 accepted) id
  | some u =>
    refine post.imp ?_ ?_
    · rintro ⟨pr, record, received, noIcmp, read, delivered⟩
      refine ⟨pr, record, ?_, fun ⟨pos, here⟩ => noIcmp ⟨pos, same.2 here⟩, read, delivered⟩
      obtain ⟨position, here, h58, h50, h51, upper, spec, interfaces, specOk, listed, record_⟩ := received
      refine ⟨position, same.1 here, h58, h50, h51, upper, spec, interfaces, specOk, ?_, record_⟩
      intro a
      have each := listed a
      rw [ite_eq_left rfl] at each ⊢
      rw [each, own6_withTaken6 (c := c)]
    · rintro ⟨pos, out, pr, x, here, received, read, answer, meaning⟩
      exact ⟨pos, out, pr, x, same.1 here, recvIcmp6_withTaken6 accepted received, read,
        fun q now st sent6 sent6Frag => answer6_up_withTaken6 (answer q now st sent6 sent6Frag), meaning⟩

/-- A completion with a header error, read with its reassembly still held. -/
theorem takenStep_completeReasmReject6_held {wide cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {k : Key} {now : Nat} {full : List UInt8} {group : Bool} {e : Ipv6Error}
    {owe : Option StackBoundary.Frame} (free : q.held = none)
    (step : TakenStep wide cfg ch q (.completeReasmReject6 now k full group e owe) q') :
    TakenStep wide cfg ch { q with held := some k } (.completeReasmReject6 now k full group e owe) q' := by
  cases q; dsimp only at free; subst free
  simp only [TakenStep, Whole.State.owe] at step ⊢
  simpa using step

#print axioms v6_held_taking

end StackGlue.Poll
