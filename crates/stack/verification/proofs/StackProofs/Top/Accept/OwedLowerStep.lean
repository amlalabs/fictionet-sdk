import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollEgressBareLower
import StackProofs.Top.Glue.PollNativeOwedPrepareFull
import StackProofs.Top.Glue.PollNetTraceIpLowerRan
import StackProofs.Top.Glue.PollNetTraceWriteProducerLower

/-! # A lower step on bare IP sends the first message owed

The step writes the octets of the first ICMPv4 message IP owes, or asks for room of its length and gets none, and
stops with nothing to do only when no such message is owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerWire FictionetSpec.Ip LinkLayerForm StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {D : Type} {rest left : List StackBoundary.Frame}

/-- The ICMPv4 packets written in `calls` are the first of `rest`, in order, and `left` are the others. -/
def SendsOwed (rest : List StackBoundary.Frame) (calls : List (PublicDeviceCall D)) (left : List StackBoundary.Frame) : Prop :=
  ∃ sent, rest = sent ++ left ∧ ((wroteIn calls).filter isIcmp4).map wire = sent.map (·.bytes)

/-- Every message is sent, or the device refused the length of the first one left. -/
def RefusedNext (calls : List (PublicDeviceCall D)) (left : List StackBoundary.Frame) : Prop :=
  left = [] ∨ ∃ f, left.head? = some f ∧ f.bytes.length ∈ refusedIn calls

theorem isIcmp4_wire (frame : List U8) :
    isIcmp4 frame = decide (byteAt (wire frame) 0 / 16 = 4 ∧ byteAt (wire frame) 9 = 1) := by
  have same (n : Nat) : octet frame n = byteAt (wire frame) n := by
    simp only [octet, byteAt, wire, List.getElem?_map]
    cases frame[n]? <;> rfl
  simp only [isIcmp4, same]

/-- A message of the host's own is no frame of TCP or UDP. -/
private theorem own_not_transport {frame : List U8} (own : byteAt (wire frame) 0 / 16 = 6 ∨ byteAt (wire frame) 9 = 1) :
    isTransport4 frame = false := by
  have same (n : Nat) : octet frame n = byteAt (wire frame) n := by
    simp only [octet, byteAt, wire, List.getElem?_map]
    cases frame[n]? <;> rfl
  simp only [isTransport4, same, decide_eq_false_iff_not]
  omega

theorem SendsOwed.none (rest : List StackBoundary.Frame) {calls : List (PublicDeviceCall D)} (silent : wroteIn calls = []) :
    SendsOwed rest calls rest := ⟨[], rfl, by rw [silent]; rfl⟩

/-- The first message owed is written: it is one of `rest`, or an IPv6 one when `rest` is empty. -/
private theorem SendsOwed.first {f : StackBoundary.Frame} {mtu : Nat} {now : fictionet_core.Time} {write : DeviceTransmitFrame D}
    (fits : ∀ f ∈ rest, Icmp4Fits mtu f) (first : FirstOwed rest f left) (bytes : wire write.operation.emitted.val = f.bytes) :
    SendsOwed rest [.wrote now write] left := by
  have one : wroteIn [.wrote now write] = [write.operation.emitted.val] := rfl
  rcases first with rfl | ⟨rfl, rfl, six⟩
  · have := fits f (List.mem_cons_self ..)
    exact ⟨[f], rfl, by simp [one, isIcmp4_wire, bytes, this.four, this.icmp]⟩
  · exact ⟨[], rfl, by simp [one, isIcmp4_wire, bytes, six]⟩

private theorem left_mem {f g : StackBoundary.Frame} (first : FirstOwed rest f left) (here : g ∈ left) : g ∈ rest := by
  rcases first with rfl | ⟨-, rfl, -⟩
  · exact List.mem_cons_of_mem _ here
  · cases here

theorem owed_lower_step {driver : device.Device D} {now : fictionet_core.Time} {s s' : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    (owes : BareOwes rest s) (reached : IpReached s.ip s.last_now)
    (ran : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, s', dev')) :
    ∃ entries calls left, PublicDeviceOrder driver dev entries calls dev' ∧ SendsOwed rest calls left ∧ BareOwes left s' ∧
      match went with
      | .Sent => ∃ frame, wroteIn calls = [frame] ∧ isTransport4 frame = false
      | .Full => RefusedNext calls left ∧ wroteIn calls = []
      | .Nothing | .Retry => left = [] := by
  have step := ran
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, ready⟩, prepared, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  obtain ⟨owes', ⟨rfl, rfl⟩ | ⟨_, rfl, plan, head, rfl, offered, link, total, long⟩⟩ := owes.prepareLower reached prepared
  · cases Library.ok_inj step
    exact ⟨[], [], [], .done _, .none _ rfl, owes', rfl⟩
  cases went with
  | Nothing | Retry =>
    simp only [iface.egress.InterfaceOf.lower_send] at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨loan, _⟩, _, step⟩ := Library.bind_ok_inv step
    cases loan with
    | none => cases Library.ok_inj step
    | some =>
      simp only [uncurry_apply_pair] at step
      obtain ⟨⟨_, _⟩, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
  | Full =>
    obtain ⟨rfl, lack⟩ := native_lower_full_of_plan prepared rfl ran
    obtain ⟨f, left, first, asked⟩ := owes'.ip.offered offered
    have refused : RefusedNext [.noRoom (D := D) now plan.frame_len] rest := by
      rcases first with rfl | ⟨rfl, -⟩
      · exact .inr ⟨f, rfl, by simp [refusedIn, long, asked.len]⟩
      · exact .inl rfl
    cases lack with
    | denied asked => exact ⟨_, _, rest, .noRoom asked (.inl rfl) (.done _), .none _ rfl, owes', refused, rfl⟩
    | short asked less =>
      exact ⟨_, _, rest, .noRoom asked (.inr ⟨_, rfl, less⟩) (.done _), .none _ rfl, owes', refused, rfl⟩
  | Sent =>
    obtain ⟨_, made, -⟩ := lowerStepCalls_ran ran
    obtain ⟨entries, _, order, -, produced⟩ := lower_step_produced ran made
    cases produced with
    | unwritten unsent => exact absurd rfl unsent
    | link prepared' => cases Library.ok_inj (prepared.symm.trans prepared')
    | @ip write _ _ room written framed _ prepared' _ used enough emitted behind wrapped _ _ _ frame =>
      cases Library.ok_inj (prepared.symm.trans prepared')
      have fits : room.length = head.len.val := by
        rw [Slice.length, used, link, List.drop_zero, List.length_take, Nat.min_eq_left enough, total]
      obtain ⟨f, left, first, bytes, ip⟩ := owes'.ip.emit offered fits emitted
      obtain ⟨sameLink, rfl⟩ := owes'.link.wrap wrapped
      have octets : write.emitted.val = written.val := by
        rw [frame, behind, link, total, long]; simp
      refine ⟨entries, _, left, order.order.1, .first owes'.fits first (octets ▸ bytes),
        ⟨sameLink ▸ owes'.link, sameLink ▸ owes'.silent, ip, fun g here => sameLink ▸ owes'.fits g (left_mem first here)⟩, _, rfl, own_not_transport ?_⟩
      change byteAt (wire write.emitted.val) 0 / 16 = 6 ∨ byteAt (wire write.emitted.val) 9 = 1
      rw [octets, bytes]
      rcases first with rfl | ⟨-, -, six⟩
      · exact .inr (owes'.fits f (List.mem_cons_self ..)).icmp
      · exact .inl six

end StackAccept
