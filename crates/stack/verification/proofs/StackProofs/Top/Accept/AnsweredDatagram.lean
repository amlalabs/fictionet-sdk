import StackProofs.Top.Accept.HopLacks
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.UdpWaitingFirst
import StackProofs.Top.Accept.UdpWaitingStays
import StackProofs.Top.Accept.WakeSpacedDatagram

/-! # A datagram left behind had no link address to go to

Where the poll had nothing more to send, UDP had put the datagram off: its hop had no link address then
(`datagram_left_behind`), and the host has the source it goes from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop LinkLayerState
open FictionetSpec.Ip (natBytes)
open FictionetSpec.Ip.Host (PathKey)
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before begun mid after : p.State} {call : PublicCall p before after}
  {m mb mm next : PublicModel p} {seen received quiet rest : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g g' : Program}
  {r : Records} {step : Step}

private theorem u32_octets (a : Std.Array U8 4#usize) : ∃ b, a = core.num.U32.to_be_bytes b :=
  ⟨_, (AddressOctets.u32_to_from _).symm⟩

private theorem u128_octets (a : Std.Array U8 16#usize) : ∃ b, a = core.num.U128.to_be_bytes b :=
  ⟨_, (AddressOctets.u128_to_from _).symm⟩

private theorem wants_datagram {addressing : iface.Addressing} {now number : Nat} {hop : List UInt8}
    (wants : Wants codeOffsets s r g addressing now hop (.datagram number)) :
    ∃ slot x others, x.1 = number ∧ waiting r slot = x :: others ∧
      ∃ a, GoesFrom s r addressing x.2 a ∧ HasSource s r (ipAddrOf a) ∧
        ¬ StaysHere s r now (ipAddrOf x.2.to_.remote.address) := by
  cases wants with
  | datagram slot x others first from_ goes =>
    obtain ⟨a, from_, has⟩ := from_
    exact ⟨slot, x, others, rfl, first, a, from_, has, (goes a from_ has).leaves⟩

/-- The oldest datagram of a slot before the poll that is the oldest of one after it was put off where the poll had nothing
more to send. -/
private theorem waits_at_quiet (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) {slot slot' : Usize} {x y : Nat × Datagram}
    {others others' : List (Nat × Datagram)} (first : waiting r slot = x :: others)
    (last : waiting (r.and (recordsSeen seen items)) slot' = y :: others') (number : y.1 = x.1) :
    x = y ∧ DatagramPathWaits mid.ifaceState.stack mid.ifaceState.stack.last_now x.2.source x.2.to_.remote.address 0#u8 := by
  have follows := at_.received.trans at_.quiet
  have started := c.stood.with_.records.started
  obtain ⟨_, records⟩ := at_.reached.has_records (n := n) (by rw [follows.linkLog, List.length_append]; omega)
  have grown := c.stood.with_.records.udp_grown records follows
  have grown' := records.udp_grown c.records at_.rest
  have ⟨was, _, _⟩ := waiting_read (first.symm ▸ List.mem_cons_self)
  have ⟨is_, _, open_⟩ := waiting_read (last.symm ▸ List.mem_cons_self)
  rw [number] at is_ open_
  obtain ⟨_, all⟩ := grown.accepted.trans grown'.accepted
  rw [← all, List.getElem?_append_left (List.getElem?_eq_some_iff.mp was).1, was] at is_
  obtain ⟨_, waits⟩ := grown.oldest first (open_ ∘ (grown'.ended ·))
  obtain ⟨_, sent, _, now_, path⟩ := waiting_put_off at_.reached records at_.unowed
    (fun run => Nat.zero_lt_of_lt (at_.udp at_.unowed run)) (at_.datagrams.waits mid.sockets.udp.udp.deferred_at)
    (fun _ => rfl) waits
  exact ⟨Prod.ext number.symm (Option.some.inj is_), by rw [sent]; exact now_ ▸ path⟩

/-- **A datagram that Link's lookups left behind had no link address to go to** where the poll had nothing more to send. -/
theorem datagram_left_behind (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip) {a : _root_.Link.Nd.Ip6} {number : Nat}
    (left : LeftBehind codeOffsets s r g' (recordsSeen seen items) step.addressing (msOf step.now) a (.datagram number)) :
    HopLacks mid.ifaceState.stack a := by
  obtain ⟨_, x, _, rfl, first, -⟩ := wants_datagram left.before
  obtain ⟨slot, _, others, number, last, _, from_, has, leaves⟩ := wants_datagram left.still
  obtain ⟨rfl, path⟩ := waits_at_quiet c at_ first last number
  obtain ⟨family, unnamed⟩ := c.stood.datagramSources.head first
  have named : ¬ Unspecified x.2.source := path.not_limited ∘ unnamed
  have source {b} : GoesFrom s (r.and (recordsSeen seen items)) step.addressing x.2 b ↔ b = x.2.source := by
    simp [GoesFrom, named]
  obtain rfl := source.mp from_
  have clock : mid.ifaceState.stack.last_now.val = msOf step.now := by
    rw [at_.clock, ← at_.clockAfter, last_now_eq_msOf c.there.lower.timeRead, ← c.ran.shown.clock_after]
  have sole {hop} (goes : GoesTo s (r.and (recordsSeen seen items)) mid.ifaceState.stack.last_now.val
      (pathOf (ipAddrOf x.2.source) (ipAddrOf x.2.to_.remote.address) 0) hop) : hop = a.toList :=
    left.noOther hop (.datagram slot x others last ⟨_, from_, has⟩ fun _ from_ _ => source.mp from_ ▸ clock ▸ goes)
  have held := has.held named
  rw [← clock] at leaves
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws mid.ifaceState.stack.ip
  obtain ⟨_, reads', routed⟩ := hops view reads
  cases from_ : x.2.source with
  | V4 b =>
    cases to_ : x.2.to_.remote.address with
    | V6 => rw [from_, to_] at family; cases family
    | V4 d =>
      obtain ⟨b, rfl⟩ := u32_octets b
      obtain ⟨d, rfl⟩ := u32_octets d
      have nonzero : b ≠ 0#u32 := fun zero => named <| by
        rw [from_, Unspecified, valueOf, AddressOctets.u32_from_to, zero]; rfl
      rw [from_, ipAddrOf_v4] at held
      have holds := holds4_of_records c.there c.records c.holds reads' held
      obtain ⟨hop, goes⟩ := (path.held4 b d from_ to_ nonzero).2.routed hops _ reads' holds
      rw [from_, to_, ipAddrOf_v4, ipAddrOf_v4] at sole
      rw [to_, ipAddrOf_v4] at leaves
      have is_ := sole (by
        simpa [pathOf, PathKey.v4, natBytes] using goes4_of_records c.there c.records c.holds reads' holds goes leaves)
      exact absurd (congrArg List.length is_) (by simp)
  | V6 b =>
    cases to_ : x.2.to_.remote.address with
    | V4 => rw [from_, to_] at family; cases family
    | V6 d =>
      obtain ⟨b, rfl⟩ := u128_octets b
      obtain ⟨d, rfl⟩ := u128_octets d
      have nonzero : b ≠ 0#u128 := fun zero => named <| by
        rw [from_, Unspecified, valueOf, AddressOctets.u128_from_to, zero]; rfl
      rw [from_, ipAddrOf_v6] at held
      have holds := holds6_of_records c.there c.records c.holds reads' held
      rw [show IpHostView.toIpAdmissionView _ = _ from routed] at holds
      obtain ⟨missing, -⟩ | ⟨-, hop, goes, lacks, -⟩ := path.six b d from_ to_ nonzero view reads
      · exact (Bool.false_ne_true (missing.symm.trans holds)).elim
      · rw [from_, to_, ipAddrOf_v6, ipAddrOf_v6] at sole
        rw [to_, ipAddrOf_v6] at leaves
        have goes := goes6_of_records c.there c.records c.holds reads' b 0 ((routed.next_hop6 _ _).trans goes) leaves
        have is_ := sole (by simpa [pathOf, PathKey.v6, natBytes] using goes)
        exact ⟨view, b, hop, reads, holds, (sixteen_octets hop).symm.trans is_, lacks⟩

#print axioms datagram_left_behind

end StackAccept
