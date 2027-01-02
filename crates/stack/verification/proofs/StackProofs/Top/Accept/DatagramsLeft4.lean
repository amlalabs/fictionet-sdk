import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.DatagramsLeftAnyIp4
import StackProofs.Top.Accept.PathHeld4

/-! # The recorded reason an IPv4 datagram waits at rest

One from 0.0.0.0 goes to every station on the link and does not wait. One from an address the host holds waits for the next
hop of its path, and one from an address that any-IP takes waits for IP's own hop (`datagrams_left4_any_ip`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open FictionetSpec.Ip (natBytes)
open FictionetSpec.Ip.Host (PathKey)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {clock : Int} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

/-- The IPv4 head from an address the host holds waits for the next hop of its path. -/
private theorem datagrams_left4_held (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (head : waiting r slot = x :: others) {source destination : U32}
    (from_ : x.2.source = .V4 (core.num.U32.to_be_bytes source))
    (to_ : x.2.to_.remote.address = .V4 (core.num.U32.to_be_bytes destination)) (named : source ≠ 0#u32)
    {view : IpHostView} (reads : IpReads (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip view)
    (held : view.holds4 source = true) :
    WaitsForHop s r (msOf clock)
      (pathOf (RfcFormIpReading.ipAddrOf x.2.source) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0) := by
  obtain ⟨t, at_, small⟩ := time_of_ms clock
  have rested : AtRest state t.val := at_.symm ▸ rest
  have leaves := (stood.datagram_leaves rested small head).resolve_right fun ⟨⟨_, six⟩, _⟩ => nomatch to_.symm.trans six
  rw [to_, ipAddrOf_v4] at leaves
  obtain ⟨path, hop⟩ := stood.with_.datagram_waits stood.datagramPaths rested stood.link small head _ _ from_ to_ named
  obtain ⟨next, goes⟩ := hop view reads held
  have asks := (path view next reads held goes).resolve_right (stood.link.over ▸ nofun)
  have key : pathOf (natBytes 4 source.val) (natBytes 4 destination.val) 0 =
      PathKey.v4 source.val destination.val 0 := by simp [pathOf, natBytes]
  rw [from_, to_, ipAddrOf_v4, ipAddrOf_v4, ← at_, key]
  exact ⟨_, stood.goes4 reads held goes leaves, still_asked stood (stood.lower rested) asks⟩

/-- The IPv4 head that stays queued at rest waits for a hop. -/
theorem datagrams_left4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (head : waiting r slot = x :: others) (four : isV6 x.2.source = false) :
    (∃ from_, GoesFrom s r state.ifaceState.cx.asked x.2 from_ ∧ WaitsForHop s r (msOf clock)
        (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
      WaitsByAnyIp s r (msOf clock) x.2 := by
  obtain ⟨family, unnamed⟩ := stood.datagramSources.head head
  have specified : ¬ Unspecified x.2.source := by
    obtain ⟨_, at_, _⟩ := time_of_ms clock
    exact fun zero => (stood.with_.datagram_path_waits stood.datagramPaths (at_.symm ▸ rest) head).not_limited (unnamed zero)
  cases source : x.2.source with
  | V6 => rw [source] at four; cases four
  | V4 a =>
    cases to_ : x.2.to_.remote.address with
    | V6 => rw [source, to_] at family; cases family
    | V4 b =>
      have octets (a : Std.Array U8 4#usize) : addresses.Address.V4 a =
          .V4 (core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a)) :=
        congrArg _ (AddressOctets.u32_to_from a).symm
      have named : core.num.U32.from_be_bytes a ≠ 0#u32 :=
        fun zero => specified (by rw [Unspecified, source, valueOf, zero]; rfl)
      obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
      cases held : view.holds4 (core.num.U32.from_be_bytes a) with
      | false => exact .inr (datagrams_left4_any_ip stood rest head (source.trans (octets a)) (to_.trans (octets b)) named reads held)
      | true =>
        refine .inl ⟨x.2.source, by simp [GoesFrom, specified], ?_⟩
        exact to_ ▸ datagrams_left4_held stood rest head (source.trans (octets a)) (to_.trans (octets b)) named reads held

#print axioms datagrams_left4

end StackAccept
