import StackProofs.Top.Accept.PathLeaves
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.DatagramAtRest6
import StackProofs.Top.Accept.NoAnycast
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.StillAsked6
import StackProofs.Top.Glue.PollAppliedHeld

/-! # The recorded reason an IPv6 datagram waits at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire LinkLayerTop LinkLayerState
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {clock : Int} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

private theorem configured_here (reached : PublicReached p state m) {view : IpHostView}
    (reads : IpReads (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip view)
    {source : U128} {addr : fictionet_layer_ip.Cidr6} (here : addr ∈ view.addresses6.configured)
    (named : addr.address = source) :
    HoldsNow state.ifaceState.cx.addressing (.V6 (core.num.U128.to_be_bytes source)) := by
  obtain ⟨_, _, shape⟩ := reads.addresses6
  rw [shape] at here
  have held := reached.lower.held
  have entry : IpLayerSend.cidr6Of addr ∈ ipConfiguredCidrs6 state.ifaceState.stack.ip :=
    List.mem_map_of_mem here
  rw [held.configured6] at entry
  obtain ⟨cidr, inside, same⟩ := List.mem_map.mp entry
  have address : cidr.address = source := by
    have wire := congrArg Prod.fst same
    exact (UScalar.eq_of_val_eq (natBytes16_inj _ _ cidr.address.hBounds addr.address.hBounds wire)).trans named
  refine ⟨(cidr.address.val, cidr.prefix.val), ?_, ?_⟩
  · have sameTable : requested6 state.ifaceState.cx.addressing = requested6 m.applied := by
      rw [held.addresses]
      rfl
    change (cidr.address.val, cidr.prefix.val) ∈ (requested6 state.ifaceState.cx.addressing).map _
    rw [sameTable]
    exact List.mem_map_of_mem inside
  · simp [valueOf, AddressOctets.u128_from_to, address]

/-- The IPv6 head with a named source waits for the next hop or for its
source's duplicate-address test. -/
private theorem datagrams_left6_named (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (head : waiting r slot = x :: others) {source destination : U128}
    (from_ : x.2.source = .V6 (core.num.U128.to_be_bytes source))
    (to_ : x.2.to_.remote.address = .V6 (core.num.U128.to_be_bytes destination))
    (named : source ≠ 0#u128) :
    (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
        (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
      Tentative s r state.ifaceState.cx.addressing x.2.source := by
  obtain ⟨t, at_, small⟩ := time_of_ms clock
  have rested : AtRest state t.val := at_.symm ▸ rest
  have reached := stood.with_.reached
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, routed, recorded⟩ := reached.record_hop6 reads
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P :=
    stood.with_.records.ip_now stood.with_.holds run here
  have delay := stood.with_.datagram_delays6 stood.datagramPaths rested stood.link small head source destination
    from_ to_ named view reads
  have either : (view.holds6 source = false ∧ ∃ addr ∈ view.addresses6.configured, addr.address = source) ∨
      ¬ StaysHere s r t.val (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) ∧
        (∃ addr, view.holds6 addr = true) ∧ ∃ hop, view.nextHop6 t destination = some hop ∧
          Unresolved6 state.ifaceState.stack.link hop ∧ (state.ifaceState.stack.link.medium = .Ethernet ∧
            StillAsks6 state.ifaceState.stack.link hop state.ifaceState.stack.last_now ∨ state.ifaceState.stack.lookups = .PutOff) :=
    delay.elim .inl fun waits => (stood.datagram_leaves rested small head).symm.imp
      (fun test => test.2 source from_ named view reads) (⟨·, waits⟩)
  rcases either with ⟨unheld, addr, here, address⟩ | ⟨leaves, ⟨a, held⟩, hop, goes, -, wait⟩
  · refine .inr ⟨by simp [from_, isV6], from_.symm ▸ configured_here reached reads here address, ?_⟩
    have missing := (recorded source).1.trans unheld
    rw [← stood.with_.holds.ip] at missing
    rw [from_, ipAddrOf_v6]
    exact now_ (by simpa [natBytes] using missing)
  · obtain ⟨ethernet, asks⟩ := wait.resolve_right (stood.link.over ▸ nofun)
    have assigned := (stood.assigned (reached.lower.medium.symm.trans ethernet)).of_own6 reached routed
      ((recorded a).1.trans held)
    have reason := (still_asked6 stood (stood.lower rested) small ethernet asks).resolve_left
      (fun none_ => by
        obtain ⟨own, member, _, is⟩ := assigned
        exact none_ _ member ⟨is, own_unicast_of_reached reached (reached.lower.medium.symm.trans ethernet) stood.link.noAnycast _ member (by simp [is])⟩)
    have routedHop := (recorded source).2 t destination 0
    rw [goes, ← stood.with_.holds.ip] at routedHop
    refine .inl ⟨x.2.source, ?_, bytes16 hop, ?_, at_ ▸ reason⟩
    · have usable : ¬ Unspecified x.2.source := by
        rw [from_, Unspecified, valueOf, AddressOctets.u128_from_to]
        exact fun zero => named (UScalar.eq_of_val_eq (by simpa using zero))
      simp [GoesFrom, usable]
    · rw [to_, ipAddrOf_v6] at leaves
      rw [← at_, from_, to_, ipAddrOf_v6, ipAddrOf_v6, ← sixteen_octets hop]
      unfold GoesTo
      have path : pathOf (natBytes 16 source.val) (natBytes 16 destination.val) 0 =
          ⟨true, natBytes 16 source.val, natBytes 16 destination.val, 0⟩ := by simp [pathOf, natBytes]
      rw [path]
      exact now_ ⟨fun keeps => leaves (now_ (P := (·.Keeps s.ip (s.medium = .Ip) t.val _)) keeps), routedHop⟩

/-- The IPv6 head that stays queued at rest waits for a hop or for its source. -/
theorem datagrams_left6 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (head : waiting r slot = x :: others) (six : isV6 x.2.source = true) :
    (∃ from_, GoesFrom s r state.ifaceState.cx.addressing x.2 from_ ∧ WaitsForHop s r (msOf clock)
        (pathOf (RfcFormIpReading.ipAddrOf from_) (RfcFormIpReading.ipAddrOf x.2.to_.remote.address) 0)) ∨
      Tentative s r state.ifaceState.cx.addressing x.2.source := by
  obtain ⟨family, unnamed⟩ := stood.datagramSources.head head
  cases source : x.2.source with
  | V4 => rw [source] at six; cases six
  | V6 a =>
    cases to_ : x.2.to_.remote.address with
    | V4 => rw [source, to_] at family; cases family
    | V6 b =>
      have nonzero : core.num.U128.from_be_bytes a ≠ 0#u128 := by
        intro zero
        cases to_.symm.trans (unnamed (by rw [Unspecified, source, valueOf, zero]; rfl))
      simpa only [source, to_] using
        datagrams_left6_named stood rest head
          (source.trans (congrArg addresses.Address.V6 (AddressOctets.u128_to_from a).symm))
          (to_.trans (congrArg addresses.Address.V6 (AddressOctets.u128_to_from b).symm)) nonzero

#print axioms datagrams_left6

end StackAccept
