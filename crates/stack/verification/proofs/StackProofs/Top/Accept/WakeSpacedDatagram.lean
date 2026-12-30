import StackProofs.Top.Accept.AtRestDatagrams
import StackProofs.Top.Accept.BootstrapHeld
import StackProofs.Top.Accept.DialPathReasons
import StackProofs.Top.Accept.GoesToHops
import StackProofs.Top.Accept.SourceHeldNow

/-! # A datagram that could go, had it its hop's link address, waits for that hop

`datagrams_at_rest` says why the first datagram of a socket is still there at rest. Where it has a source the host has,
that is the hop alone. For IPv6 the hops are the same from every source. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin
open FictionetSpec.Ip (natBytes)
open IpLayerTop (IpEvolvedState unicastSource4)
open RfcFormIpReading (ipAddrOf)

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}

/-- An address with no octet but zero is unspecified. -/
theorem unspecified_of_octets {a : addresses.Address} (zero : ∀ octet ∈ ipAddrOf a, octet = 0) : Unspecified a := by
  cases a with
  | V4 a =>
    have octets := (IpLayerWire.u32_from_be_bytes_wire a).trans
      (List.eq_replicate_iff.mpr ⟨(IpLayerWire.wire_length _).trans a.property, zero⟩)
    exact IpLayerWire.natBytes4_inj _ 0 (core.num.U32.from_be_bytes a).hBounds (by decide) octets
  | V6 a =>
    have octets := (IpLayerWire.u128_from_be_bytes_wire a).trans
      (List.eq_replicate_iff.mpr ⟨(IpLayerWire.wire_length _).trans a.property, zero⟩)
    exact IpLayerWire.natBytes16_inj _ 0 (core.num.U128.from_be_bytes a).hBounds (by decide) octets

/-- A specified source that the host has, or could choose, is one it has. -/
theorem HasSource.held {a : addresses.Address} (source : HasSource s r (ipAddrOf a)) (specified : ¬ Unspecified a) :
    ¬ NotHeld s r (ipAddrOf a) :=
  source.resolve_right fun ⟨zero, _⟩ => specified (unspecified_of_octets zero)

private theorem path_family (from_ to_ : addresses.Address) :
    pathOf (ipAddrOf from_) (ipAddrOf to_) 0 = ⟨isV6 to_, ipAddrOf from_, ipAddrOf to_, 0⟩ := by
  cases to_ <;> simp [pathOf, ipAddrOf, isV6, RfcFormIpReading.ipWire]

/-- The first datagram of a socket, with a source the host has, waits at rest for the hop of a path it may take. Every
first hop of that path is one from each source the datagram may go from. -/
theorem datagram_waits_at_rest (stood : Stood codeOffsets s n state m g r) {from_ clock : Int}
    (rest : AtRest state (msOf clock)) {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}
    (first : waiting r slot = x :: others) {hop : List UInt8}
    (source : ∃ a, GoesFrom s r state.ifaceState.cx.addressing x.2 a ∧ HasSource s r (ipAddrOf a))
    (goes : ∀ a, GoesFrom s r state.ifaceState.cx.addressing x.2 a → HasSource s r (ipAddrOf a) →
      GoesTo s r (msOf from_) (pathOf (ipAddrOf a) (ipAddrOf x.2.to_.remote.address) 0) hop) :
    ∃ path, WaitsForHop s r (msOf clock) path ∧ ∀ other, GoesTo s r (msOf from_) path other →
      ∀ a, GoesFrom s r state.ifaceState.cx.addressing x.2 a → HasSource s r (ipAddrOf a) →
        GoesTo s r (msOf from_) (pathOf (ipAddrOf a) (ipAddrOf x.2.to_.remote.address) 0) other := by
  have specified {a} := not_unspecified_of_holdsNow stood.with_.reached.lower.held.context (a := a)
  obtain ⟨a, goesFrom, has⟩ := source
  unfold GoesFrom at goesFrom
  rcases datagrams_at_rest stood rest slot x others first with
    ⟨b, chosen, waits⟩ | under | ⟨six, zero, -, none_⟩ | ⟨-, unheld, _, ⟨_, _, -, _, source, _, _, is_, _, takes, _⟩, _⟩
  · refine ⟨_, waits, fun other goesOther c fromC hasC => ?_⟩
    have goesB := goes b chosen
    have goesC := goes c fromC hasC
    unfold GoesFrom at chosen fromC
    split at chosen
    case isFalse named => rw [ite_eq_right named] at fromC; rwa [fromC, ← chosen]
    case isTrue open_ =>
      rw [path_family] at goesOther goesB goesC ⊢
      cases family : isV6 x.2.to_.remote.address with
      | false =>
        have hasB := fun no => (source_unsent stood no).elim (· chosen.2.1) fun under =>
          Bool.false_ne_true ((chosen.1.trans family).symm.trans under.1)
        rw [family] at goesOther goesB goesC
        exact goesOther.once4 stood rfl (goesB (.inl hasB)) ▸ goesC
      | true => rw [family] at goesOther; exact goesOther.any_source6 stood
  · rw [ite_eq_right (specified under.2.1 ·.1)] at goesFrom
    exact (has.held (goesFrom ▸ specified under.2.1) (goesFrom ▸ under.2.2)).elim
  · have none_own {octets : List UInt8} (long : octets.length = 16) :
        ¬ IpNow s r fun st => (st.hostConfig s.ip).own6 octets = true := by
      intro own
      let b : U128 := ⟨FictionetSpec.Ip.Host.addr6 octets⟩
      have is_ : octets = ipAddrOf (.V6 (core.num.U128.to_be_bytes b)) :=
        (FictionetSpec.Ip.Host.natBytes_addr6 octets long).symm.trans (IpLayerWire.addrOf_v6 b).2.symm
      obtain ⟨shown, free⟩ := own6_now stood.with_.reached stood.with_.holds.ip stood.with_.records.ipLog (is_ ▸ own)
      have ⟨c, here, same⟩ := shown
      refine free ⟨rfl, shown, ?_⟩
      have no := none_ c here
      rwa [same, valueOf, IpLayerWire.u128_from_be_bytes_wire] at no
    have six_ : isV6 a = true := by
      split at goesFrom
      · exact goesFrom.1.trans ((stood.datagramSources.head first).1.symm.trans six)
      · exact goesFrom ▸ six
    cases a with
    | V4 _ => cases six_
    | V6 a =>
      rcases has with held | ⟨_, own⟩
      · obtain ⟨st, run, -⟩ := ip_controlled stood.with_.reached stood.with_.records stood.with_.holds
        have long : (ipAddrOf (.V6 a)).length = 16 := (IpLayerWire.wire_length _).trans a.property
        exact (held ⟨st, run, (ite_eq_left long).trans <| Bool.eq_false_iff.mpr fun own =>
          none_own long ⟨st, run, own⟩⟩).elim
      · obtain ⟨st, run, octets, long, own⟩ := own ((IpLayerWire.wire_length _).trans a.property)
        exact (none_own long ⟨st, run, own⟩).elim
  · have named : ¬ Unspecified x.2.source := fun zero => by
      simp [IpEvolvedState.takes4, unicastSource4, is_.trans zero] at takes
    rw [ite_eq_right (named ·.1)] at goesFrom
    exact (has.held (goesFrom ▸ named) (goesFrom ▸ unheld)).elim

end StackAccept
