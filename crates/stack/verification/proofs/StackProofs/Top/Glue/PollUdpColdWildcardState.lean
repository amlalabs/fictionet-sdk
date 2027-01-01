import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry
import StackProofs.Top.Glue.PollUdpSyncSettings
import UdpLayer.Top.SendQueue
import StackProofs.Top.Glue.UdpOptionsFit

/-! # A queued UDP datagram that leaves its source to the interface

`UdpSockets.send_slice` queues it with the zero address of its family (`ColdWildcardOccurrence`).
Its source check is `.Unchecked`, or `.Held` while the host has a source in that family. A check
of the row never makes it a withdrawn source, and it is never a send from 0.0.0.0 under a permission. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardAdmissionState

variable {UM U P Rows Addr : Type}
/-- IP family of a tracked cold wildcard occurrence. -/
inductive ColdWildcardFamily where
  | v4
  | v6
deriving DecidableEq, Repr

/-- Family-zero local placeholder stored in `Meta.local` by `UdpSockets.send_slice`
on an unbound-address socket row (`row.address = none`, `to.local` the unspecified address). -/
def coldWildcardZeroAddr : ColdWildcardFamily → addresses.Address
  | .v4 => .V4 (Array.repeat 4#usize 0#u8)
  | .v6 => .V6 (Array.repeat 16#usize 0#u8)

/-- Remote address matches the wildcard family and is nonzero. -/
def coldWildcardFamilyMatches : ColdWildcardFamily → addresses.Address → Prop
  | .v4, a => ∃ o, a = .V4 o ∧ core.num.U32.from_be_bytes o ≠ 0#u32
  | .v6, a => ∃ o, a = .V6 o ∧ core.num.U128.from_be_bytes o ≠ 0#u128

/-- Same-family fallback check: the host has a nonzero, non-group default source
in the wildcard's family. -/
def coldWildcardFallbackOk (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) : Bool :=
  match fam with
  | .v4 => decide (s4 ≠ 0#u32) && !(UdpEffect.isGroup4 s4)
  | .v6 => decide (s6 ≠ 0#u128) && !(UdpEffect.isGroup6 s6)

/-- Reached source address selected by native `resolved` for a family-zero
wildcard occurrence. -/
def coldWildcardResolvedAddr (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) : addresses.Address :=
  match fam with
  | .v4 => .V4 (core.num.U32.to_be_bytes s4)
  | .v6 => .V6 (core.num.U128.to_be_bytes s6)

theorem coldWildcardZeroAddr_zero (fam : ColdWildcardFamily) :
    (toAddress (coldWildcardZeroAddr fam)).zero = true := by
  cases fam <;> rfl

theorem coldWildcard_same_family {fam : ColdWildcardFamily} {rem : addresses.Address}
    (hm : coldWildcardFamilyMatches fam rem) :
    same_family (coldWildcardZeroAddr fam) rem = ok true := by
  cases fam with
  | v4 => obtain ⟨o, rfl, _⟩ := hm; rfl
  | v6 => obtain ⟨o, rfl, _⟩ := hm; rfl

theorem coldWildcard_checkOf_eq (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128)
    (addrs : UdpEffect.AddressLists) :
    UdpEffect.checkOf s4 s6 addrs (coldWildcardZeroAddr fam) =
      if coldWildcardFallbackOk fam s4 s6 then .Held else .Unchecked := by
  cases fam with
  | v4 =>
    have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    unfold UdpEffect.checkOf UdpEffect.checkHeld coldWildcardZeroAddr coldWildcardFallbackOk
    simp [hZ]
  | v6 =>
    have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    unfold UdpEffect.checkOf UdpEffect.checkHeld coldWildcardZeroAddr coldWildcardFallbackOk
    simp [hZ]

theorem coldWildcard_resolved_eq (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) :
    resolved (coldWildcardZeroAddr fam) s4 s6 = ok (coldWildcardResolvedAddr fam s4 s6) := by
  cases fam with
  | v4 =>
    have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    simp [coldWildcardZeroAddr, coldWildcardResolvedAddr, resolved, hZ, addresses.Address.v4, lift]
  | v6 =>
    have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    simp [coldWildcardZeroAddr, coldWildcardResolvedAddr, resolved, hZ, addresses.Address.v6, lift]

/-- Immutable identity of one tracked cold wildcard send occurrence queued via
`UdpSockets.send_slice`. -/
structure ColdWildcardOccurrence where
  slot : Usize
  family : ColdWildcardFamily
  srcPort : U16
  dstPort : U16
  remote : addresses.Address
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  /-- `options` octets of IP options, and its data behind them. -/
  payload : List U8
  options : fictionet_interface_datagrams.Leading
  remoteOk : coldWildcardFamilyMatches family remote
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16
  fit : UdpOptionsFit remote options payload.length

/-- Separate event log recording the native lifecycle transitions of the single
tracked cold wildcard occurrence. -/
inductive ColdWildcardEvent where
  | enqueueUnchecked (occ : ColdWildcardOccurrence) (pos : Nat)
  | syncStayUnchecked (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | syncPromoteHeld (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | syncLoseFallback (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | prepareSelectSource (occ : ColdWildcardOccurrence) (resolvedAddr : addresses.Address)
  | emitReachedSource (occ : ColdWildcardOccurrence) (resolvedAddr : addresses.Address) (wire : List U8)
  | unsentRefusal (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  | drainUnsentRefusal (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal) (report : Ab)
  | closeDiscard (occ : ColdWildcardOccurrence)

/-- Exact metadata and payload match for the queued cold wildcard entry. -/
structure ColdWildcardEntryMatch (occ : ColdWildcardOccurrence) (sc : SourceCheck)
    (pay : List U8) (m : Meta) : Prop where
  localEq : m.local = coldWildcardZeroAddr occ.family
  remoteEq : m.remote = occ.remote
  portEq : m.port = occ.dstPort
  entryEq : m.entry = .Outbound occ.srcPort sc 0#u8 occ.hop occ.df occ.options
  octetsEq : UdpQueue.octetsOf pay m = occ.payload
  lenEq : m.len.val = occ.payload.length
  /-- It is no longer than the Length fields can say. -/
  allowed : LengthAllowed m.remote m.len

/-- `ColdWildcardEntryMatch` reads neither where the octets lie nor the lookup the entry waits for. -/
theorem ColdWildcardEntryMatch.of_fields {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay pay' : List U8}
    {m m' : Meta} (h : ColdWildcardEntryMatch occ sc pay m) (local_ : m'.local = m.local) (remote : m'.remote = m.remote)
    (port : m'.port = m.port) (len : m'.len = m.len) (entry : m'.entry = m.entry)
    (octets : octetsOf pay' m' = octetsOf pay m) : ColdWildcardEntryMatch occ sc pay' m' :=
  ⟨local_.trans h.localEq, remote.trans h.remoteEq, port.trans h.portEq, entry.trans h.entryEq,
    octets.trans h.octetsEq, by rw [len]; exact h.lenEq, by rw [remote, len]; exact h.allowed⟩

theorem ColdWildcardEntryMatch.same {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay pay' : List U8}
    {m m' : Meta} (h : ColdWildcardEntryMatch occ sc pay m) (same_ : waitingOf pay' m' = waitingOf pay m) :
    ColdWildcardEntryMatch occ sc pay' m' :=
  let ⟨local_, remote, port, len, entry, _, octets⟩ := Waiting.mk.inj same_
  h.of_fields local_ remote port len entry octets

/-- Native `StrictRechecked` on a stored zero-address wildcard entry preserves
all metadata and payload bytes, promotes `.Unchecked → .Held` when the reached
same-family fallback is nonzero and non-group, drops a previously held fallback
back to `.Unchecked` when absent, and never classifies stored zero as named
`Withdrawn`. -/
theorem ColdWildcardEntryMatch.recheck {occ : ColdWildcardOccurrence} {sc : SourceCheck}
    {pay : List U8} {m m' : Meta} {s4 : U32} {s6 : U128} {addrs : UdpEffect.AddressLists}
    (hMatch : ColdWildcardEntryMatch occ sc pay m)
    (hSc : sc = .Unchecked ∨ sc = .Held)
    (hRec : StrictRechecked s4 s6 addrs m m') :
    ColdWildcardEntryMatch occ (if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked)
      pay m' ∧
    m'.local = m.local ∧ m'.remote = m.remote ∧ m'.port = m.port ∧
    m'.offset = m.offset ∧ m'.len = m.len := by
  unfold StrictRechecked UdpQueue.QueueRechecked at hRec
  obtain ⟨hFields, hEntRaw⟩ := hRec
  have hSame : m'.local = m.local ∧ m'.remote = m.remote ∧ m'.port = m.port ∧
      m'.offset = m.offset ∧ m'.len = m.len := by
    have sameLocal := congrArg Meta.local hFields
    have sameRemote := congrArg Meta.remote hFields
    have samePort := congrArg Meta.port hFields
    have sameOffset := congrArg Meta.offset hFields
    have sameLength := congrArg Meta.len hFields
    exact ⟨sameLocal, sameRemote, samePort, sameOffset, sameLength⟩
  have hFam : same_family m.local m.remote = ok true := by
    rw [hMatch.localEq, hMatch.remoteEq]
    exact coldWildcard_same_family occ.remoteOk
  have hNotNamed : namedSource m.local = false := by
    rw [hMatch.localEq]
    cases occ.family with
    | v4 =>
      have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      unfold namedSource coldWildcardZeroAddr; simp [hZ]
    | v6 =>
      have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
      unfold namedSource coldWildcardZeroAddr; simp [hZ]
  have hChk : UdpEffect.checkOf s4 s6 addrs m.local =
      if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked := by
    rw [hMatch.localEq]; exact coldWildcard_checkOf_eq occ.family s4 s6 addrs
  rw [hMatch.entryEq] at hEntRaw
  have hEnt' : m'.entry =
      .Outbound occ.srcPort (if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked)
        0#u8 occ.hop occ.df occ.options := by
    rcases hSc with rfl | rfl
    · obtain ⟨sc', hM', hSc'⟩ := hEntRaw
      have hEq := hSc' hFam
      rw [← hEq, hChk] at hM'
      cases hFb : coldWildcardFallbackOk occ.family s4 s6 <;>
        simpa [hFb, recheckOf, hNotNamed] using hM'
    · obtain ⟨sc', hM', hSc'⟩ := hEntRaw
      have hEq := hSc' hFam
      rw [← hEq, hChk] at hM'
      cases hFb : coldWildcardFallbackOk occ.family s4 s6 <;>
        simpa [hFb, recheckOf, hNotNamed] using hM'
  have hOct' : UdpQueue.octetsOf pay m' = occ.payload := by
    unfold UdpQueue.octetsOf
    rw [hSame.2.2.2.1, hSame.2.2.2.2]
    exact hMatch.octetsEq
  exact ⟨⟨hSame.1.trans hMatch.localEq, hSame.2.1.trans hMatch.remoteEq,
    hSame.2.2.1.trans hMatch.portEq, hEnt', hOct',
    (congrArg UScalar.val hSame.2.2.2.2).trans hMatch.lenEq, by rw [hSame.2.1, hSame.2.2.2.2]; exact hMatch.allowed⟩, hSame⟩

/-- The IPv6 lookup a queued datagram waits for. `hop` is the token Link gave. -/
inductive UdpLookup where
  | none
  | resolving (hop : U128)
  | failed (hop : U128)
  deriving DecidableEq

/-- The native `wait_v6` of its entry. A failed entry forgets the token. -/
def UdpLookup.native : UdpLookup → WaitV6
  | .none => .None
  | .resolving hop => .Resolving hop
  | .failed _ => .Failed

theorem UdpLookup.failed_of_native {l : UdpLookup} (failed : l.native = .Failed) : ∃ hop, l = .failed hop := by
  cases l with
  | failed hop => exact ⟨hop, rfl⟩
  | none | resolving _ => cases failed

def UdpLookup.hop? : UdpLookup → Option U128
  | .none => Option.none
  | .resolving hop | .failed hop => some hop

/-- The lookup after the notice that `token` failed. -/
def UdpLookup.fail (token : U128) : UdpLookup → UdpLookup
  | .resolving hop => if hop = token then .failed hop else .resolving hop
  | other => other

theorem UdpLookup.fail_hop (token : U128) (l : UdpLookup) : (l.fail token).hop? = l.hop? := by
  cases l with
  | none | failed _ => rfl
  | resolving hop => by_cases found : hop = token <;> simp [UdpLookup.fail, UdpLookup.hop?, found]

/-- One such datagram in a queue: its index in its row, the native source check its entry
carries, and the lookup it waits for. -/
structure ColdWildcardTracked where
  occ : ColdWildcardOccurrence
  pos : Nat
  check : SourceCheck
  wait : UdpLookup

/-- What its check says of the host at `c`. An unchecked entry says nothing. -/
def ColdWildcardTracked.QueuedPhase (t : ColdWildcardTracked) (c : Cfg) : Prop :=
  match t.check with
  | .Unchecked => True
  | .Held => coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true
  | _ => False

theorem ColdWildcardTracked.QueuedPhase.cases {t : ColdWildcardTracked} {c : Cfg} (h : t.QueuedPhase c) :
    t.check = .Unchecked ∨ t.check = .Held := by
  obtain ⟨_, _, check, _⟩ := t
  cases check with
  | Unchecked => exact .inl rfl
  | Held => exact .inr rfl
  | Withdrawn | Unspecified | Revoked => exact h.elim

end ColdWildcardAdmissionState

#print axioms coldWildcardZeroAddr_zero
#print axioms coldWildcard_same_family
#print axioms coldWildcard_checkOf_eq
#print axioms coldWildcard_resolved_eq
#print axioms ColdWildcardEntryMatch.recheck
end StackGlue.Poll
