import IpEngineSpec
import AddressView

/-! # IP follows the host's address view

| Source | Requirement | Definition |
|---|---|---|
| RFC 2131 4.4.5 | At lease expiry the client MUST immediately stop any other network processing | `takeView`, `withdrawn_not_queued`, `withdrawn_not_sendable` |
| RFC 2131 4.4.5 | A client given a new address MUST NOT continue using the previous one | `own_iff`, `withdrawn_not_sendable` |
| RFC 1122 3.2.1.3, 4.1.3.6 | The source of every sent datagram MUST be one of the host's own addresses | `queued_sources`, `withdrawn_not_queued` |

## INTERFACE

Core `AddressView` is the contract between an address owner (a DHCP client,
or static configuration) and the layers that use its addresses. After each
owner call, the host and IP composition sets IP's own IPv4 addresses
(`Config.local4`) to the owner's view, before IP takes any later message
(`takeView`). The same step checks every datagram already queued for the
link again, under the new addresses: an IPv4 datagram whose source is no
longer one of IP's own addresses is removed before it reaches the
transmission boundary. The `{0, ...}` source of a host that is still
learning its address is kept, as `Sendable4` allows it.

IP's other configuration is trusted and does not change. The view is a list
of addresses, as core `Host4.own` holds them; `own_iff` states that IP's
addresses are exactly those of the view.

Results:
- `withView4_valid`: the new configuration is valid when the view's
  addresses may be assigned to an interface (`ViewValid`).
- `own_iff`, `local4_iff`: IP's own addresses are exactly the view.
- `queued_sources`: every IPv4 datagram still queued for the link has a source
  in the view, or the `{0, ...}` initialization source.
- `withdrawn_not_queued`: no queued datagram or ICMP message has an
  address the view no longer lists as its source.
- `withdrawn_not_sendable`: no later send from such an address is admitted.
- `takeView_storage`: the step never adds retained state.
-/

namespace IpSpec.AddressView

open FictionetSpec.Ip (byteAt natBytes)
open Interface (addr4 natBytes_addr4 addr4_head hostAddresses)

theorem natBytes4_length (n : Nat) : (natBytes 4 n).length = 4 := by
  simp [natBytes]

theorem addr4_natBytes (x : BitVec 32) : addr4 (natBytes 4 x.toNat) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have same := natBytes_addr4 (natBytes 4 x.toNat) (natBytes4_length _)
  simp only [addr4, FictionetSpec.Ip.beNat, natBytes, List.range_succ, List.range_zero,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, byteAt, BitVec.toNat_ofNat, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Nat.reducePow, Nat.reduceSub, Nat.zero_mul,
    Nat.zero_add, Option.getD_some, UInt8.toNat_ofNat'] at *
  omega

/-- IP's configuration with its own IPv4 addresses set to an owner's view. -/
def withView4 (cfg : Config) (view : List (BitVec 32)) : Config :=
  { cfg with local4 := fun a => a.length == 4 && view.contains (addr4 a) }

theorem local4_iff (cfg : Config) (view : List (BitVec 32)) (a : List UInt8)
    (h : a.length = 4) : (withView4 cfg view).local4 a = true ↔ addr4 a ∈ view := by
  simp [withView4, h]

/-- IP's own IPv4 addresses, as the protocol spec's host contracts read them,
are exactly the view. -/
theorem own_iff (cfg : Config) (view : List (BitVec 32)) (x : BitVec 32) :
    (hostAddresses (withView4 cfg view)).ownAddress x ↔ x ∈ view := by
  show (withView4 cfg view).local4 (natBytes 4 x.toNat) = true ↔ _
  rw [local4_iff cfg view _ (natBytes4_length _), addr4_natBytes]

/-- With core's host interface: IP's own addresses are the host's. -/
theorem host_own_iff (cfg : Config) (host : AddressesRoutes.Host4) (x : BitVec 32) :
    (hostAddresses (withView4 cfg host.own)).ownAddress x ↔ x ∈ host.own :=
  own_iff cfg host.own x

/-- Every address of the view may be assigned to the interface (RFC 1122
3.2.1.3): not `{0, ...}`, loopback, multicast or Class E, and not a broadcast
address of the connected networks. -/
def ViewValid (cfg : Config) (view : List (BitVec 32)) : Prop :=
  ∀ x ∈ view, x.toNat / 2 ^ 24 ≠ 0 ∧ x.toNat / 2 ^ 24 ≠ 127 ∧ x.toNat / 2 ^ 24 < 224 ∧
    cfg.broadcast4 (natBytes 4 x.toNat) = false

theorem withView4_valid {cfg : Config} {view : List (BitVec 32)} (valid : cfg.Valid)
    (assignable : ViewValid cfg view) : (withView4 cfg view).Valid :=
  { valid with
    local4 := by
      intro a own
      have length : a.length = 4 := by
        simp only [withView4, Bool.and_eq_true, beq_iff_eq] at own
        exact own.1
      have mem := (local4_iff cfg view a length).mp own
      obtain ⟨zero, loop, below, notBroadcast⟩ := assignable _ mem
      rw [addr4_head a length] at zero loop below
      rw [natBytes_addr4 a length] at notBroadcast
      exact ⟨length, zero, loop, below, notBroadcast⟩ }

/-! ## The queues, checked again -/

/-- A queued IPv4 datagram may still leave: its source is one of IP's own
addresses, or the `{0, ...}` source of a host learning its address (RFC 1122
3.2.1.3). Other datagrams are not IPv4 and are not affected. -/
def mayLeave4 (cfg : Config) (p : List UInt8) : Bool :=
  byteAt p 0 / 16 != 4 || cfg.local4 (source4 p) || thisNetwork4 (source4 p)

/-- The same rule for ICMP messages not yet encoded. -/
def mayLeaveIcmp4 (cfg : Config) (o : IcmpOutgoing) : Bool :=
  o.ipv6 || cfg.local4 o.source || thisNetwork4 o.source

/-- Check every queued datagram and ICMP message again. -/
def recheck4 (cfg : Config) (s : Machine) : Machine :=
  { s with
    transmitted := s.transmitted.filter (fun f => mayLeave4 cfg f.bytes)
    icmpTransmitted := s.icmpTransmitted.filter (mayLeaveIcmp4 cfg) }

/-- The composition's step after an owner call: IP's own IPv4 addresses
become the owner's view, and the queues are checked under them. IP then
takes its next message under the returned configuration. -/
def takeView (cfg : Config) (view : List (BitVec 32)) (s : Machine) : Config × Machine :=
  (withView4 cfg view, recheck4 (withView4 cfg view) s)

theorem queued_sources (cfg : Config) (view : List (BitVec 32)) (s : Machine)
    {f : Frame} (queued : f ∈ (takeView cfg view s).2.transmitted)
    (ipv4 : byteAt f.bytes 0 / 16 = 4) :
    ((source4 f.bytes).length = 4 ∧ addr4 (source4 f.bytes) ∈ view) ∨
      thisNetwork4 (source4 f.bytes) = true := by
  simp only [takeView, recheck4, List.mem_filter] at queued
  simp only [mayLeave4, ipv4, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at queued
  rcases queued.2 with own | zero
  · left
    simp only [withView4, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at own
    exact own
  · exact Or.inr zero

/-- RFC 2131 4.4.5, RFC 1122 3.2.1.3: once the view drops an address, no
IPv4 datagram or ICMP message queued for the link has it as its source. -/
theorem withdrawn_not_queued (cfg : Config) (view : List (BitVec 32)) (s : Machine)
    {x : BitVec 32} (gone : x ∉ view) (ordinary : x.toNat / 2 ^ 24 ≠ 0) :
    (∀ f ∈ (takeView cfg view s).2.transmitted, byteAt f.bytes 0 / 16 = 4 →
      source4 f.bytes ≠ natBytes 4 x.toNat) ∧
    (∀ o ∈ (takeView cfg view s).2.icmpTransmitted, o.ipv6 = false →
      o.source ≠ natBytes 4 x.toNat) := by
  have head : byteAt (natBytes 4 x.toNat) 0 = x.toNat / 2 ^ 24 := by
    rw [← addr4_head _ (natBytes4_length _), addr4_natBytes]
  have notZero : thisNetwork4 (natBytes 4 x.toNat) = false := by
    simp only [thisNetwork4, head, beq_eq_false_iff_ne]
    exact ordinary
  have notOwn : (withView4 cfg view).local4 (natBytes 4 x.toNat) = false := by
    cases own : (withView4 cfg view).local4 (natBytes 4 x.toNat)
    · rfl
    · rw [local4_iff cfg view _ (natBytes4_length _), addr4_natBytes] at own
      exact absurd own gone
  constructor
  · intro f queued ipv4 same
    simp only [takeView, recheck4, List.mem_filter] at queued
    simp only [mayLeave4, ipv4, same, notOwn, notZero, bne_self_eq_false, Bool.or_false] at queued
    exact Bool.false_ne_true queued.2
  · intro o queued v4 same
    simp only [takeView, recheck4, List.mem_filter] at queued
    simp only [mayLeaveIcmp4, v4, same, notOwn, notZero, Bool.or_false] at queued
    exact Bool.false_ne_true queued.2

/-- RFC 2131 4.4.5, RFC 1122 3.2.1.3: after the step, IP admits no send whose
source is an address the view no longer lists. -/
theorem withdrawn_not_sendable (cfg : Config) (view : List (BitVec 32)) (s : Machine)
    {x : BitVec 32} (gone : x ∉ view) (ordinary : x.toNat / 2 ^ 24 ≠ 0)
    (req : Send) (from_x : req.source = natBytes 4 x.toNat) :
    ¬ Sendable4 (takeView cfg view s).1 s req := by
  intro sendable
  have head : byteAt (natBytes 4 x.toNat) 0 = x.toNat / 2 ^ 24 := by
    rw [← addr4_head _ (natBytes4_length _), addr4_natBytes]
  have notZero : thisNetwork4 (natBytes 4 x.toNat) = false := by
    simp only [thisNetwork4, head, beq_eq_false_iff_ne]
    exact ordinary
  have own := sendable.2.2.2.1
  simp only [takeView, from_x, notZero, Bool.and_false, Bool.or_false] at own
  rw [local4_iff cfg view _ (natBytes4_length _), addr4_natBytes] at own
  exact gone own

theorem storage_filter {α : Type} (size : α → Nat) (p : α → Bool) (xs : List α) :
    storageList size (xs.filter p) ≤ storageList size xs := by
  induction xs with
  | nil => simp [storageList]
  | cons x rest ih =>
    simp only [storageList, List.filter_cons, List.map_cons, List.sum_cons] at *
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

/-- The step only removes queued items; it never adds retained state. -/
theorem takeView_storage (cfg : Config) (view : List (BitVec 32)) (s : Machine) :
    (takeView cfg view s).2.storage ≤ s.storage := by
  have t := storage_filter (fun f : Frame => f.nextHop.length + f.bytes.length)
    (fun f => mayLeave4 (withView4 cfg view) f.bytes) s.transmitted
  have i := storage_filter IcmpOutgoing.storage (mayLeaveIcmp4 (withView4 cfg view))
    s.icmpTransmitted
  simp only [takeView, recheck4, Machine.storage]
  omega

#print axioms addr4_natBytes
#print axioms local4_iff
#print axioms own_iff
#print axioms host_own_iff
#print axioms withView4_valid
#print axioms queued_sources
#print axioms withdrawn_not_queued
#print axioms withdrawn_not_sendable
#print axioms takeView_storage

end IpSpec.AddressView
