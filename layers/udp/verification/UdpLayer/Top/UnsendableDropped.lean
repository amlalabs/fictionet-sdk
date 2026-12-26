import UdpLayer.Effect.Check
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Rfc.Sendable

/-! # A head that cannot go leaves through `unsendable`

Native code has one verdict on the first datagram of a row. When its source is
not held, the datagram is taken off, the row is checked again, and the refusal is
the answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

/-- Native code has one verdict on a head. -/
theorem udpVerdict_unique {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m m' : Meta} {a b a' b' : Bool} (one : Verdict mem s i m a b)
    (two : Verdict mem s i m' a' b') : m' = m ∧ a' = a ∧ b' = b := by
  cases one <;> cases two <;> simp_all

/-- The verdict on a head whose source is named and of its destination's family: whether the host
holds the source, and whether the datagram fits. -/
theorem udpVerdict_named {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m : Meta} {held fits : Bool}
    (first : Udp.first_copy mem s i = ok (some m)) (named : unspecified_source mem m s.bootstrap = ok false)
    (family : same_family m.local m.remote = ok true) (lookup : Udp.held_source mem s m = ok held)
    (size : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) : Verdict mem s i m held fits := by
  have one : oneFamily m = true := Library.ok_inj ((same_family_eq m).symm.trans family)
  simpa [one] using Verdict.specified first named lookup size

/-- Native code has a verdict on every head, once the host's addresses read. -/
theorem udpVerdict_returns {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m : Meta} {a : UdpEffect.AddressLists} {unspecified : Bool}
    (addresses : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (first : Udp.first_copy mem s i = ok (some m))
    (source : unspecified_source mem m s.bootstrap = ok unspecified) :
    ∃ held notLocal, Verdict mem s i m held notLocal := by
  obtain ⟨fits, size, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  cases unspecified with
  | true => exact ⟨_, _, .unspecified first source size⟩
  | false =>
    obtain ⟨held, lookup⟩ : ∃ held, Udp.held_source mem s m = ok held := by
      unfold Udp.held_source
      rw [same_family_eq, Std.bind_ok, UdpEffect.check_eq addresses, Std.bind_ok, size]
      cases UdpEffect.checkOf s.source4 s.source6 a m.local <;> simp
    exact ⟨_, _, .specified first source lookup size⟩

/-- A verdict is on the head. -/
theorem udpVerdict_first {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m : Meta} {held notLocal : Bool} (verdict : Verdict mem s i m held notLocal) :
    Udp.first_copy mem s i = ok (some m) := by
  cases verdict <;> assumption

/-- `unsendable` finds a datagram at the head of the socket, or it answers nothing and changes nothing. -/
theorem udp_unsendable_head_or_nothing {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} (run : Udp.unsendable mem s i = ok (p, s')) :
    (∃ m, Udp.first_copy mem s i = ok (some m)) ∨
      Udp.first_copy mem s i = ok none ∧ p = .Nothing ∧ s' = s := by
  cases unsendable_to_run mem run with
  | empty none_ => exact .inr ⟨none_, rfl, rfl⟩
  | checked verdict _ _ => exact .inl ⟨_, udpVerdict_first verdict⟩

/-- What a native run did with the head `m`: its source is looked up, and it is dropped
unless the host holds it; its row is checked again. -/
theorem udp_unsendable_head {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta} (first : Udp.first_copy mem s i = ok (some m))
    (run : Udp.unsendable mem s i = ok (p, s')) :
    ∃ held notLocal mid rows', p = answerOf i m held notLocal ∧ Verdict mem s i m held notLocal ∧
      Dropped mem s i held mid ∧ Rechecked mem mid i rows' ∧ s' = { mid with rows := rows' } := by
  cases unsendable_to_run mem run with
  | empty none_ => cases Library.ok_inj (none_.symm.trans first)
  | checked verdict drop recheck =>
    obtain rfl := Option.some.inj (Library.ok_inj ((udpVerdict_first verdict).symm.trans first))
    exact ⟨_, _, _, _, rfl, verdict, drop, recheck, rfl⟩

/-- `queue_failed_v6` changes nothing, or takes the first datagram of one socket whose lookup failed and keeps its
refusal. -/
theorem udp_queue_failed_v6 {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} (run : Udp.queue_failed_v6 mem s = ok s') :
    s' = s ∨ ∃ at_ sock popped, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) ∧
      sock.tx.len ≠ 0#usize ∧ Udp.refuse mem s at_ = ok popped ∧
      s' = { popped with send_error := some .AddressUnreachable6, send_error_at := at_ } := by
  obtain ⟨_, effect⟩ := queue_failed_v6_run mem run
  cases effect with
  | unchanged => exact .inl rfl
  | queued _ read _ waits drop => exact .inr ⟨_, _, _, read, waits, drop, rfl⟩

/-- What a native run did with a head whose source the host does not hold. -/
theorem udp_unsendable_dropped {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta} {notLocal : Bool}
    (verdict : Verdict mem s i m false notLocal)
    (run : Udp.unsendable mem s i = ok (p, s')) :
    p = answerOf i m false notLocal ∧ ∃ mid rows', Udp.refuse mem s i = ok mid ∧ Rechecked mem mid i rows' ∧
      s' = { mid with rows := rows' } := by
  obtain ⟨_, _, mid, rows', rfl, other, drop, recheck, rfl⟩ := udp_unsendable_head (udpVerdict_first verdict) run
  obtain ⟨_, rfl, rfl⟩ := udpVerdict_unique verdict other
  cases drop with
  | dropped refuse => exact ⟨rfl, _, _, refuse, recheck, rfl⟩

end UdpLayerTop
