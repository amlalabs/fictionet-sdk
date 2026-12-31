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
    {s : Udp UM U P Rows Addr} {i : Usize} {m m' : Meta} {a a' : Bool} (one : Verdict mem s i m a)
    (two : Verdict mem s i m' a') : m' = m ∧ a' = a := by
  cases one <;> cases two <;> simp_all

/-- A verdict is on the head. -/
theorem udpVerdict_first {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m : Meta} {held : Bool} (verdict : Verdict mem s i m held) :
    Udp.first_copy mem s i = ok (some m) := by
  cases verdict <;> assumption

/-- What a native run did with the head `m`: its source is looked up, and it is dropped
unless the host holds it; its row is checked again. -/
theorem udp_unsendable_head {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta} (first : Udp.first_copy mem s i = ok (some m))
    (run : Udp.unsendable mem s i = ok (p, s')) :
    ∃ held mid rows', p = answerOf i m held ∧ Verdict mem s i m held ∧
      Dropped mem s i held mid ∧ Rechecked mem mid i rows' ∧ s' = { mid with rows := rows' } := by
  cases unsendable_to_run mem run with
  | empty none_ => cases Library.ok_inj (none_.symm.trans first)
  | checked verdict drop recheck =>
    obtain rfl := Option.some.inj (Library.ok_inj ((udpVerdict_first verdict).symm.trans first))
    exact ⟨_, _, _, rfl, verdict, drop, recheck, rfl⟩

/-- What a native run did with a head whose source the host does not hold. -/
theorem udp_unsendable_dropped {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta}
    (verdict : Verdict mem s i m false)
    (run : Udp.unsendable mem s i = ok (p, s')) :
    p = answerOf i m false ∧ ∃ mid rows', Udp.refuse mem s i = ok mid ∧ Rechecked mem mid i rows' ∧
      s' = { mid with rows := rows' } := by
  obtain ⟨_, mid, rows', rfl, other, drop, recheck, rfl⟩ := udp_unsendable_head (udpVerdict_first verdict) run
  obtain ⟨_, rfl⟩ := udpVerdict_unique verdict other
  cases drop with
  | dropped refuse => exact ⟨rfl, _, _, refuse, recheck, rfl⟩

end UdpLayerTop
