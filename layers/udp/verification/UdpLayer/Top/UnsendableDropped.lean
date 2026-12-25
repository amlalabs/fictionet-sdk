import UdpLayer.Effect.Unsendable

/-! # A head that can never go leaves through `unsendable`

Native code has one verdict on the first datagram of a row. When its source is
not held and it waits for no address, the datagram is taken off, the row is
checked again, and the refusal is the answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

/-- Native code has one verdict on a head. -/
theorem udpVerdict_unique {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {m m' : Meta} {a b c a' b' c' : Bool} (one : Verdict mem s i m a b c)
    (two : Verdict mem s i m' a' b' c') : m' = m ∧ a' = a ∧ b' = b ∧ c' = c := by
  cases one <;> cases two <;> simp_all

/-- `unsendable` finds a datagram at the head of the socket, or it answers nothing and changes nothing. -/
theorem udp_unsendable_head_or_nothing {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {now : U64} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} (run : Udp.unsendable mem s i now = ok (p, s')) :
    (∃ m, Udp.first_copy mem s i = ok (some m)) ∨
      Udp.first_copy mem s i = ok none ∧ p = .Nothing ∧ s' = s := by
  cases unsendable_to_run mem run with
  | empty none_ => exact .inr ⟨none_, rfl, rfl⟩
  | deferred verdict _ =>
    cases verdict with
    | specified first _ _ _ _ => exact .inl ⟨_, first⟩
  | checked verdict _ _ =>
    cases verdict with
    | unspecified first _ _ | specified first _ _ _ _ => exact .inl ⟨_, first⟩

/-- What a native run did with the head `m`: it waits for an address and its socket is
deferred, or it was looked at, and its row is checked again. -/
theorem udp_unsendable_head {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {now : U64} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta} (first : Udp.first_copy mem s i = ok (some m))
    (run : Udp.unsendable mem s i now = ok (p, s')) :
    (p = .Nothing ∧ ∃ held notLocal, Verdict mem s i m held true notLocal ∧
      Udp.deferred_chosen mem { s with chosen := i } now = ok s') ∨
    ∃ held notLocal mid rows', p = answerOf i m held notLocal ∧ Verdict mem s i m held false notLocal ∧
      Dropped mem s i held mid ∧ Rechecked mem mid i rows' ∧ s' = { mid with rows := rows' } := by
  have same_ : ∀ {m' held waits notLocal}, Verdict mem s i m' held waits notLocal → m' = m := by
    intro m' held waits notLocal verdict
    cases verdict with
    | unspecified first' _ _ | specified first' _ _ _ _ =>
      exact Option.some.inj (Library.ok_inj (first'.symm.trans first))
  cases unsendable_to_run mem run with
  | empty none_ => cases Library.ok_inj (none_.symm.trans first)
  | deferred verdict put => obtain rfl := same_ verdict; exact .inl ⟨rfl, _, _, verdict, put⟩
  | checked verdict drop recheck =>
    obtain rfl := same_ verdict; exact .inr ⟨_, _, _, _, rfl, verdict, drop, recheck, rfl⟩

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

/-- What a native run did with a head that can never go. -/
theorem udp_unsendable_dropped {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s s' : Udp UM U P Rows Addr} {i : Usize} {now : U64} {p : layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)} {m : Meta} {notLocal : Bool}
    (verdict : Verdict mem s i m false false notLocal)
    (run : Udp.unsendable mem s i now = ok (p, s')) :
    p = answerOf i m false notLocal ∧ ∃ mid rows', Udp.refuse mem s i = ok mid ∧ Rechecked mem mid i rows' ∧
      s' = { mid with rows := rows' } := by
  have first : Udp.first_copy mem s i = ok (some m) := by
    cases verdict with
    | unspecified first _ _ | specified first _ _ _ _ => exact first
  obtain ⟨_, _, _, other, _⟩ | ⟨_, _, mid, rows', rfl, other, drop, recheck, rfl⟩ := udp_unsendable_head first run
  · cases (udpVerdict_unique verdict other).2.2.1
  · obtain ⟨_, rfl, _, rfl⟩ := udpVerdict_unique verdict other
    cases drop with
    | dropped refuse => exact ⟨rfl, _, _, refuse, recheck, rfl⟩

end UdpLayerTop
