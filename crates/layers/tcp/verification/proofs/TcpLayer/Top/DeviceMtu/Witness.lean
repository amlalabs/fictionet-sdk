import TcpLayer.Top.DeviceMtu.OpenActive

/-! A numerical coexistence witness for two native TCP rows after an MTU reduction. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpDeviceMtu

/-- Starting with a live 1460-byte row at device MTU 1500, the native MTU write
and a legal IPv4 active OPEN of a distinct closed slot keep the old row
verbatim and add a SYN-SENT row with receive MSS 536. Both rows are seated in
the returned state, whose OPEN history is recorded at the new MTU. -/
theorem TcpEventMtuOpenRel.step_open_active_ipv4_1500_to_576
    {M B G C O : Type} {mem : memory.Memory M B G C O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {initMtu src dst : U32} {s configured : Tcp M B G C O}
    {dynLog : List TcpDynamicMtuEv} {history : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog history)
    (oldMtu : effectiveMtu initMtu dynLog = 1500#u32)
    (write : Tcp.set_device_mtu mem s 576#u32 = ok configured)
    {oldSlot newSlot : Usize} {oldRow fresh : conn.Conn B G}
    (distinct : oldSlot ≠ newSlot) (oldSeated : SlotSome mem s oldSlot oldRow)
    (oldLive : oldRow.incarnation.state ≠ .Closed)
    (oldMss : oldRow.incarnation.agreed.receive_mss = 1460#u64)
    (freshSeated : SlotSome mem s newSlot fresh)
    (memory : Tcp.has_memory mem configured newSlot = ok true)
    (closed : fresh.state = .Closed) (noReset : fresh.reset = conn.Reset.None)
    (generation : configured.generation ≠ core.num.U64.MAX)
    (reports : fresh.reports.pending = false)
    {la ra : addresses.Address} {lp rp : U16} {now : U64} {data : Slice U8}
    (network : network_of la ra = ok (some (.V4 src dst)))
    (port : lp ≠ 0#u16)
    (free : Tcp.ends_in_use mem configured newSlot
      { network := .V4 src dst, local_port := lp, remote_port := rp } = ok false)
    (refusal : user.Conn.open_active_refusal fresh
      { network := .V4 src dst, local_port := lp, remote_port := rp } = ok none)
    (none_ : Tcp.resets_first mem configured newSlot
      { network := .V4 src dst, local_port := lp, remote_port := rp } = ok 0#usize) :
    s.device_mtu = 1500#u32 ∧
    ∃ g newRow next ev,
      Tcp.host_call mem configured now (.OpenActive newSlot la lp ra rp) =
        ok (.Named { row := newSlot, generation := g }, next) ∧
      next.device_mtu = 576#u32 ∧
      SlotSome mem next oldSlot oldRow ∧ oldRow.incarnation.state ≠ .Closed ∧
      oldRow.incarnation.agreed.receive_mss = 1460#u64 ∧
      SlotSome mem next newSlot newRow ∧ newRow.incarnation.state = .SynSent ∧
      newRow.incarnation.agreed.receive_mss = 536#u64 ∧
      TcpEventMtuOpenRel mem laws config key cookieKey initMtu next
        (dynLog ++ [.setDeviceMtu 576#u32, .settle (.base ev)])
        (history ++ [.above (.call (.inl (.OpenActive newSlot la lp ra rp, data))),
          .up (.answer (.inl (.Named { row := newSlot, generation := g }, [])))]) := by
  obtain ⟨_, valid576, _, mss576, _, _⟩ := fixed_mtu_receive_mss_mismatch src dst 0#usize key
  have changed := rel.set_device_mtu valid576 write
  have current : effectiveMtu initMtu (dynLog ++ [.setDeviceMtu 576#u32]) = 576#u32 := by simp
  have positive : 0 < (TcpEffect.deviceMss (.V4 src dst) (effectiveMtu initMtu
      (dynLog ++ [.setDeviceMtu 576#u32]))).val := by rw [current, mss576]; decide
  have newSeated := (tcp_set_device_mtu_slotSome_iff write newSlot fresh).2 freshSeated
  obtain ⟨g, newRow, next, ev, native, mtu, seated, syn, _, mss, _, _, _, preserved, recorded, _⟩ :=
    changed.step_open_active now newSlot la lp ra rp data (.V4 src dst) fresh network port trivial positive
      newSeated memory closed noReset generation reports free refusal none_
  have oldKept := (preserved oldSlot oldRow distinct).2 ((tcp_set_device_mtu_slotSome_iff write oldSlot oldRow).2 oldSeated)
  refine ⟨?_, g, newRow, next, ev, native, mtu.trans current, oldKept, oldLive, oldMss,
    seated, syn, mss.trans (by rw [current, mss576]), ?_⟩
  · exact rel.clock_inv.device_mtu_eq.trans oldMtu
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using recorded

#print axioms TcpEventMtuOpenRel.step_open_active_ipv4_1500_to_576

end TcpDeviceMtu
