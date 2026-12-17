import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressIpClockArrive

/-! # The last IPv6 route through the receive loop and the pulls

Every frame the device hands in, every link notice, and the pulls after them
keep the static IPv6 routes, and keep the last route used or empty it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {kept : StackIpHost R MB}

theorem deliver_ip_packet_route6Kept {V : Type} (upperInst : Upper V)
    {ip ip' : StackDriven.IpState R MB} {u u' : V} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {ref : Option fictionet_interface_packets.Taken}
    (hDel : deliver_ip_packet upperInst ip u now packet = ok (ref, ip', u'))
    (hcur : Route6Kept kept ip.host) :
    Route6Kept kept ip'.host := by
  have hErrorTaken : ∀ {ip0 ip1 : StackDriven.IpState R MB} {u0 u1 : V},
      error_taken upperInst ip0 u0 now = ok (ip1, u1) →
      Route6Kept kept ip0.host → Route6Kept kept ip1.host := by
    intro ip0 ip1 u0 u1 het h0
    unfold error_taken at het
    obtain ⟨⟨o, _⟩, -, het⟩ := Library.bind_ok_inv het
    simp only [Std.uncurry_apply_pair] at het
    cases o with
    | none => cases (Library.ok_pair_inj het).1; exact h0
    | some tb =>
      obtain ⟨ip2, hptb, het⟩ := Library.bind_ok_inv het
      cases (Library.ok_pair_inj het).1
      exact ip_path_too_big_route6Kept hptb h0
  unfold deliver_ip_packet at hDel
  obtain ⟨⟨a, ip1⟩, harr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have h1le := ip_arrive_route6Kept harr hcur
  cases a with
  | Done =>
    obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1le
  | Refused _ =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1le
  | Up _ =>
    obtain ⟨err, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨⟨o, _⟩, -, hDel⟩ := Library.bind_ok_inv hDel
    simp only [Std.uncurry_apply_pair] at hDel
    obtain ⟨ip2, hans, hDel⟩ := Library.bind_ok_inv hDel
    have h2le : Route6Kept kept ip2.host := by
      unfold answer_ip_refusal at hans
      cases o with
      | none => cases Library.ok_inj hans; exact h1le
      | some why => exact ip_refused_route6Kept hans h1le
    cases err with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact h2le
    | true =>
      obtain ⟨⟨ip3, _⟩, het, hDel⟩ := Library.bind_ok_inv hDel
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact hErrorTaken het h2le
  | Held =>
    obtain ⟨⟨ip2, _⟩, hheld, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    unfold deliver_ip_held at hheld
    obtain ⟨_, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨_, ref1⟩, -, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨⟨ip3, _⟩, het, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨ip4, hrel, hheld⟩ := Library.bind_ok_inv hheld
    cases (Library.ok_pair_inj hheld).1
    exact ip_release_route6Kept hrel (hErrorTaken het h1le)

private theorem finish_ip_packet_route6Kept {V : Type} (upperInst : Upper V)
    {st st' : Stack R MB} {l : ArrayLink} {i : StackDriven.IpState R MB} {u u' : V}
    {ref : Option fictionet_interface_packets.Taken}
    (run : (do
        let (st1, u1) ← match ref with
          | none => ok ({ st with link := l, ip := i }, u)
          | some why => Stack.ip_refused upperInst { st with link := l, ip := i } u st.last_now why
        let st2 ← Stack.sync_link_due st1
        ok (st2, u1)) = ok (st', u'))
    (earlier : Route6Kept kept i.host) : Route6Kept kept st'.ip.host := by
  obtain ⟨⟨st1, _⟩, h1, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨st2, sync, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  rw [(sync_link_due_frame sync).2.1]
  cases ref with
  | none => cases (Library.ok_pair_inj h1).1; exact earlier
  | some why =>
    dsimp only at h1
    unfold Stack.ip_refused at h1
    iterate 2 obtain ⟨_, -, h1⟩ := Library.bind_ok_inv h1
    cases (Library.ok_pair_inj h1).1
    exact earlier

theorem deliver_frame_route6Kept {V : Type} (upperInst : Upper V)
    {st st' : Stack R MB} {u u' : V} {frame : Slice U8}
    (run : Stack.deliver_frame upperInst st u frame = ok (st', u'))
    (earlier : Route6Kept kept st.ip.host) : Route6Kept kept st'.ip.host := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, l⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨st1, _⟩, step, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨st2, sync, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).1
  rw [(sync_link_due_frame sync).2.1]
  cases a with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨i1, unblocked, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).1
    change Route6Kept kept i1.host
    rw [ip_unblocked_keeps_now unblocked]
    exact earlier
  | Held =>
    obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).1
    exact earlier
  | Refused _ => cases (Library.ok_pair_inj step).1; exact earlier
  | Up pkt =>
    obtain ⟨⟨o, ip1, u1⟩, delivered, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have next := deliver_ip_packet_route6Kept upperInst delivered earlier
    cases o with
    | none => cases (Library.ok_pair_inj step).1; exact next
    | some why =>
      dsimp only at step
      unfold Stack.ip_refused at step
      iterate 2 obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).1
      exact next

private theorem deliver_frame_eth_route6Kept {V : Type} (upperInst : Upper V)
    {st st' : Stack R MB} {u u' : V} {frame : Slice U8}
    (run : Stack.deliver_frame_eth upperInst st u frame = ok (st', u'))
    (earlier : Route6Kept kept st.ip.host) : Route6Kept kept st'.ip.host := by
  unfold Stack.deliver_frame_eth at run
  dsimp only at run
  split at run
  · split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · iterate 20 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        split at run
        · iterate 2 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o, ip1, u1⟩, delivered, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          exact finish_ip_packet_route6Kept upperInst run
            (deliver_ip_packet_route6Kept upperInst delivered earlier)
        · exact deliver_frame_route6Kept upperInst run earlier
      · exact deliver_frame_route6Kept upperInst run earlier
    · exact deliver_frame_route6Kept upperInst run earlier
  · exact deliver_frame_route6Kept upperInst run earlier

private theorem deliver_frame_ip_route6Kept {V : Type} (upperInst : Upper V)
    {st st' : Stack R MB} {u u' : V} {frame : Slice U8}
    (run : Stack.deliver_frame_ip upperInst st u frame = ok (st', u'))
    (earlier : Route6Kept kept st.ip.host) : Route6Kept kept st'.ip.host := by
  unfold Stack.deliver_frame_ip at run
  obtain ⟨empty, -, run⟩ := Library.bind_ok_inv run
  cases empty with
  | true => exact deliver_frame_route6Kept upperInst run earlier
  | false =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · iterate 2 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨o, ip1, u1⟩, delivered, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        exact finish_ip_packet_route6Kept upperInst run
          (deliver_ip_packet_route6Kept upperInst delivered earlier)
      · exact deliver_frame_route6Kept upperInst run earlier
    · exact deliver_frame_route6Kept upperInst run earlier

/-- The receive loop of a poll, for either medium and while acquiring. -/
theorem receive_frames_route6Kept (isIp acquiring : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s ts dev ss =
      ok (received, s', dev', ss'))
    (earlier : Route6Kept kept s.stack.ip.host) : Route6Kept kept s'.stack.ip.host := by
  have loop := (receive_frames_loop_iff isIp acquiring driver tcp udp ts s dev ss false
    (received, s', dev', ss')).mp run
  suffices ∀ {s0 : iface.InterfaceOf R MB} {d0 ss0 rec0 res},
      ReceiveLoopRun isIp acquiring driver tcp udp ts s0 d0 ss0 rec0 res →
      Route6Kept kept s0.stack.ip.host → Route6Kept kept res.2.1.stack.ip.host from this loop earlier
  intro s0 d0 ss0 rec0 res loop
  induction loop with
  | stop _ => exact id
  | step _ delivered _ _ ih =>
    intro before
    refine ih ?_
    unfold deliverForBranch at delivered
    cases acquiring with
    | true => exact deliver_frame_route6Kept (socketUpper tcp udp) delivered before
    | false =>
      cases isIp with
      | true => exact deliver_frame_ip_route6Kept (socketUpper tcp udp) delivered before
      | false => exact deliver_frame_eth_route6Kept (socketUpper tcp udp) delivered before

private theorem drain_link_up_route6Kept {V : Type} (upperInst : Upper V)
    {st st' : Stack R MB} {u u' : V}
    (run : Stack.drain_link_up upperInst st u = ok (st', u'))
    (earlier : Route6Kept kept st.ip.host) : Route6Kept kept st'.ip.host := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨lFin, iFin, uFin⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  rw [(sync_link_due_frame sync).2.1]
  have loop := (StackEffect.drain_link_up_loop_iff upperInst st.link st.ip u st.last_now
    (lFin, iFin, uFin)).mp loop
  suffices ∀ {l0 : ArrayLink} {i0 : StackDriven.IpState R MB} {u0 : V}
      {res : ArrayLink × StackDriven.IpState R MB × V},
      StackEffect.DrainRun upperInst st.last_now l0 i0 u0 res →
      Route6Kept kept i0.host → Route6Kept kept res.2.1.host from this loop earlier
  intro l0 i0 u0 res loop
  induction loop with
  | stop _ => exact id
  | taken _ _ _ ih => exact ih
  | up _ taken read _ _ _ ih =>
    intro before
    refine ih ?_
    rw [ip_take_failed_v6_keeps_now read]
    exact ip_arrive_route6Kept (deliver_link_up_notice_true_to_arrive taken) before

/-- The pulls of a poll: the link's notices, then the copied addresses. -/
theorem pull_phase_route6Kept
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {udpEmpty : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', ss'))
    (earlier : Route6Kept kept s.stack.ip.host) : Route6Kept kept s'.stack.ip.host := by
  unfold iface.InterfaceOf.pull_phase at run
  obtain ⟨⟨changed, st1, ss1⟩, pulled, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have next : Route6Kept kept st1.ip.host := by
    rw [poll_maintenance_now_eq] at pulled
    obtain ⟨⟨lower, _⟩, drain, pulled⟩ := Library.bind_ok_inv pulled
    obtain ⟨_, -, pulled⟩ := Library.bind_ok_inv pulled
    obtain ⟨⟨_, synced⟩, sync, pulled⟩ := Library.bind_ok_inv pulled
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj pulled)
    have drained : Route6Kept kept lower.ip.host := by
      split at drain
      · exact drain_link_up_route6Kept (socketUpper tcp udp) drain earlier
      · obtain ⟨rfl, -⟩ := Library.ok_pair_inj drain
        exact earlier
    unfold Stack.sync6 at sync
    obtain ⟨_, -, sync⟩ := Library.bind_ok_inv sync
    split at sync
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj sync; exact drained
    · obtain ⟨_, copied, sync⟩ := Library.bind_ok_inv sync
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj sync
      rw [(copied_preserves_layers copied).2.1]
      exact drained
  cases changed with
  | false => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run); exact next
  | true =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run); exact next
    | true =>
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
      exact next

end StackGlue.Poll
