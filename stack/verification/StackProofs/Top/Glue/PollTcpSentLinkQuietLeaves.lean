import StackProofs.Top.Glue.PollTcpSentLinkSending6Fields
import StackProofs.Top.Glue.PollTcpSentLinkPrepareTransfer

/-! Native TCP `.Sent` Link quietness and fixed-point transfer leaves on
both BareIp and Ethernet, plus the sharp clock-ceiling counterexample witness
for Ethernet IPv6 `Stale → Delay` at `U64.max - 1`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-! ## Section 3: Native TCP `.Sent` step Link leaves (both media) -/

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- On Bare IP (`isIp = true`), a native TCP `.Sent` step leaves `stack.link`,
`stack.link_due`, and `stack.last_now` completely unchanged. -/
theorem tcp_step_sent_bareIp_link_eq (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.link = s.stack.link ∧
      s'.stack.link_due = s.stack.link_due ∧
      s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases tis with
  | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; cases step.1
  | Emit plan =>
    have hst1 : st1.link = s.stack.link ∧ st1.link_due = s.stack.link_due ∧ st1.last_now = s.stack.last_now := by
      unfold tx.Stack.prepare_tcp_ip at hprep
      obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [Std.uncurry_apply_pair] at hprep
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      | some _ =>
        obtain ⟨sending, _, hprep⟩ := Library.bind_ok_inv hprep
        cases sending with
        | Now _ => pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨-, rfl, -⟩ := hprep; exact ⟨rfl, rfl, rfl⟩
        | Later => pop hprep; pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        | Never _ => pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have hsent : sent = true ∧ s'.stack = st2 := by
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step; cases step.1
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, rfl, -⟩ := step; exact ⟨rfl, rfl⟩
    unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
    obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
    cases obuf with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hsend; rw [hsent.1] at hsend; cases hsend.1
    | some _ =>
      obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend; pop hsend
      simp only [ok.injEq, Prod.mk.injEq] at hsend
      obtain ⟨-, rfl, -⟩ := hsend
      rw [hsent.2]
      unfold tx.Stack.emit_tcp_ip at hemit; dsimp only at hemit
      split at hemit
      · pop2 hemit; split at hemit
        · pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit
          simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1
        · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1
      · simp only [ok.injEq, Prod.mk.injEq] at hemit; obtain ⟨rfl, -⟩ := hemit; exact hst1

/-- On Bare IP (`isIp = true`), raw `Link.prepare` fixed-point transfers
unconditionally across a native TCP `.Sent` step. -/
theorem tcp_step_sent_bareIp_keeps_link_prepare_none (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {tick : U64}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (hprep : linkTakes.LayerInst.prepare s.stack.link tick = ok (none, s.stack.link)) :
    linkTakes.LayerInst.prepare s'.stack.link tick = ok (none, s'.stack.link) := by
  obtain ⟨hl, -, -⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
  rw [hl]; exact hprep

/-- Unpack an Ethernet TCP `.Sent` step into its Link transition: `send_to`
(`neighbour_hint` only), followed by either unchanged Link (`.V4` or short-buf
fallback) or `Link.wrap_resolved` + `Stack.sync_link_due` (`.V6`). -/
private theorem tcp_step_sent_eth_link_decomp (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧
    ∃ l1 : StackDriven.LinkState,
      l1 = { s.stack.link with neighbour_hint := l1.neighbour_hint } ∧
      ((s'.stack.link = l1 ∧ s'.stack.link_due = s.stack.link_due) ∨
        ∃ (plan : tx.EthPlan) (a : Std.Array U8 16#usize) (buf out' : Slice U8),
          plan.link_request.next_hop = .V6 a ∧
          Link.wrap_resolved linkMem l1 s.stack.last_now plan.link_request plan.mac buf =
            ok (s'.stack.link, out') ∧
          s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val) := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases tes with
  | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; cases step.1
  | Emit plan =>
    have hst1 : st1.last_now = s.stack.last_now ∧ st1.link_due = s.stack.link_due ∧
        st1.link = { s.stack.link with neighbour_hint := st1.link.neighbour_hint } := by
      unfold tx.Stack.prepare_tcp_eth at hprep
      obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [Std.uncurry_apply_pair] at hprep
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      | some _ =>
        obtain ⟨sending, _, hprep⟩ := Library.bind_ok_inv hprep
        cases sending with
        | Later => pop hprep; pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        | Never _ => pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        | Now _ =>
          obtain ⟨⟨st_to, l1⟩, hto, hprep⟩ := Library.bind_ok_inv hprep
          simp only [Std.uncurry_apply_pair] at hprep
          cases st_to with
          | Later => pop2 hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
          | Never _ => pop hprep; pop hprep; simp only [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
          | Now _ =>
            pop hprep; pop hprep
            split at hprep <;>
              (simp only [ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨-, rfl, -⟩ := hprep
               exact ⟨rfl, rfl, link_send_to_only_neighbour_hint hto⟩)
    obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    have hsent : sent = true ∧ s'.stack = st2 := by
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step; cases step.1
      | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨rfl, rfl⟩
    unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
    obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
    cases obuf with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hsend; rw [hsent.1] at hsend; cases hsend.1
    | some _ =>
      obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
      simp only [Std.uncurry_apply_pair] at hsend; pop hsend
      simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -⟩ := hsend
      rw [hsent.2]
      unfold tx.Stack.emit_tcp_eth at hemit; dsimp +zetaHave only at hemit
      split at hemit
      · pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit; pop2 hemit
        obtain ⟨⟨mid, _⟩, haddr, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        have hend : st3.link = mid.link ∧ st3.link_due = mid.link_due ∧ st3.last_now = mid.last_now := by
          split at hemit
          · pop2 hemit; pop hemit; cases (Library.ok_pair_inj hemit).1; exact ⟨rfl, rfl, rfl⟩
          · cases (Library.ok_pair_inj hemit).1; exact ⟨rfl, rfl, rfl⟩
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
          pop2 haddr; pop haddr; pop haddr
          cases (Library.ok_pair_inj haddr).1
          exact ⟨hend.2.2.trans hst1.1, st1.link, hst1.2.2, Or.inl ⟨hend.1, hend.2.1.trans hst1.2.1⟩⟩
        | V6 a =>
          rw [hnh] at haddr
          obtain ⟨⟨s4, _⟩, _, haddr⟩ := Library.bind_ok_inv haddr
          simp only [Std.uncurry_apply_pair] at haddr
          obtain ⟨⟨l2, out2⟩, hwrap, haddr⟩ := Library.bind_ok_inv haddr
          simp only [Std.uncurry_apply_pair] at haddr
          obtain ⟨s2, hsync, haddr⟩ := Library.bind_ok_inv haddr
          obtain ⟨_, hdue⟩ := sync_link_due_preserves hsync
          have hs2Fields : s2.link = l2 ∧ s2.last_now = st1.last_now := by
            rw [StackEffect.sync_link_due_eq] at hsync
            split at hsync <;> (cases Library.ok_inj hsync; exact ⟨rfl, rfl⟩)
          cases (Library.ok_pair_inj haddr).1
          refine ⟨hend.2.2.trans (hs2Fields.2.trans hst1.1), st1.link, hst1.2.2, Or.inr ?_⟩
          have hwrap' : Link.wrap_resolved linkMem st1.link s.stack.last_now plan.link_request plan.mac s4 = ok (st3.link, out2) := by
            rw [hend.1, hs2Fields.1, ← hst1.1]; exact hwrap
          exact ⟨plan, a, s4, out2, hnh, hwrap', by rw [hend.2.1, hend.1]; exact hdue⟩
      · cases (Library.ok_pair_inj hemit).1
        exact ⟨hst1.1, st1.link, hst1.2.2, Or.inl ⟨rfl, hst1.2.1⟩⟩

/-- Both BareIp and Ethernet native TCP `.Sent` steps preserve
`LinkSettledQuietAt`, `last_now`, and `link_due = min link.due link.arp_due`
whenever `s.stack.last_now.val < U64.max - 1`. -/
theorem tcp_step_sent_keeps_linkSettledQuietAt (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (hq : LinkSettledQuietAt s.stack.link s.stack.last_now)
    (hdue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (hlt : s.stack.last_now.val < U64.max - 1) :
    LinkSettledQuietAt s'.stack.link s'.stack.last_now ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val := by
  cases isIp with
  | true =>
    obtain ⟨hl, hd, hn⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
    rw [hl, hd, hn]; exact ⟨hq, rfl, hdue⟩
  | false =>
    obtain ⟨hn, l1, hl1, hcase⟩ := tcp_step_sent_eth_link_decomp driver tcp udp step
    have hq1 : LinkSettledQuietAt l1 s.stack.last_now := by
      have hde : Link.deferred_now linkMem l1 = Link.deferred_now linkMem s.stack.link := by
        unfold Link.deferred_now; rw [hl1]
      exact ⟨by rw [hl1]; exact hq.clock, by rw [hl1]; exact hq.ndFuture,
        by rw [hl1]; exact hq.empty,
        hq.arpQuiet.imp (by rw [hl1]; exact id) (by rw [hde]; exact id)⟩
    rcases hcase with ⟨hlEq, hdEq⟩ | ⟨plan, a, buf, out', _, hwrap, hdue'⟩
    · refine ⟨by rw [hlEq, hn]; exact hq1, hn, ?_⟩
      rw [hlEq, hdEq, hl1]; exact hdue
    · have hcallLt : (Machines.callNow s.stack.last_now).val < U64.max - 1 := by
        rw [Machines.callNow_val]; omega
      have hq' := link_wrap_resolved_keeps_settled_quiet hwrap hq1 (fun _ _ => hcallLt)
      exact ⟨by rw [hn]; exact hq', hn, hdue'⟩

/-- Direct raw `Link.prepare = ok (none, ·)` transfer across a native TCP `.Sent`
step on either medium (including `Link.request_header = ok (none, ·)`). -/
theorem tcp_step_sent_keeps_link_prepare_none (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (hnd : s.stack.link.now < s.stack.link.due)
    (hempty : s.stack.link.owed_len = 0#usize)
    (hclk : s.stack.link.now.val ≤ s.stack.last_now.val)
    (hlt : s.stack.last_now.val < U64.max - 1)
    (hprep : linkTakes.LayerInst.prepare s.stack.link s.stack.last_now = ok (none, s.stack.link)) :
    linkTakes.LayerInst.prepare s'.stack.link s'.stack.last_now = ok (none, s'.stack.link) ∧
      s'.stack.last_now = s.stack.last_now := by
  cases isIp with
  | true =>
    obtain ⟨hl, -, hn⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
    rw [hl, hn]; exact ⟨hprep, rfl⟩
  | false =>
    obtain ⟨hn, l1, hl1, hcase⟩ := tcp_step_sent_eth_link_decomp driver tcp udp step
    have hq1 : LinkQuietFields s.stack.link l1 := by
      rw [hl1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hnd1 : l1.now < l1.due := by rw [hl1]; exact hnd
    have hprep1 := link_prepare_none_of_quiet_fields hq1 hnd hnd1 hempty hprep
    rcases hcase with ⟨hlEq, _⟩ | ⟨plan, a, buf, out', _, hwrap, _⟩
    · rw [hlEq, hn]; exact ⟨hprep1, rfl⟩
    · have hprep2 := link_wrap_resolved_keeps_prepare_none_of_ndFuture_empty hwrap hnd1
        (by rw [hl1]; exact hempty) (by rw [hl1]; exact hclk) hlt hprep1
      rw [hn]; exact ⟨hprep2, rfl⟩

/-- Both media preserve `tx.Stack.needs_link_drain = ok false` and settled Link
clock across a native TCP `.Sent` step whenever `s.stack.last_now.val < U64.max - 1`. -/
theorem tcp_step_sent_keeps_needs_link_drain_false (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set'))
    (hr : LowerStackReady s.stack)
    (hidle : tx.Stack.needs_link_drain s.stack = ok false)
    (hclk : s.stack.link.now = Machines.callNow s.stack.last_now)
    (hlt : s.stack.last_now.val < U64.max - 1) :
    tx.Stack.needs_link_drain s'.stack = ok false ∧
      s'.stack.link.now = Machines.callNow s'.stack.last_now ∧
      s'.stack.last_now = s.stack.last_now := by
  have hltMax : s.stack.last_now.val < U64.max := by omega
  obtain ⟨hq0, _, harp0, _⟩ := linkSettledQuietAt_of_needs_link_drain_false hr hidle hclk hltMax
  obtain ⟨hq', hn, hdue'⟩ := tcp_step_sent_keeps_linkSettledQuietAt isIp driver tcp udp step hq0 hr.linkDue hlt
  have harp' : s'.stack.link.now < s'.stack.link.arp_due := by
    cases isIp with
    | true =>
      obtain ⟨hl, -, -⟩ := tcp_step_sent_bareIp_link_eq driver tcp udp step
      rw [hl]; exact harp0
    | false =>
      obtain ⟨_, l1, hl1, hcase⟩ := tcp_step_sent_eth_link_decomp driver tcp udp step
      rcases hcase with ⟨hlEq, _⟩ | ⟨_, _, _, _, _, hwrap, _⟩
      · rw [hlEq, hl1]; exact harp0
      · cases LinkEffect.wrap_resolved_to_run linkMem hwrap with
        | bare _ | v4 _ _ _ _ => rw [hl1]; exact harp0
        | v6 _ _ hwr _ _ =>
          unfold Link.wrapping6 at hwr
          obtain ⟨s1, hadv, hwr1⟩ := Library.bind_ok_inv hwr
          have hl1Now : l1.now = s.stack.link.now := by rw [hl1]
          have hs1 : s1 = l1 := by
            rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
            unfold LinkEffect.advancedLink LinkEffect.advancedNow
            rw [Machines.callNow_callNow, ← hclk, ← hl1Now]; simp
          subst s1
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hwr1
          obtain ⟨hf, _⟩ := link_sending6_preserves_quiet_fields (by rw [hl1]; exact hq0.empty) hsend
          rw [← hf.now, ← hf.arp_due, hl1]; exact harp0
  have hnowEq : s'.stack.link.now = s'.stack.last_now := by
    rw [hq'.clock, hn, Machines.callNow_of_lt hltMax]
  have hnotOwed : ¬ (0#usize < s'.stack.link.owed_len) := by
    rw [hq'.empty]; exact lt_irrefl _
  have hnotDue : ¬ (s'.stack.link_due ≤ s'.stack.last_now) := by
    change ¬ (s'.stack.link_due.val ≤ s'.stack.last_now.val)
    have h1 : s'.stack.last_now.val < s'.stack.link.due.val := by rw [← hnowEq]; exact hq'.ndFuture
    have h2 : s'.stack.last_now.val < s'.stack.link.arp_due.val := by rw [← hnowEq]; exact harp'
    omega
  refine ⟨?_, hq'.clock, hn⟩
  unfold tx.Stack.needs_link_drain
  simp [hnotOwed, hnotDue]

/-! ## Section 4: Sharp clock-ceiling obstruction witness -/

/-- Sharp Ethernet IPv6 clock-ceiling counterexample: at `tick = U64.max - 1`
(i.e. `18446744073709551614#u64`), a settled-quiet Ethernet link with IPv6
enabled (`device_mtu ≥ 1280`) and a cached `Stale` neighbour for the IPv6 hop
starts with `LinkSettledQuietAt` and `needs_link_drain = ok false`, yet after
`Link.wrap_resolved` + `Stack.sync_link_due` (the exact Ethernet IPv6 `.Sent`
Link path), `sending6` transitions `Stale → Delay` with deadline
`active_at (saturating_add (U64.max - 1) 5000) = U64.max - 1 = now`, lowering
`due` to `now`, breaking `l'.now < l'.due`, and flipping `needs_link_drain`
to `ok true`. -/
theorem link_wrap_resolved_v6_stale_at_clock_end_breaks_nd_future
    {s s' : Stack R MB} {req : fictionet_interface_packets.Frame U32}
    {a : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    {l' : StackDriven.LinkState} {at_ : Usize} {sl : Slice nd.Neighbour6} {n : nd.Neighbour6}
    (hEth : s.link.medium = .Ethernet)
    (hMtu : nd.MIN_LINK_MTU ≤ s.link.device_mtu)
    (hTick : s.last_now = LinkEffect.beforeNever)
    (hNow : s.link.now = LinkEffect.beforeNever)
    (hDue : s.link.due = core.num.U64.MAX)
    (hArp : s.link.arp_due = core.num.U64.MAX)
    (hOwed : s.link.owed_len = 0#usize)
    (hLinkDue : s.link_due = core.num.U64.MAX)
    (hHop : req.next_hop = .V6 a)
    (hPlace : nd.Nd.place linkMem s.link.nd (core.num.U128.from_be_bytes a) = ok at_)
    (hNe : at_ ≠ 8#usize)
    (hSlice : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.link.nd.cache = ok sl)
    (hRow : Slice.index_usize sl at_ = ok n)
    (hStale : n.entry.reach = .Stale)
    (hWrap : Link.wrap_resolved linkMem s.link s.last_now req mac out = ok (l', out'))
    (hSync : Stack.sync_link_due { s with link := l' } = ok s') :
    LinkSettledQuietAt s.link s.last_now ∧
      tx.Stack.needs_link_drain s = ok false ∧
      l'.now = LinkEffect.beforeNever ∧
      l'.due = LinkEffect.beforeNever ∧
      ¬ (l'.now < l'.due) ∧
      tx.Stack.needs_link_drain s' = ok true := by
  have hbn : LinkEffect.beforeNever.val = U64.max - 1 := LinkEffect.beforeNever_val
  have hmax : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
  have hu : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have hcallBn : Machines.callNow LinkEffect.beforeNever = LinkEffect.beforeNever :=
    Machines.callNow_of_lt (by omega)
  have hq0 : LinkSettledQuietAt s.link s.last_now := by
    refine ⟨by rw [hNow, hTick, hcallBn], ?_, hOwed, Or.inl ?_⟩
    · change s.link.now.val < s.link.due.val; rw [hNow, hDue, hbn, hmax]; omega
    · change s.link.now.val < s.link.arp_due.val; rw [hNow, hArp, hbn, hmax]; omega
  have hidle0 : tx.Stack.needs_link_drain s = ok false := by
    unfold tx.Stack.needs_link_drain
    have h1 : ¬ (0#usize < s.link.owed_len) := by rw [hOwed]; exact lt_irrefl _
    have h2 : ¬ (s.link_due ≤ s.last_now) := by
      change ¬ (s.link_due.val ≤ s.last_now.val); rw [hLinkDue, hTick, hbn, hmax]; omega
    simp [h1, h2]
  cases LinkEffect.wrap_resolved_to_run linkMem hWrap with
  | bare hIp => rw [hEth] at hIp; cases hIp
  | v4 _ h4 _ _ => rw [hHop] at h4; cases h4
  | v6 _ h6 hwr _ _ =>
    rw [hHop] at h6; cases h6
    unfold Link.wrapping6 at hwr
    obtain ⟨s1, hadv, hwr⟩ := Library.bind_ok_inv hwr
    have hs1 : s1 = s.link := by
      rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
      unfold LinkEffect.advancedLink LinkEffect.advancedNow
      rw [hTick, hcallBn, hcallBn, ← hNow]; simp
    subst hs1
    pop hwr
    unfold discovery.Link.sending6 at hwr
    have hdis : Link.ipv6_disabled linkMem s.link = ok false := by
      unfold Link.ipv6_disabled
      have hnotLt : ¬ (s.link.device_mtu < nd.MIN_LINK_MTU) := not_lt_of_ge hMtu
      simp [hnotLt]
    rw [hdis, Std.bind_ok, ite_eq_right Bool.false_ne_true] at hwr
    pop hwr; pop hwr
    obtain ⟨s1, hs1, hwr⟩ := Library.bind_ok_inv hwr
    have hs1Cache : s1.nd.cache = s.link.nd.cache ∧ s1.due = s.link.due ∧
        s1.now = s.link.now ∧ s1.owed_len = s.link.owed_len := by
      have hset_cache : ∀ (nd0 nd1 : LinkLayerState.ArrayNd) d h_,
          nd.Nd.set_dest linkMem nd0 d h_ = ok nd1 → nd1.cache = nd0.cache := by
        intro nd0 nd1 d h_ hs
        unfold nd.Nd.set_dest at hs; pop hs; dsimp +zetaHave only at hs
        split at hs
        · cases Library.ok_inj hs; rfl
        · split at hs
          · cases Library.ok_inj hs; rfl
          · pop hs; pop hs; pop2 hs; pop2 hs; pop hs; cases Library.ok_inj hs; rfl
      split at hs1
      · obtain ⟨nd1, hnd1, hs1⟩ := Library.bind_ok_inv hs1
        cases Library.ok_inj hs1
        exact ⟨hset_cache _ _ _ _ hnd1, rfl, rfl, rfl⟩
      · cases Library.ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl⟩
    have hs1Empty : s1.owed_len = 0#usize := hs1Cache.2.2.2.trans hOwed
    have hpl1 : nd.Nd.place linkMem s1.nd (core.num.U128.from_be_bytes a) = ok at_ := by
      unfold nd.Nd.place at hPlace ⊢; rw [hs1Cache.1]; exact hPlace
    have hlen1 : nd.Nd.cache_len linkMem s1.nd = ok 8#usize := by
      unfold nd.Nd.cache_len; rw [LinkLayerState.mem_cache_ref, Std.bind_ok]
      congr 1; apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice, s1.nd.cache.property]
    rw [hpl1, Std.bind_ok, hlen1, Std.bind_ok, ite_eq_right hNe] at hwr
    have has1 : linkMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache = ok sl := by
      rw [hs1Cache.1]; exact hSlice
    rw [has1, Std.bind_ok, hRow, Std.bind_ok, hStale] at hwr
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at hwr
    obtain ⟨⟨_, _⟩, _, hwr⟩ := Library.bind_ok_inv hwr
    simp only [Std.uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hwr
    have has1Arr : Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl := by
      rw [LinkLayerState.array_as_ref_eq, ← LinkLayerState.mem_cache_ref]; exact has1
    rw [has1Arr, Std.bind_ok, hRow, Std.bind_ok, hStale] at hwr
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, nd.nud_step, nd.in_state] at hwr
    have hlNow : l'.now = LinkEffect.beforeNever := by
      have hq := (apply6_update_no_actions_quiet hs1Empty hpl1 hlen1 hNe
        (fun en he => Or.inr (by cases he; rfl))
        (fun sl0 b0 en has0 hr0 he => by
          rw [has1] at has0; cases Library.ok_inj has0
          rw [hRow] at hr0; cases Library.ok_inj hr0
          cases he; rw [hStale]; intro hc; cases hc) hwr).1
      rw [← hq.now, hs1Cache.2.2.1, hNow]
    have hlDue : l'.due = LinkEffect.beforeNever := by
      cases (LinkEffect.apply6_effect linkMem s1 s.link.now (core.num.U128.from_be_bytes a)
        (some { n.entry with reach := .Delay }) nd.NO_ACTIONS .No l').mp hwr with
      | unreachable _ hq _ => simp [nd.NO_ACTIONS] at hq
      | kept settle rest =>
        cases settle.routers with
        | remove hr _ => simp [nd.NO_ACTIONS] at hr
        | keep =>
          rw [settle.place] at hpl1; cases Library.ok_inj hpl1
          rw [settle.size] at hlen1; cases Library.ok_inj hlen1
          cases rest with
          | full hm | exhaustedFresh hm | evictRefused hm | fresh hm => exact absurd hm hNe
          | exhaustedUpdate _ _ _ _ hexh =>
            simp only [LinkEffect.apply6Exhausted, Bool.and_eq_true] at hexh
            exact absurd hexh.2 (by decide)
          | @update _ _ _ _ same _ deadline _ _ resolved _ _ place =>
            cases place.evict with
            | note hf => cases hf
            | keep =>
              have hps := place.slice; rw [has1] at hps; cases Library.ok_inj hps
              have hpr := place.row; rw [hRow] at hpr; cases Library.ok_inj hpr
              have hsameF : same = false := by
                have hs := place.sameReach; unfold discovery.same_reach at hs
                rw [hStale] at hs; exact (Library.ok_inj hs).symm
              have hmoved : LinkEffect.apply6Moved false n same = true := by
                simp [LinkEffect.apply6Moved, hsameF]
              have hwant : LinkEffect.apply6WantNs nd.NO_ACTIONS.solicit
                  (LinkEffect.apply6Moved false n same) n.want_ns = .Nothing := by
                simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, nd.NO_ACTIONS, hmoved]
              have hrestamp : LinkEffect.apply6Restamp (LinkEffect.apply6Moved false n same)
                  .No .Delay nd.NO_ACTIONS.solicit = true := by
                simp [LinkEffect.apply6Restamp, hmoved]
              have hdlEq : deadline = LinkEffect.beforeNever := by
                cases place.stamp with
                | keep hk => rw [hrestamp] at hk; cases hk
                | stamp _ hdl =>
                  cases hdl with
                  | delay _ hact =>
                    have hsat : core.num.U64.saturating_add s.link.now nd.DELAY_FIRST_PROBE_TIME_MS =
                        core.num.U64.MAX := by
                      apply UScalar.eq_of_val_eq
                      have hv := Library.u64_saturating_add_val s.link.now nd.DELAY_FIRST_PROBE_TIME_MS
                      have hd5 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                      rw [hv, hNow, hbn, hmax, hu, hd5]; omega
                    rw [hsat] at hact; unfold discovery.active_at at hact
                    rw [ite_eq_left rfl, LinkEffect.max_sub_one] at hact
                    exact (Library.ok_inj hact).symm
                  | incomplete hs | reachable hs | stale hs | probe hs => cases hs
              have hfin := place.finish
              unfold discovery.Link.finish_apply6 at hfin
              rw [hwant] at hfin; dsimp only at hfin
              simp only [Std.bind_ok, Std.uncurry_apply_pair] at hfin
              pop hfin
              simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Std.bind_ok, Std.uncurry_apply_pair] at hfin
              pop2 hfin; pop hfin
              obtain ⟨s2, hsched, hfin⟩ := Library.bind_ok_inv hfin
              have hresOwed : resolved.owed_len = 0#usize := by
                rw [LinkEffect.resolution_for_state linkMem place.allocation]; exact hs1Empty
              have hs2Owed : s2.owed_len = 0#usize := by
                unfold Link.schedule at hsched; split at hsched <;> (cases Library.ok_inj hsched; exact hresOwed)
              have hl'Eq := resolve_owed_na_eq_self_of_empty hs2Owed hfin
              subst hl'Eq
              have hresDue : resolved.due = core.num.U64.MAX := by
                rw [LinkEffect.resolution_for_state linkMem place.allocation, hs1Cache.2.1, hDue]
              unfold Link.schedule at hsched
              rw [hdlEq, hresDue] at hsched
              have hltSched : LinkEffect.beforeNever < core.num.U64.MAX := by
                change LinkEffect.beforeNever.val < core.num.U64.MAX.val; rw [hbn, hmax]; omega
              rw [ite_eq_left hltSched] at hsched
              cases Library.ok_inj hsched
              rfl
    have hsyncDue : s'.link_due = LinkEffect.beforeNever ∧ s'.last_now = LinkEffect.beforeNever := by
      obtain ⟨_, hmin⟩ := sync_link_due_preserves hSync
      have hln : s'.last_now = s.last_now := by
        rw [StackEffect.sync_link_due_eq] at hSync
        split at hSync <;> (cases Library.ok_inj hSync; rfl)
      have hlEq' : s'.link = l' := by
        rw [StackEffect.sync_link_due_eq] at hSync
        split at hSync <;> (cases Library.ok_inj hSync; rfl)
      refine ⟨UScalar.eq_of_val_eq ?_, hln.trans hTick⟩
      rw [hmin, hlEq', hlDue, hbn]
      have hle : LinkEffect.beforeNever.val ≤ l'.arp_due.val := by
        have hbn1 : l'.arp_due.val ≤ U64.max := by scalar_tac
        have ha : l'.arp_due = core.num.U64.MAX := by
          have hq := (apply6_update_no_actions_quiet hs1Empty hpl1 hlen1 hNe
            (fun en he => Or.inr (by cases he; rfl))
            (fun sl0 b0 en has0 hr0 he => by
              rw [has1] at has0; cases Library.ok_inj has0
              rw [hRow] at hr0; cases Library.ok_inj hr0
              cases he; rw [hStale]; intro hc; cases hc) hwr).1
          have ha1 : s1.arp_due = s.link.arp_due := by
            split at hs1
            · pop hs1; cases Library.ok_inj hs1; rfl
            · cases Library.ok_inj hs1; rfl
          rw [← hq.arp_due, ha1, hArp]
        rw [ha, hmax]; omega
      omega
    refine ⟨hq0, hidle0, hlNow, hlDue, ?_, ?_⟩
    · rw [hlNow, hlDue]; exact lt_irrefl _
    · unfold tx.Stack.needs_link_drain
      rw [hsyncDue.1, hsyncDue.2]
      simp

#print axioms tcp_step_sent_bareIp_link_eq
#print axioms tcp_step_sent_bareIp_keeps_link_prepare_none
#print axioms tcp_step_sent_keeps_linkSettledQuietAt
#print axioms tcp_step_sent_keeps_link_prepare_none
#print axioms tcp_step_sent_keeps_needs_link_drain_false
#print axioms link_wrap_resolved_v6_stale_at_clock_end_breaks_nd_future

end StackGlue.Poll
