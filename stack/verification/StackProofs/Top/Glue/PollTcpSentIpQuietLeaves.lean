import StackProofs.Top.Glue.PollTcpSentIpPrepareNone

/-! Unconditional same-tick IP quiet-prepare transfer across native TCP `.Sent`
steps (`InterfaceOf.tcp_step`) on both bare-IP and Ethernet media.

Imports `PollTcpSentIpPrepareNone` (and transitively `PollTcpSentIpWrapFields`),
so downstream assembly only needs `import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-! ## Section 4: Native TCP `.Sent` / `.Full` IP transition and quiet transfer -/

/-- On `went = .Sent` (both `isIp = true` and `isIp = false`), `InterfaceOf.tcp_step`
preserves `last_now` and either leaves `ip` unchanged or updates it solely via
`(ipLayer R MB).wrap s.stack.ip s.stack.last_now req buf`. -/
theorem tcp_step_sent_ip_step
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧
    (s'.stack.ip = s.stack.ip ∨
      ∃ req buf buf', (ipLayer R MB).wrap s.stack.ip s.stack.last_now req buf = ok (s'.stack.ip, buf')) := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, t1⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tis with
    | None => cases (Library.ok_pair_inj step).1
    | Retry => cases (Library.ok_pair_inj step).1
    | Emit plan =>
      have hprepIp : st1.ip = s.stack.ip ∧ st1.last_now = s.stack.last_now := by
        unfold tx.Stack.prepare_tcp_ip at hprep
        obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        cases o with
        | none => cases (Library.ok_pair_inj hprep).1
        | some _ =>
          obtain ⟨snd, _, hprep⟩ := Library.bind_ok_inv hprep
          cases snd with
          | Now _ =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            simp only [ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨-, rfl, -⟩ := hprep; exact ⟨rfl, rfl⟩
          | Later =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            cases (Library.ok_pair_inj hprep).1
          | Never _ =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            cases (Library.ok_pair_inj hprep).1
      obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at step; cases (Library.ok_pair_inj step).1
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, hs', -, -⟩ := step
        have hstEq : s'.stack = st2 := by rw [← hs']
        rw [hstEq]
        unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none => cases (Library.ok_pair_inj hsend).1
        | some buf =>
          obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, rfl, -, -⟩ := hsend
          unfold tx.Stack.emit_tcp_ip at hemit
          dsimp only at hemit
          split at hemit
          · obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            split at hemit
            · obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
              obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
              obtain ⟨⟨s2, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
              obtain ⟨⟨ip2, s3⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
              simp only [ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, -, -⟩ := hemit
              refine ⟨hprepIp.2, Or.inr ⟨plan.request, s2, s3, ?_⟩⟩
              rw [← hprepIp.1, ← hprepIp.2]; exact hwrap
            · simp only [ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, -, -⟩ := hemit; exact ⟨hprepIp.2, Or.inl hprepIp.1⟩
          · simp only [ok.injEq, Prod.mk.injEq] at hemit
            obtain ⟨rfl, -, -⟩ := hemit; exact ⟨hprepIp.2, Or.inl hprepIp.1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, t1⟩, hprep, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases tes with
    | None => cases (Library.ok_pair_inj step).1
    | Retry => cases (Library.ok_pair_inj step).1
    | Emit plan =>
      have hprepIp : st1.ip = s.stack.ip ∧ st1.last_now = s.stack.last_now := by
        unfold tx.Stack.prepare_tcp_eth at hprep
        obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        cases o with
        | none => cases (Library.ok_pair_inj hprep).1
        | some _ =>
          obtain ⟨snd, _, hprep⟩ := Library.bind_ok_inv hprep
          cases snd with
          | Now _ =>
            obtain ⟨⟨sto, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
            cases sto with
            | Now _ =>
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              split at hprep <;>
                (simp only [ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨-, rfl, -⟩ := hprep; exact ⟨rfl, rfl⟩)
            | Later =>
              obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
              simp only [uncurry_apply_pair] at hprep; cases (Library.ok_pair_inj hprep).1
            | Never _ =>
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              cases (Library.ok_pair_inj hprep).1
          | Later =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            cases (Library.ok_pair_inj hprep).1
          | Never _ =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            cases (Library.ok_pair_inj hprep).1
      obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      cases sent with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at step; cases (Library.ok_pair_inj step).1
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, hs', -, -⟩ := step
        have hstEq : s'.stack = st2 := by rw [← hs']
        rw [hstEq]
        unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none => cases (Library.ok_pair_inj hsend).1
        | some buf =>
          obtain ⟨⟨st3, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend
          simp only [ok.injEq, Prod.mk.injEq] at hsend
          obtain ⟨-, rfl, -, -⟩ := hsend
          unfold tx.Stack.emit_tcp_eth at hemit
          dsimp only at hemit
          split at hemit
          · obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            obtain ⟨⟨s2, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            obtain ⟨⟨ip2, s3⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            obtain ⟨⟨st4, _⟩, hnh, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
            have hst4 : st4.ip = ip2 ∧ st4.last_now = st1.last_now := by
              cases hnext : plan.link_request.next_hop with
              | V4 _ =>
                simp only [hnext] at hnh
                obtain ⟨⟨_, _⟩, _, hnh⟩ := Library.bind_ok_inv hnh; simp only [uncurry_apply_pair] at hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨⟨_, _⟩, _, hnh⟩ := Library.bind_ok_inv hnh; simp only [uncurry_apply_pair] at hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨⟨_, _⟩, _, hnh⟩ := Library.bind_ok_inv hnh; simp only [uncurry_apply_pair] at hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨_, _, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨rfl, -⟩ := Library.ok_pair_inj hnh; exact ⟨rfl, rfl⟩
              | V6 _ =>
                simp only [hnext] at hnh
                obtain ⟨⟨_, _⟩, _, hnh⟩ := Library.bind_ok_inv hnh; simp only [uncurry_apply_pair] at hnh
                obtain ⟨⟨_, _⟩, _, hnh⟩ := Library.bind_ok_inv hnh; simp only [uncurry_apply_pair] at hnh
                obtain ⟨st5, hsync, hnh⟩ := Library.bind_ok_inv hnh
                obtain ⟨rfl, -⟩ := Library.ok_pair_inj hnh
                unfold Stack.sync_link_due at hsync
                split at hsync <;> (cases Library.ok_inj hsync; exact ⟨rfl, rfl⟩)
            split at hemit
            · obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [uncurry_apply_pair] at hemit
              obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
              simp only [ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, -, -⟩ := hemit
              refine ⟨hst4.2.trans hprepIp.2, Or.inr ⟨plan.ip_request, s2, s3, ?_⟩⟩
              rw [hst4.1, ← hprepIp.1, ← hprepIp.2]; exact hwrap
            · simp only [ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, -, -⟩ := hemit
              refine ⟨hst4.2.trans hprepIp.2, Or.inr ⟨plan.ip_request, s2, s3, ?_⟩⟩
              rw [hst4.1, ← hprepIp.1, ← hprepIp.2]; exact hwrap
          · simp only [ok.injEq, Prod.mk.injEq] at hemit
            obtain ⟨rfl, -, -⟩ := hemit; exact ⟨hprepIp.2, Or.inl hprepIp.1⟩

/-- On `went = .Full`, `InterfaceOf.tcp_step` leaves `ip` and `last_now` verbatim unchanged. -/
theorem tcp_step_full_ip_state_eq
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Full, s', dev', set')) :
    s'.stack.ip = s.stack.ip ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    cases tis with
    | None | Retry => cases (Library.ok_pair_inj step).1
    | Emit plan =>
      have hprepIp : st1.ip = s.stack.ip ∧ st1.last_now = s.stack.last_now := by
        unfold tx.Stack.prepare_tcp_ip at hprep
        obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        cases o with
        | none => cases (Library.ok_pair_inj hprep).1
        | some _ =>
          obtain ⟨snd, _, hprep⟩ := Library.bind_ok_inv hprep
          cases snd with
          | Now _ =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            simp only [ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨-, rfl, -⟩ := hprep; exact ⟨rfl, rfl⟩
          | Later =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep; cases (Library.ok_pair_inj hprep).1
          | Never _ => obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep; cases (Library.ok_pair_inj hprep).1
      obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true => simp only [↓reduceIte] at step; cases (Library.ok_pair_inj step).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, hs', -, -⟩ := step
        unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -, -⟩ := hsend
          rw [← hs']; exact hprepIp
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend; cases (Library.ok_pair_inj hsend).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
    cases tes with
    | None | Retry => cases (Library.ok_pair_inj step).1
    | Emit plan =>
      have hprepIp : st1.ip = s.stack.ip ∧ st1.last_now = s.stack.last_now := by
        unfold tx.Stack.prepare_tcp_eth at hprep
        obtain ⟨⟨o, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        cases o with
        | none => cases (Library.ok_pair_inj hprep).1
        | some _ =>
          obtain ⟨snd, _, hprep⟩ := Library.bind_ok_inv hprep
          cases snd with
          | Now _ =>
            obtain ⟨⟨sto, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
            cases sto with
            | Now _ =>
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              split at hprep <;>
                (simp only [ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨-, rfl, -⟩ := hprep; exact ⟨rfl, rfl⟩)
            | Later =>
              obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
              simp only [uncurry_apply_pair] at hprep; cases (Library.ok_pair_inj hprep).1
            | Never _ =>
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
              obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep; cases (Library.ok_pair_inj hprep).1
          | Later =>
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
            obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep; cases (Library.ok_pair_inj hprep).1
          | Never _ => obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep; cases (Library.ok_pair_inj hprep).1
      obtain ⟨⟨sent, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [uncurry_apply_pair] at step
      cases sent with
      | true => simp only [↓reduceIte] at step; cases (Library.ok_pair_inj step).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
        obtain ⟨-, hs', -, -⟩ := step
        unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
        obtain ⟨⟨obuf, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
        cases obuf with
        | none =>
          simp only [ok.injEq, Prod.mk.injEq] at hsend; obtain ⟨-, rfl, -, -⟩ := hsend
          rw [← hs']; exact hprepIp
        | some _ =>
          obtain ⟨⟨_, _, _⟩, _, hsend⟩ := Library.bind_ok_inv hsend; simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hsend; cases (Library.ok_pair_inj hsend).1

/-- Native TCP `.Sent` preserves `IpPrepareQuietAt` unconditionally on both media. -/
theorem tcp_step_sent_keeps_ipPrepareQuietAt
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (quiet : IpPrepareQuietAt s.stack.ip s.stack.last_now) :
    IpPrepareQuietAt s'.stack.ip s'.stack.last_now := by
  obtain ⟨hclock, hsame | ⟨req, buf, buf', hwrap⟩⟩ := tcp_step_sent_ip_step step
  · rw [hclock, hsame]; exact quiet
  · rw [hclock]; exact ip_wrap_keeps_ipPrepareQuietAt quiet hwrap

/-- Native TCP `.Sent` preserves direct raw `(ipLayer R MB).prepare ip tick = ok (none, ip)`
unconditionally on both media. -/
theorem tcp_step_sent_keeps_ip_prepare_none
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set'))
    (hprep : (ipLayer R MB).prepare s.stack.ip s.stack.last_now = ok (none, s.stack.ip)) :
    (ipLayer R MB).prepare s'.stack.ip s'.stack.last_now = ok (none, s'.stack.ip) := by
  obtain ⟨hclock, hsame | ⟨req, buf, buf', hwrap⟩⟩ := tcp_step_sent_ip_step step
  · rw [hclock, hsame]; exact hprep
  · rw [hclock]; exact ip_wrap_keeps_prepare_none hprep hwrap

/-- Native TCP `.Sent` preserves every IP field and cache-expiry bound in
`IpWrapFieldsPreserved` unconditionally on both media. -/
theorem tcp_step_sent_ip_fields_preserved
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧
    (s'.stack.ip = s.stack.ip ∨ IpWrapFieldsPreserved s.stack.ip s'.stack.ip s.stack.last_now) := by
  obtain ⟨hclock, hsame | ⟨_, _, _, hwrap⟩⟩ := tcp_step_sent_ip_step step
  · exact ⟨hclock, Or.inl hsame⟩
  · exact ⟨hclock, Or.inr (ip_wrap_fields_preserved hwrap)⟩

#print axioms tcp_step_sent_ip_step
#print axioms tcp_step_full_ip_state_eq
#print axioms tcp_step_sent_ip_fields_preserved
#print axioms tcp_step_sent_keeps_ipPrepareQuietAt
#print axioms tcp_step_sent_keeps_ip_prepare_none

end StackGlue.Poll
