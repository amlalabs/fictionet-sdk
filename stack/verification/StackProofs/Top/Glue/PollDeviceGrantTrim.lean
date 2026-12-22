import StackProofs.Top.Glue.PollDeviceGrantTrace
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpIp

/-! # Exact native simulation through the proof-level `trimmedDriver`

Constructs `trimmedDriver` keeping `capabilities`, `receive`, `release`, and
`send` identical while slicing adequate transmit grants (`len ≤ buf.len`) to
`grantUsedPrefix` and restoring the untouched tail via `grantWriteback`.
Proves `ExactTxGrant (trimmedDriver driver) ts`, exact native simulation across
`InterfaceOf.new`, `pollBeforeEgress`, egress, `InterfaceOf.poll`, and
`PollSequence`, and translation back to `TxGrantTrace driver`. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section TrimmedDriver

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Proof-level wrapper around any `driver : device.Device D`: keeps
`capabilities`, `receive`, `release`, and `send` identical, slices every
adequate transmit grant `buf` (`len ≤ buf.len`) to `grantUsedPrefix buf len`,
and restores the untouched tail via `grantWriteback` on writeback. -/
def trimmedDriver (driver : device.Device D) : device.Device D where
  capabilities := driver.capabilities
  receive := driver.receive
  release := driver.release
  send := driver.send
  transmit := fun dev ts len => do
    let (raw, back) ← driver.transmit dev ts len
    match raw with
    | none => ok (none, back)
    | some buf =>
      if h : len ≤ buf.len then
        ok (some (grantUsedPrefix buf len h), fun
          | none => back none
          | some written => back (some (grantWriteback buf written)))
      else
        ok (some buf, back)

/-- `trimmedDriver driver` satisfies `ExactTxGrant` unconditionally for every
`driver` and every timestamp. -/
theorem trimmedDriver_exactTxGrant (driver : device.Device D) (ts : time.Instant) :
    ExactTxGrant (trimmedDriver driver) ts := by
  intro dev len buf' back' hTx hEnough
  dsimp only [trimmedDriver] at hTx
  obtain ⟨⟨raw, back⟩, _, hRest⟩ := Library.bind_ok_inv hTx
  simp only [uncurry_apply_pair] at hRest
  cases raw with
  | none => cases (Library.ok_pair_inj hRest).1
  | some buf =>
    by_cases h : len ≤ buf.len
    · simp only [h, ↓reduceDIte] at hRest
      have hBuf : buf' = grantUsedPrefix buf len h := Option.some.inj (Library.ok_pair_inj hRest).1.symm
      rw [hBuf]
      exact grantUsedPrefix_len buf len h
    · simp only [h, ↓reduceDIte] at hRest
      have hBuf : buf' = buf := Option.some.inj (Library.ok_pair_inj hRest).1.symm
      rw [hBuf] at hEnough
      exact (h hEnough).elim

/-- `InterfaceOf.new` is identical on `trimmedDriver driver` and `driver`. -/
theorem iface_new_trimmed (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev : D) (now : time.Instant) :
    iface.InterfaceOf.new R MB (trimmedDriver driver) address linkSources ports dev now =
      iface.InterfaceOf.new R MB driver address linkSources ports dev now := by
  unfold iface.InterfaceOf.new
  rfl

private theorem receive_loop_run_trimmed {isIp acq received : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ts : time.Instant} {dev : D}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {res : Bool × iface.InterfaceOf R MB × D ×
      sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hRun : ReceiveLoopRun isIp acq driver tcp udp ts s dev ss received res) :
    ReceiveLoopRun isIp acq (trimmedDriver driver) tcp udp ts s dev ss received res := by
  induction hRun with
  | stop hNone => exact .stop hNone
  | step hSome hDel hRel _ ih => exact .step hSome hDel hRel ih

private theorem receive_frames_trimmed_of_native {isIp acq : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ts : time.Instant} {dev : D}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {res : Bool × iface.InterfaceOf R MB × D ×
      sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (returned : iface.ingress.InterfaceOf.receive_frames isIp acq driver tcp udp s ts dev ss =
      ok res) :
    iface.ingress.InterfaceOf.receive_frames isIp acq (trimmedDriver driver) tcp udp s ts dev ss =
      ok res :=
  (receive_frames_loop_iff isIp acq (trimmedDriver driver) tcp udp ts s dev ss false res).2
    (receive_loop_run_trimmed
      ((receive_frames_loop_iff isIp acq driver tcp udp ts s dev ss false res).1 returned))

/-- Every successful `pollBeforeEgress` on `driver` returns the exact same input
on `trimmedDriver driver`. -/
theorem pollBeforeEgress_trimmed_of_native {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {ts : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (returned : pollBeforeEgress driver tcp udp start ts = ok input) :
    pollBeforeEgress (trimmedDriver driver) tcp udp start ts = ok input := by
  have hRxPull : ∀ {isIp : Bool} {st : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {now : time.Instant},
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st.ifaceState st.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp state now st.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input →
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st.ifaceState st.sockets
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          (trimmedDriver driver) tcp udp state now st.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input := by
    intro isIp st now h
    obtain ⟨⟨_, st0, ss0⟩, hPull0, h⟩ := Library.bind_ok_inv h
    rw [hPull0, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨⟨received, state, dev, sockets⟩, hRx, hRest⟩ := Library.bind_ok_inv h
    rw [receive_frames_trimmed_of_native hRx, Std.bind_ok]
    exact hRest
  have hAcq : ∀ {st : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {now : time.Instant},
      (do
        let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp st.ifaceState st.sockets
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st.ifaceState sockets
        let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
        let stack ← Stack.set_acquiring4 state.stack active
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true
          driver tcp udp { state with stack } now st.dev sockets
        let stack ← Stack.set_acquiring4 state.stack false
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
        let isIp ← Stack.is_ip_medium state.stack
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩) = ok input →
      (do
        let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp st.ifaceState st.sockets
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp st.ifaceState sockets
        let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
        let stack ← Stack.set_acquiring4 state.stack active
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true
          (trimmedDriver driver) tcp udp { state with stack } now st.dev sockets
        let stack ← Stack.set_acquiring4 state.stack false
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
        let isIp ← Stack.is_ip_medium state.stack
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩) = ok input := by
    intro st now h
    obtain ⟨⟨_, ss1⟩, hP1, h⟩ := Library.bind_ok_inv h
    rw [hP1, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨⟨_, st1, ss2⟩, hPull1, h⟩ := Library.bind_ok_inv h
    rw [hPull1, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨⟨act, ss3⟩, hP2, h⟩ := Library.bind_ok_inv h
    rw [hP2, Std.bind_ok]; simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sk1, hAcq1, h⟩ := Library.bind_ok_inv h
    rw [hAcq1, Std.bind_ok]
    obtain ⟨⟨rec', st2, dev2, ss4⟩, hRx, h⟩ := Library.bind_ok_inv h
    rw [receive_frames_trimmed_of_native hRx, Std.bind_ok]
    exact h
  unfold pollBeforeEgress at returned ⊢
  obtain ⟨isIp, hMed, returned⟩ := Library.bind_ok_inv returned
  rw [hMed, Std.bind_ok]
  obtain ⟨⟨now, state⟩, hAdv, returned⟩ := Library.bind_ok_inv returned
  rw [hAdv, Std.bind_ok, uncurry_apply_pair]
  simp only [uncurry_apply_pair] at returned
  obtain ⟨state', hDue, returned⟩ := Library.bind_ok_inv returned
  rw [hDue, Std.bind_ok]
  obtain ⟨gen, hGen, returned⟩ := Library.bind_ok_inv returned
  rw [hGen, Std.bind_ok]
  by_cases hNe : (start.sockets.config_gen != gen) = true
  · simp only [hNe, ↓reduceIte] at returned ⊢
    obtain ⟨boot, hBoot, returned⟩ := Library.bind_ok_inv returned
    rw [hBoot, Std.bind_ok]
    cases boot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
      obtain ⟨ss', hSync, returned⟩ := Library.bind_ok_inv returned
      rw [hSync, Std.bind_ok]
      exact hRxPull returned
    | true =>
      simp only [↓reduceIte] at returned ⊢
      exact hAcq returned
  · simp only [hNe] at returned ⊢
    exact hRxPull returned

/-- `RxDeviceTrace` is identical on `trimmedDriver driver` and `driver`. -/
theorem rxDeviceTrace_trimmed_iff (driver : device.Device D) (ts : time.Instant)
    {dev dev' : D} {rx : List (Slice U8)} :
    RxDeviceTrace (trimmedDriver driver) ts dev rx dev' ↔ RxDeviceTrace driver ts dev rx dev' := by
  constructor <;> (intro h; induction h with
    | none hNone => exact .none hNone
    | frame hSome hRel _ ih => exact .frame hSome hRel ih)

private theorem lent_trimmed_denied {driver : device.Device D} {dev : D} {now : time.Instant}
    {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
    (hTx : driver.transmit dev now len = ok (raw, back))
    (hUnavail : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
    iface.egress.lent (trimmedDriver driver) dev now len = ok (none, fun _ => back raw) := by
  unfold iface.egress.lent
  dsimp only [trimmedDriver]
  rw [Std.bind_assoc, hTx, Std.bind_ok, uncurry_apply_pair]
  rcases hUnavail with rfl | ⟨buf, rfl, hShort⟩
  · dsimp only
    rw [Std.bind_ok, uncurry_apply_pair]
  · have hNot : ¬ len ≤ buf.len := not_le_of_gt hShort
    dsimp only
    simp only [hNot, ↓reduceDIte, Std.bind_ok, uncurry_apply_pair, ge_iff_le, ↓reduceIte]

private theorem lent_trimmed_granted {driver : device.Device D} {dev : D} {now : time.Instant}
    {len : Usize} {buf : Slice U8} {back : Option (Slice U8) → D}
    (hTx : driver.transmit dev now len = ok (some buf, back))
    (hEnough : len ≤ buf.len) :
    iface.egress.lent (trimmedDriver driver) dev now len =
      ok (some (grantUsedPrefix buf len hEnough), fun o =>
        back (some (grantWriteback buf (match o with
          | some s => s
          | none => grantUsedPrefix buf len hEnough)))) := by
  have hPreLen : (grantUsedPrefix buf len hEnough).len = len := grantUsedPrefix_len buf len hEnough
  unfold iface.egress.lent
  dsimp only [trimmedDriver]
  rw [Std.bind_assoc, hTx, Std.bind_ok, uncurry_apply_pair]
  dsimp only
  simp only [hEnough, ↓reduceDIte, Std.bind_ok, uncurry_apply_pair, ge_iff_le, hPreLen, le_refl, ↓reduceIte]
  congr 1; congr 1; funext o; cases o <;> rfl

/-- Every successful `lower_step` on `driver` returns the exact same result on
`trimmedDriver driver`. -/
theorem lower_step_trimmed_of_native {driver : device.Device D} {now : time.Instant}
    {s s' : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, s', dev')) :
    iface.egress.InterfaceOf.lower_step (trimmedDriver driver) s now dev = ok (went, s', dev') := by
  unfold iface.egress.InterfaceOf.lower_step at returned ⊢
  obtain ⟨⟨plan, staged⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
  rw [hPrep, Std.bind_ok, uncurry_apply_pair]
  cases plan with
  | none => exact returned
  | some step =>
    change iface.egress.InterfaceOf.lower_send driver staged now dev step = _ at returned
    change iface.egress.InterfaceOf.lower_send (trimmedDriver driver) staged now dev step = _
    unfold iface.egress.InterfaceOf.lower_send at returned ⊢
    obtain ⟨len, hLen, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨_, _⟩, hLent, returned⟩ := Library.bind_ok_inv returned
    rw [hLen, Std.bind_ok]
    cases transmit_receipt_of_lent hLent with
    | denied hTx hUnavail =>
      rw [lent_trimmed_denied hTx hUnavail, Std.bind_ok, uncurry_apply_pair]
      exact returned
    | @granted buf back hTx hEnough =>
      obtain ⟨⟨next, bytes⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨sent, hSend, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨emitted, _, hEmitPre, hWb⟩ := emit_lower_prefix_local hLen hEnough hEmit
      rw [lent_trimmed_granted hTx hEnough, Std.bind_ok, uncurry_apply_pair]
      dsimp only
      rw [hEmitPre, Std.bind_ok, uncurry_apply_pair]
      change Std.bind (driver.send (back (some (grantWriteback buf emitted)))) _ = _
      rw [← hWb, hSend, Std.bind_ok]

private theorem transport_send_trimmed_of_native {A : Type}
    {driver : device.Device D} {now : time.Instant}
    {dev dev' : D} {len : Usize} {s s' : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {sent : Bool}
    (emit : Slice U8 → Result (Stack R MB × A × Slice U8))
    (write : A → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (prefixLocal : ∀ {buf : Slice U8} {s1 : Stack R MB} {a : A} {bytes : Slice U8}
      (h : len ≤ buf.len), emit buf = ok (s1, a, bytes) →
      ∃ emitted, emitted.len = len ∧
        emit (grantUsedPrefix buf len h) = ok (s1, a, emitted) ∧
        bytes = grantWriteback buf emitted)
    (returned : (do
      let (loan, back) ← iface.egress.lent driver dev now len
      match loan with
      | none => ok (false, s, ss, back none)
      | some buf =>
        let (next, host, bytes) ← emit buf
        let transmitted ← driver.send (back (some bytes))
        ok (true, next, write host, transmitted)) = ok (sent, s', ss', dev')) :
    (do
      let (loan, back) ← iface.egress.lent (trimmedDriver driver) dev now len
      match loan with
      | none => ok (false, s, ss, back none)
      | some buf =>
        let (next, host, bytes) ← emit buf
        let transmitted ← (trimmedDriver driver).send (back (some bytes))
        ok (true, next, write host, transmitted)) = ok (sent, s', ss', dev') := by
  obtain ⟨⟨_, _⟩, hLent, returned⟩ := Library.bind_ok_inv returned
  cases transmit_receipt_of_lent hLent with
  | denied hTx hUnavail =>
    rw [lent_trimmed_denied hTx hUnavail, Std.bind_ok, uncurry_apply_pair]
    exact returned
  | @granted buf back hTx hEnough =>
    obtain ⟨⟨next, host, bytes⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨transmitted, hSend, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    obtain ⟨emitted, _, hEmitPre, hWb⟩ := prefixLocal hEnough hEmit
    rw [lent_trimmed_granted hTx hEnough, Std.bind_ok, uncurry_apply_pair]
    dsimp only
    rw [hEmitPre, Std.bind_ok]
    simp only [uncurry_apply_pair]
    change Std.bind (driver.send (back (some (grantWriteback buf emitted)))) _ = _
    rw [← hWb, hSend, Std.bind_ok]

private theorem send_tcp_eth_trimmed {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : Stack R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_eth driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_tcp_eth (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  unfold iface.egress.InterfaceOf.send_tcp_eth at h ⊢
  exact transport_send_trimmed_of_native (tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst s ss.tcp.host plan)
    (fun host' => { ss with tcp := { ss.tcp with host := host' } }) (fun hLe e => emit_tcp_eth_prefix_local hLe e) h

private theorem send_tcp_ip_trimmed {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : Stack R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_ip driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_tcp_ip (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  cases StackEffect.Tx.SendTcpIp.of_run h with
  | refused lent =>
    cases transmit_receipt_of_lent lent with
    | denied hTx hUnavail => exact (StackEffect.Tx.SendTcpIp.refused (lent_trimmed_denied hTx hUnavail)).run
  | sent lent emitted sends =>
    cases transmit_receipt_of_lent lent with
    | granted hTx hEnough =>
      obtain ⟨_, _, hEmitPre, hWb⟩ := emit_tcp_ip_prefix_local hEnough emitted
      exact (StackEffect.Tx.SendTcpIp.sent (lent_trimmed_granted hTx hEnough) hEmitPre (by rw [hWb] at sends; exact sends)).run

private theorem send_udp_eth_trimmed {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : Stack R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_eth driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_udp_eth (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  unfold iface.egress.InterfaceOf.send_udp_eth at h ⊢
  exact transport_send_trimmed_of_native (tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst s ss.udp.udp plan)
    (fun host' => { ss with udp := { ss.udp with udp := host' } }) (fun hLe e => emit_udp_eth_prefix_local hLe e) h

private theorem send_udp_ip_trimmed {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : Stack R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_ip driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_udp_ip (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  cases StackEffect.Tx.SendUdpIp.of_run h with
  | refused lent =>
    cases transmit_receipt_of_lent lent with
    | denied hTx hUnavail => exact (StackEffect.Tx.SendUdpIp.refused (lent_trimmed_denied hTx hUnavail)).run
  | sent lent emitted sends =>
    cases transmit_receipt_of_lent lent with
    | granted hTx hEnough =>
      obtain ⟨_, _, hEmitPre, hWb⟩ := emit_udp_ip_prefix_local hEnough emitted
      exact (StackEffect.Tx.SendUdpIp.sent (lent_trimmed_granted hTx hEnough) hEmitPre (by rw [hWb] at sends; exact sends)).run

/-- Every successful `tcp_step` on `driver` returns the exact same result on
`trimmedDriver driver`. -/
theorem tcp_step_trimmed_of_native {isIp : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev ss =
      ok (went, s', dev', ss')) :
    iface.egress.InterfaceOf.tcp_step isIp (trimmedDriver driver) tcp udp s now dev ss =
      ok (went, s', dev', ss') := by
  unfold iface.egress.InterfaceOf.tcp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_tcp_eth_trimmed hSend, Std.bind_ok]; exact returned
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_tcp_ip_trimmed hSend, Std.bind_ok]; exact returned

/-- Every successful `udp_step` on `driver` returns the exact same result on
`trimmedDriver driver`. -/
theorem udp_step_trimmed_of_native {isIp : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev ss =
      ok (went, s', dev', ss')) :
    iface.egress.InterfaceOf.udp_step isIp (trimmedDriver driver) tcp udp s now dev ss =
      ok (went, s', dev', ss') := by
  unfold iface.egress.InterfaceOf.udp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_udp_eth_trimmed hSend, Std.bind_ok]; exact returned
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_udp_ip_trimmed hSend, Std.bind_ok]; exact returned

private theorem lower_drain_trimmed_of_native {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) :
    LowerDrain (trimmedDriver driver) now s dev before out outDev continues marked := by
  induction run with
  | idle step => exact .idle (lower_step_trimmed_of_native step)
  | retry step => exact .retry (lower_step_trimmed_of_native step)
  | blocked step => exact .blocked (lower_step_trimmed_of_native step)
  | sent step _ ih => exact .sent (lower_step_trimmed_of_native step) ih

private theorem tcp_turn_run_trimmed_of_native {isIp udpMay before after : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev ss before s' dev' ss' after went) :
    TcpTurnRun isIp (trimmedDriver driver) tcp udp now udpMay s dev ss before s' dev' ss' after went := by
  induction run with
  | stop hNe step => exact .stop hNe (tcp_step_trimmed_of_native step)
  | sentIdle step idle nz fut => exact .sentIdle (tcp_step_trimmed_of_native step) idle nz fut
  | sentYieldWake step idle nz due yld => exact .sentYieldWake (tcp_step_trimmed_of_native step) idle nz due yld
  | sentMoreWake step idle nz due yld _ ih => exact .sentMoreWake (tcp_step_trimmed_of_native step) idle nz due yld ih
  | sentYield step idle yld => exact .sentYield (tcp_step_trimmed_of_native step) idle yld
  | sentMore step idle yld _ ih => exact .sentMore (tcp_step_trimmed_of_native step) idle yld ih

private theorem udp_turn_run_trimmed_of_native {isIp tcpDue before after : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev ss before s' dev' ss' after went) :
    UdpTurnRun isIp (trimmedDriver driver) tcp udp now tcpDue s dev ss before s' dev' ss' after went := by
  induction run with
  | stop hNe step => exact .stop hNe (udp_step_trimmed_of_native step)
  | sentYield step yld => exact .sentYield (udp_step_trimmed_of_native step) yld
  | sentMore step yld _ ih => exact .sentMore (udp_step_trimmed_of_native step) yld ih

private theorem tcp_turn_trimmed_of_native {isIp udpMay before after : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev ss udpMay before =
      ok (went, s', dev', ss', after)) :
    iface.egress.InterfaceOf.tcp_turn isIp (trimmedDriver driver) tcp udp s now dev ss udpMay before =
      ok (went, s', dev', ss', after) := by
  obtain ⟨_, _, _, run, done, hSet, hChg⟩ := tcp_turn_to_run returned
  simpa only [← hSet, ← hChg] using
    tcp_turn_of_run (changed := before) (tcp_turn_run_trimmed_of_native run) done

private theorem udp_turn_trimmed_of_native {isIp tcpDue before after : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev ss tcpDue before =
      ok (went, s', dev', ss', after)) :
    iface.egress.InterfaceOf.udp_turn isIp (trimmedDriver driver) tcp udp s now dev ss tcpDue before =
      ok (went, s', dev', ss', after) := by
  obtain ⟨_, run, hChg⟩ := udp_turn_to_run returned
  simpa only [← hChg] using
    udp_turn_of_run (changed := before) (udp_turn_run_trimmed_of_native run)

private theorem turn_trimmed_of_native {isIp tcpDue udpMay before after : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev ss (tcpDue, udpMay) before =
      ok (went, s', dev', ss', after)) :
    iface.egress.InterfaceOf.turn isIp (trimmedDriver driver) tcp udp s now dev ss (tcpDue, udpMay) before =
      ok (went, s', dev', ss', after) := by
  cases hTurn : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp s now dev ss tcpDue udpMay before hTurn] at returned
    rw [turn_tcp_first_eq isIp (trimmedDriver driver) tcp udp s now dev ss tcpDue udpMay before hTurn]
    obtain ⟨⟨first, s1, d1, set1, marked⟩, hLeg, hRest⟩ := Library.bind_ok_inv returned
    have hLeg' : (if tcpDue then iface.egress.InterfaceOf.tcp_turn isIp (trimmedDriver driver)
        tcp udp s now dev ss udpMay before else ok (.Nothing, s, dev, ss, before)) =
        ok (first, s1, d1, set1, marked) := by
      cases tcpDue
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLeg ⊢; exact hLeg
      · simp only [↓reduceIte] at hLeg ⊢; exact tcp_turn_trimmed_of_native hLeg
    rw [hLeg', Std.bind_ok]; simp only [uncurry_apply_pair] at hRest ⊢
    cases first with
    | Sent | Retry | Full => dsimp only at hRest ⊢; exact hRest
    | Nothing =>
      dsimp only at hRest ⊢
      cases udpMay
      · simp only [Bool.false_eq_true, ↓reduceIte] at hRest ⊢; exact hRest
      · simp only [↓reduceIte] at hRest ⊢; exact udp_turn_trimmed_of_native hRest
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp s now dev ss tcpDue udpMay before hTurn] at returned
    rw [turn_udp_first_eq isIp (trimmedDriver driver) tcp udp s now dev ss tcpDue udpMay before hTurn]
    obtain ⟨⟨first, s1, d1, set1, marked⟩, hLeg, hRest⟩ := Library.bind_ok_inv returned
    have hLeg' : (if udpMay then iface.egress.InterfaceOf.udp_turn isIp (trimmedDriver driver)
        tcp udp s now dev ss tcpDue before else ok (.Nothing, s, dev, ss, before)) =
        ok (first, s1, d1, set1, marked) := by
      cases udpMay
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLeg ⊢; exact hLeg
      · simp only [↓reduceIte] at hLeg ⊢; exact udp_turn_trimmed_of_native hLeg
    rw [hLeg', Std.bind_ok]; simp only [uncurry_apply_pair] at hRest ⊢
    cases first with
    | Sent | Retry | Full => dsimp only at hRest ⊢; exact hRest
    | Nothing =>
      dsimp only at hRest ⊢
      cases tcpDue
      · simp only [Bool.false_eq_true, ↓reduceIte] at hRest ⊢; exact hRest
      · simp only [↓reduceIte] at hRest ⊢; exact tcp_turn_trimmed_of_native hRest

private theorem egress_round_trimmed_of_native {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {changed : Bool}
    {adv : EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr)}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok adv) :
    egressRound isIp udpEmpty tcpIdle (trimmedDriver driver) now tcp udp start changed = ok adv := by
  unfold egressRound egressRoundBody at returned ⊢
  obtain ⟨tick, hTick, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, hDue, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpSt, waits⟩, hWaits, returned⟩ := Library.bind_ok_inv returned
  rw [hTick, Std.bind_ok, hDue, Std.bind_ok, hWaits, Std.bind_ok, uncurry_apply_pair]
  simp only [uncurry_apply_pair] at returned
  cases hEn : (due || waits) with
  | false => simp only [hEn, Bool.false_eq_true, ↓reduceIte] at returned ⊢; exact returned
  | true =>
    simp only [hEn, ↓reduceIte] at returned ⊢
    obtain ⟨⟨went, st, nextDev, set, marked⟩, hTurn, returned⟩ := Library.bind_ok_inv returned
    rw [turn_trimmed_of_native hTurn, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases went with
    | Nothing | Sent | Full => dsimp only at returned ⊢; exact returned
    | Retry =>
      dsimp only at returned ⊢
      obtain ⟨⟨lower, stack, lowerDev⟩, hStep, returned⟩ := Library.bind_ok_inv returned
      rw [lower_step_trimmed_of_native hStep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
      cases lower with
      | Nothing | Retry | Full => dsimp only at returned ⊢; exact returned
      | Sent =>
        dsimp only at returned ⊢
        obtain ⟨⟨continues, drainedSt, drainedDev, marked'⟩, hDrain, returned⟩ := Library.bind_ok_inv returned
        have hDrain' : iface.egress.InterfaceOf.lower_drain (trimmedDriver driver)
            { st with stack } now lowerDev true = ok (continues, drainedSt, drainedDev, marked') := by
          have hRun := lower_drain_to_run hDrain
          have hFrame : { st with stack := drainedSt.stack } = drainedSt :=
            congrArg (fun r => r.2.1) (Library.ok_inj ((lower_drain_of_run hRun).symm.trans hDrain))
          simpa only [hFrame] using lower_drain_of_run (lower_drain_trimmed_of_native hRun)
        rw [hDrain', Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢; exact returned

private theorem until_blocked_trimmed_of_native {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    UntilBlockedRun (trimmedDriver driver) now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  cases run with
  | full lower => exact .full (lower_drain_trimmed_of_native lower)
  | ready lower turns =>
    have hTurns : ∀ {s0 : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {b0},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s0 b0 out changed resume →
        UntilRun (egressRound isIp udpEmpty tcpIdle (trimmedDriver driver) now tcp udp) s0 b0 out changed resume := by
      intro s0 b0 t; clear turns; induction t with
      | stop ran => exact .stop (egress_round_trimmed_of_native ran)
      | next ran _ ih => exact .next (egress_round_trimmed_of_native ran) ih
    exact .ready (lower_drain_trimmed_of_native lower) (hTurns turns)

private theorem resume_trimmed_of_native {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    ResumeRun (trimmedDriver driver) now tcp udp isIp udpEmpty tcpIdle start out := by
  induction run with
  | @stop start finish ready changed pulled phase =>
    exact .stop pulled (egress_phase_of_run (until_blocked_trimmed_of_native
      (egress_phase_to_run (start := { start with sockets := ready }) phase)))
  | @again start mid finish ready changed pulled phase _ ih =>
    exact .again pulled (egress_phase_of_run (until_blocked_trimmed_of_native
      (egress_phase_to_run (start := { start with sockets := ready }) phase))) ih

/-- Every successful `EgressLoopRun` on `driver` is an `EgressLoopRun` on `trimmedDriver driver`. -/
theorem egress_loop_trimmed_of_native {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    EgressLoopRun (trimmedDriver driver) now tcp udp isIp udpEmpty start out before changed := by
  obtain ⟨tcpIdle, mid, resume, hChoice, hBlock, hTail⟩ := run
  refine ⟨tcpIdle, mid, resume, hChoice, until_blocked_trimmed_of_native hBlock, ?_⟩
  cases resume <;> [exact hTail; exact resume_trimmed_of_native hTail]

/-- Every successful public `InterfaceOf.poll` on `driver` returns the exact
same answer and full output state on `trimmedDriver driver`. -/
theorem poll_trimmed_of_native {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {ts : time.Instant} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState ts start.dev start.sockets = ok (answer, out.toTuple)) :
    iface.InterfaceOf.poll (trimmedDriver driver) tcp udp start.ifaceState ts start.dev start.sockets = ok (answer, out.toTuple) := by
  obtain ⟨input, mid, changed, swept, hPrep, hLoop, hSweep, hRes, hIface, hDev⟩ :=
    (public_poll_run_iff driver tcp udp start out ts answer).1 returned
  exact (public_poll_run_iff (trimmedDriver driver) tcp udp start out ts answer).2
    ⟨input, mid, changed, swept, pollBeforeEgress_trimmed_of_native hPrep,
      egress_loop_trimmed_of_native hLoop, hSweep, hRes, hIface, hDev⟩

/-- Every successful `PollSequence` on `driver` is a `PollSequence` on `trimmedDriver driver`. -/
theorem pollSequence_trimmed_of_native {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {calls : List (time.Instant × iface.PollResult)}
    (seq : PollSequence driver tcp udp start calls out) :
    PollSequence (trimmedDriver driver) tcp udp start calls out := by
  induction seq with | nil s => exact .nil s | cons step _ ih => exact .cons (poll_trimmed_of_native step) ih

/-- Translate `TxDeviceTrace (trimmedDriver driver)` to `TxGrantTrace driver` preserving emitted bytes. -/
theorem txGrantTrace_of_trimmed_txDeviceTrace {driver : device.Device D} {now : time.Instant}
    {dev out : D} {ops : List (FrameOp D)} (trace : TxDeviceTrace (trimmedDriver driver) now dev ops out)
    (exactBytes : ∀ op ∈ ops, op.bytes.len = op.len) :
    ∃ grantOps : List (GrantFrameOp D),
      TxGrantTrace driver now dev grantOps out ∧ grantOps.map GrantFrameOp.emitted = ops.map FrameOp.bytes := by
  induction trace with
  | nil d => exact ⟨[], .nil d, rfl⟩
  | @denied d done len raw' back' restOps hTx hUnavail _ ih =>
    dsimp only [trimmedDriver] at hTx
    obtain ⟨⟨raw, back⟩, hOrigTx, hMatch⟩ := Library.bind_ok_inv hTx
    simp only [uncurry_apply_pair] at hMatch
    obtain ⟨grantRest, hGrantRest, hBytesRest⟩ := ih exactBytes
    cases raw with
    | none =>
      obtain ⟨hRawEq, hBackEq⟩ := Library.ok_pair_inj hMatch
      subst hRawEq; subst hBackEq
      exact ⟨grantRest, .denied hOrigTx (.inl rfl) hGrantRest, hBytesRest⟩
    | some buf =>
      by_cases h : len ≤ buf.len
      · simp only [h, ↓reduceDIte] at hMatch
        obtain ⟨hRawEq, _⟩ := Library.ok_pair_inj hMatch
        rcases hUnavail with hNone | ⟨buf', hSome, hShort⟩
        · rw [hNone] at hRawEq; cases hRawEq
        · rw [hSome] at hRawEq
          have hBufEq := Option.some.inj hRawEq
          rw [← hBufEq, grantUsedPrefix_len] at hShort
          exact (lt_irrefl _ hShort).elim
      · simp only [h, ↓reduceDIte] at hMatch
        obtain ⟨hRawEq, hBackEq⟩ := Library.ok_pair_inj hMatch
        subst hRawEq; subst hBackEq
        exact ⟨grantRest, .denied hOrigTx (.inr ⟨buf, rfl, lt_of_not_ge h⟩) hGrantRest, hBytesRest⟩
  | @sent d done sent len buf' bytes back' restOps hTx hExact hSend _ ih =>
    dsimp only [trimmedDriver] at hTx
    obtain ⟨⟨raw, back⟩, hOrigTx, hMatch⟩ := Library.bind_ok_inv hTx
    simp only [uncurry_apply_pair] at hMatch
    have hBytesLen : bytes.len = len := exactBytes _ (List.Mem.head _)
    obtain ⟨grantRest, hGrantRest, hBytesRest⟩ :=
      ih (fun op hMem => exactBytes op (List.Mem.tail _ hMem))
    cases raw with
    | none => cases (Library.ok_pair_inj hMatch).1
    | some buf =>
      by_cases h : len ≤ buf.len
      · simp only [h, ↓reduceDIte] at hMatch
        obtain ⟨_, hBackEq⟩ := Library.ok_pair_inj hMatch
        rw [← hBackEq] at hSend
        exact ⟨⟨d, len, buf, bytes, grantWriteback buf bytes, sent⟩ :: grantRest,
          .sent hOrigTx h hBytesLen rfl hSend hGrantRest,
          by simp only [List.map_cons, hBytesRest]⟩
      · simp only [h, ↓reduceDIte] at hMatch
        have hBufEq : buf = buf' := Option.some.inj (Library.ok_pair_inj hMatch).1
        rw [← hBufEq] at hExact
        exact (h (le_of_eq hExact.symm)).elim

end TrimmedDriver

#print axioms trimmedDriver_exactTxGrant
#print axioms iface_new_trimmed
#print axioms pollBeforeEgress_trimmed_of_native
#print axioms rxDeviceTrace_trimmed_iff
#print axioms lower_step_trimmed_of_native
#print axioms tcp_step_trimmed_of_native
#print axioms udp_step_trimmed_of_native
#print axioms egress_loop_trimmed_of_native
#print axioms poll_trimmed_of_native
#print axioms pollSequence_trimmed_of_native
#print axioms txGrantTrace_of_trimmed_txDeviceTrace

end StackGlue.Poll
