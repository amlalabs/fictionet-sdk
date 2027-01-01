import StackProofs.Top.Glue.PollDeviceGrantTrace
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # Exact native simulation through the proof-level `trimmedDriver`

Constructs `trimmedDriver` keeping `capabilities`, `receive`, `release`, and
`send` identical while slicing adequate transmit grants (`len ≤ buf.len`) to
`grantUsedPrefix` and restoring the untouched tail via `grantWriteback`.
Proves `ExactTxGrant (trimmedDriver driver) ts`, exact native simulation across
`InterfaceOf.new`, `tcp_step` and `udp_step`, and translation back to
`TxGrantTrace driver`. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section TrimmedDriver

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}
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
theorem trimmedDriver_exactTxGrant (driver : device.Device D) (ts : fictionet_core.Time) :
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
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (dev : D) (now : fictionet_core.Time) :
    iface.InterfaceOf.new lm.mem im.mem (trimmedDriver driver) arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now =
      iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now := by
  unfold iface.InterfaceOf.new
  rfl

/-- `RxDeviceTrace` is identical on `trimmedDriver driver` and `driver`. -/
theorem rxDeviceTrace_trimmed_iff (driver : device.Device D) (ts : fictionet_core.Time)
    {dev dev' : D} {rx : List (Slice U8)} :
    RxDeviceTrace (trimmedDriver driver) ts dev rx dev' ↔ RxDeviceTrace driver ts dev rx dev' := by
  constructor <;> (intro h; induction h with
    | none hNone => exact .none hNone
    | frame hSome hRel _ ih => exact .frame hSome hRel ih)

private theorem lent_trimmed_denied {driver : device.Device D} {dev : D} {now : fictionet_core.Time}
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

private theorem lent_trimmed_granted {driver : device.Device D} {dev : D} {now : fictionet_core.Time}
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

private theorem send_tcp_eth_trimmed {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : stackOn! lm im} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  cases StackEffect.Tx.SendTcpEth.of_run h with
  | refused lent =>
    cases transmit_receipt_of_lent lent with
    | denied hTx hUnavail => exact (StackEffect.Tx.SendTcpEth.refused (lent_trimmed_denied hTx hUnavail)).run
  | sent lent emitted sends =>
    cases transmit_receipt_of_lent lent with
    | granted hTx hEnough =>
      obtain ⟨_, _, hEmitPre, hWb⟩ := emit_tcp_eth_prefix_local hEnough emitted
      exact (StackEffect.Tx.SendTcpEth.sent (lent_trimmed_granted hTx hEnough) hEmitPre (by rw [hWb] at sends; exact sends)).run

private theorem send_tcp_ip_trimmed {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : stackOn! lm im} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  cases StackEffect.Tx.SendTcpIp.of_run h with
  | refused lent =>
    cases transmit_receipt_of_lent lent with
    | denied hTx hUnavail => exact (StackEffect.Tx.SendTcpIp.refused (lent_trimmed_denied hTx hUnavail)).run
  | sent lent emitted sends =>
    cases transmit_receipt_of_lent lent with
    | granted hTx hEnough =>
      obtain ⟨_, _, hEmitPre, hWb⟩ := emit_tcp_ip_prefix_local hEnough emitted
      exact (StackEffect.Tx.SendTcpIp.sent (lent_trimmed_granted hTx hEnough) hEmitPre (by rw [hWb] at sends; exact sends)).run

private theorem send_udp_eth_trimmed {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : stackOn! lm im} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
  cases StackEffect.Tx.SendUdpEth.of_run h with
  | refused lent =>
    cases transmit_receipt_of_lent lent with
    | denied hTx hUnavail => exact (StackEffect.Tx.SendUdpEth.refused (lent_trimmed_denied hTx hUnavail)).run
  | sent lent emitted sends =>
    cases transmit_receipt_of_lent lent with
    | granted hTx hEnough =>
      obtain ⟨_, _, hEmitPre, hWb⟩ := emit_udp_eth_prefix_local hEnough emitted
      exact (StackEffect.Tx.SendUdpEth.sent (lent_trimmed_granted hTx hEnough) hEmitPre (by rw [hWb] at sends; exact sends)).run

private theorem send_udp_ip_trimmed {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : stackOn! lm im} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.IpPlan} {dev dev' : D} {sent : Bool}
    (h : iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp s ss plan now dev = ok (sent, s', ss', dev')) :
    iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem (trimmedDriver driver) tcp udp s ss plan now dev = ok (sent, s', ss', dev') := by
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
theorem tcp_step_trimmed_of_native {isIp : Bool} {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev ss =
      ok (went, s', dev', ss')) :
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (trimmedDriver driver) tcp udp s now dev ss =
      ok (went, s', dev', ss') := by
  unfold iface.egress.InterfaceOf.tcp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry | Local _ => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_tcp_eth_trimmed hSend, Std.bind_ok]; exact returned
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry | Local _ => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_tcp_ip_trimmed hSend, Std.bind_ok]; exact returned

/-- Every successful `udp_step` on `driver` returns the exact same result on
`trimmedDriver driver`. -/
theorem udp_step_trimmed_of_native {isIp : Bool} {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev ss =
      ok (went, s', dev', ss')) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (trimmedDriver driver) tcp udp s now dev ss =
      ok (went, s', dev', ss') := by
  unfold iface.egress.InterfaceOf.udp_step at returned ⊢
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry | Local _ => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_udp_eth_trimmed hSend, Std.bind_ok]; exact returned
  | true =>
    simp only [↓reduceIte] at returned ⊢
    obtain ⟨⟨plan, st, host⟩, hPrep, returned⟩ := Library.bind_ok_inv returned
    rw [hPrep, Std.bind_ok]; simp only [uncurry_apply_pair] at returned ⊢
    cases plan with
    | None | Retry | Local _ => exact returned
    | Emit plan =>
      dsimp only at returned ⊢
      obtain ⟨⟨sent, st', set', dev1⟩, hSend, returned⟩ := Library.bind_ok_inv returned
      rw [send_udp_ip_trimmed hSend, Std.bind_ok]; exact returned

/-- Translate `TxDeviceTrace (trimmedDriver driver)` to `TxGrantTrace driver` preserving emitted bytes. -/
theorem txGrantTrace_of_trimmed_txDeviceTrace {driver : device.Device D} {now : fictionet_core.Time}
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
#print axioms rxDeviceTrace_trimmed_iff
#print axioms tcp_step_trimmed_of_native
#print axioms udp_step_trimmed_of_native
#print axioms txGrantTrace_of_trimmed_txDeviceTrace

end StackGlue.Poll
