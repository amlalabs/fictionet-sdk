import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollTurnTrace

/-! A UDP device step can be replayed with any TCP socket state. This
lets the joined prepare keep its quiet TCP row writeback while the native
UDP call keeps the TCP table it received. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev withNativeTcpRows (set : Socks) (rows : C) : Socks :=
  { set with tcp := { set.tcp with host := { set.tcp.host with rows } } }

private theorem related_with_native_tcp_rows
    {s : iface.InterfaceOf R MB} {set : Socks} {control : Control} {joined : Layers} {rows : C}
    (related : RelatedByRows TcpRows s set control joined) (same : RowsAgree TcpRows set.tcp.host.rows rows) :
    RelatedByRows TcpRows s (withNativeTcpRows set rows) control joined :=
  ⟨same.symm.trans related.1, related.2⟩

private theorem send_udp_ip_with_tcp
    {s s' : Stack R MB} {dev dev' : D} {set set' : Socks} {plan : tx.IpPlan} {sent : Bool}
    (send : iface.egress.InterfaceOf.send_udp_ip driver tcp udp s set plan now dev =
      ok (sent, s', set', dev')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.send_udp_ip driver tcp udp s { set with tcp := replacement } plan now dev =
      ok (sent, s', { set' with tcp := replacement }, dev') := by
  unfold iface.egress.InterfaceOf.send_udp_ip at send ⊢
  obtain ⟨⟨buffer, _⟩, lent, send⟩ := Library.bind_ok_inv send
  simp only [uncurry_apply_pair] at send
  rw [lent, bind_ok, uncurry_apply_pair]
  cases buffer with
  | none =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj send)
    rfl
  | some _ =>
    obtain ⟨⟨_, _, _⟩, emit, send⟩ := Library.bind_ok_inv send
    simp only [uncurry_apply_pair] at send
    obtain ⟨_, sent, send⟩ := Library.bind_ok_inv send
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj send)
    simp only [emit, bind_ok, uncurry_apply_pair, sent]

private theorem send_udp_eth_with_tcp
    {s s' : Stack R MB} {dev dev' : D} {set set' : Socks} {plan : tx.EthPlan} {sent : Bool}
    (send : iface.egress.InterfaceOf.send_udp_eth driver tcp udp s set plan now dev =
      ok (sent, s', set', dev')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.send_udp_eth driver tcp udp s { set with tcp := replacement } plan now dev =
      ok (sent, s', { set' with tcp := replacement }, dev') := by
  unfold iface.egress.InterfaceOf.send_udp_eth at send ⊢
  obtain ⟨⟨buffer, _⟩, lent, send⟩ := Library.bind_ok_inv send
  simp only [uncurry_apply_pair] at send
  rw [lent, bind_ok, uncurry_apply_pair]
  cases buffer with
  | none =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj send)
    rfl
  | some _ =>
    obtain ⟨⟨_, _, _⟩, emit, send⟩ := Library.bind_ok_inv send
    simp only [uncurry_apply_pair] at send
    obtain ⟨_, sent, send⟩ := Library.bind_ok_inv send
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj send)
    simp only [emit, bind_ok, uncurry_apply_pair, sent]

/-- Changing the TCP socket state does not change what UDP writes, the
device calls, or the returned decision in either medium. -/
theorem udp_step_with_tcp
    (isIp : Bool) {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev { set with tcp := replacement } =
      ok (went, s', dev', { set' with tcp := replacement }) := by
  unfold iface.egress.InterfaceOf.udp_step at step ⊢
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step ⊢
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    simp only [prepared, bind_ok, uncurry_apply_pair]
    cases plan with
    | None | Retry =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
      rfl
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, sentRun, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      dsimp only
      first
      | have framed := send_udp_ip_with_tcp sentRun replacement
        dsimp only at framed
        rw [framed, bind_ok, uncurry_apply_pair]
      | have framed := send_udp_eth_with_tcp sentRun replacement
        dsimp only at framed
        rw [framed, bind_ok, uncurry_apply_pair]
      cases sent <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at step ⊢
         obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
         rfl)

theorem udp_step_tcp_eq
    (isIp : Bool) {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (went, s', dev', set')) : set'.tcp = set.tcp := by
  have kept := udp_step_with_tcp isIp step set.tcp
  change iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
    ok (went, s', dev', { set' with tcp := set.tcp }) at kept
  exact congrArg (fun result : iface.Went × iface.InterfaceOf R MB × D × Socks => result.2.2.2.tcp)
    (Library.ok_inj (step.symm.trans kept))

/-- An active pair leg can change its native TCP tables to equal row
observations without changing any joined operation or device receipt. -/
theorem TurnStepJoinedByRows.withNativeTcpRows
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {control control' : Control} {joined joined' : Layers} {frames : List (FrameOp D)}
    {preRows postRows : C} {went : iface.Went}
    (step : TurnStepJoinedByRows driver tcp udp now s dev set control joined went frames
      s' dev' set' control' joined')
    (active : went ≠ .Nothing)
    (pre : RowsAgree TcpRows set.tcp.host.rows preRows)
    (post : RowsAgree TcpRows set'.tcp.host.rows postRows) :
    TurnStepJoinedByRows driver tcp udp now s dev (withNativeTcpRows set preRows) control joined went frames
      s' dev' (withNativeTcpRows set' postRows) control' joined' := by
  cases step with
  | sent related prep mid clock transmit len emit send kept clear =>
    exact .sent (related_with_native_tcp_rows related pre) prep mid clock transmit len
      emit send (related_with_native_tcp_rows kept post) clear
  | fullNone related prep transmit devEq kept pending =>
    exact .fullNone (related_with_native_tcp_rows related pre) prep transmit devEq
      (related_with_native_tcp_rows kept post) pending
  | fullShort related prep transmit short devEq kept pending =>
    exact .fullShort (related_with_native_tcp_rows related pre) prep transmit short devEq
      (related_with_native_tcp_rows kept post) pending
  | retry related prep kept lower upper pending clear =>
    exact .retry (related_with_native_tcp_rows related pre) prep
      (related_with_native_tcp_rows kept post) lower upper pending clear
  | nothingJoined | nothingHalf => exact (active rfl).elim

#print axioms udp_step_with_tcp
#print axioms udp_step_tcp_eq
#print axioms TurnStepJoinedByRows.withNativeTcpRows

end StackGlue.Poll
