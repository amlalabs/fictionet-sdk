import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollTurnTrace

/-! A UDP device step can be replayed with any TCP socket state. This
lets the joined prepare keep its quiet TCP row writeback while the native
UDP call keeps the TCP table it received. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSockets" => sockets.tcp.TcpSockets TM TE B G C O

private theorem send_udp_ip_with_tcp
    {s s' : stackOn! lm im} {dev dev' : D} {set set' : Socks} {plan : tx.IpPlan} {sent : Bool}
    (send : iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp s set plan now dev =
      ok (sent, s', set', dev')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp s { set with tcp := replacement } plan now dev =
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
    {s s' : stackOn! lm im} {dev dev' : D} {set set' : Socks} {plan : tx.EthPlan} {sent : Bool}
    (send : iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev =
      ok (sent, s', set', dev')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s { set with tcp := replacement } plan now dev =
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
    (isIp : Bool) {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (went, s', dev', set')) (replacement : TcpSockets) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev { set with tcp := replacement } =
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
    (isIp : Bool) {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (went, s', dev', set')) : set'.tcp = set.tcp := by
  have kept := udp_step_with_tcp isIp step set.tcp
  change iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
    ok (went, s', dev', { set' with tcp := set.tcp }) at kept
  exact congrArg (fun result : iface.Went × ifaceOn! lm im × D × Socks => result.2.2.2.tcp)
    (Library.ok_inj (step.symm.trans kept))

#print axioms udp_step_with_tcp
#print axioms udp_step_tcp_eq
end StackGlue.Poll
