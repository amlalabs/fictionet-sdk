import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import LinkLayer.Lemmas.Arp.Hint.Header

/-! # The lower state and the device after a TCP step that sent nothing

The device had no buffer, or one too short: TCP keeps the prepared segment,
Link keeps its log and history, and the device records the refused request and
no frame. When the step answers `.Nothing` or `.Retry` the device is not
asked at all. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}

/-- What the step left when the device gave no usable buffer. -/
structure TcpFullLowerReturn {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (s s' : iface.InterfaceOf R MB) (ts : time.Instant)
    (dev dev' : D) (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (linkLog : List E) (linkHistory : List PollLinkEv) : Prop where
  /-- The prepared segment stays with TCP. -/
  prepared : ∃ unit, (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host
    s.stack.last_now = ok (some unit, set'.tcp.host)
  sockets : set' = { set with tcp := { set.tcp with host := set'.tcp.host } }
  /-- Only Link's neighbour hint may differ. -/
  interface : s' = { s with stack := { s.stack with link := { s.stack.link with
    neighbour_hint := s'.stack.link.neighbour_hint }, turn := .First } }
  link : pack.Rel₁ s'.stack.link linkLog linkHistory
  coherent : LinkLayerArp.LinkCoherent s'.stack.link
  /-- The device's literal writeback of what it had lent, if anything. -/
  refused : ∃ len raw back, driver.transmit dev ts len = ok (raw, back) ∧
    (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) ∧ dev' = back raw
  device : LinkDeviceTransmitTrace driver ts dev dev' [] []

theorem tcp_step_full_lower_of_run (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {linkBase : StackDriven.LinkState} {mtu : U32} (pack : LinkBundlePack linkBase mtu E)
    {ll : List E} {lh : List PollLinkEv}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (.Full, s', dev', set'))
    (link : pack.Rel₁ s.stack.link ll lh) (coherent : LinkLayerArp.LinkCoherent s.stack.link) :
    TcpFullLowerReturn pack driver tcp s s' ts dev dev' set set' ll lh := by
  have keeps {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {next : StackDriven.LinkState}
      (sendTo : fictionet_layer_link.Link.send_to StackEffect.Tx.linkMem s.stack.link rq = ok (.Now mac, next))
      {len least : Usize} (header : StackDriven.Prepare.linkTakes.LayerInst.header s.stack.link rq =
        ok (.Now ⟨len, (), least⟩, next)) :
      pack.Rel₁ next ll lh ∧ LinkLayerArp.LinkCoherent next := by
    obtain ⟨answer, after, ran, reached, _⟩ := pack.m₁.header rq link
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (header.symm.trans ran)
    refine ⟨reached, ?_⟩
    obtain ⟨_, again, _, _, kept⟩ := LinkLayerArp.header_from_run_stable s.stack.link rq coherent _
      ((LinkEffect.header_effect StackEffect.Tx.linkMem s.stack.link rq _).mp
        (LinkEffect.header_answer_of_ok StackEffect.Tx.linkMem s.stack.link _ rq _ header))
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (header.symm.trans again)
    exact kept
  cases tcp_step_full_operations isIp driver tcp udp step with
  | bareIp _ unit _ total prepared _ raw back ready _ _ _ _ _ _ _ _ _ asked missing _ dev_ _ _ state socks =>
    subst state socks dev_
    exact ⟨⟨unit, ready⟩, rfl, rfl, link, coherent, ⟨total, raw, back, asked, missing, rfl⟩,
      .denied asked missing (.nil _), rfl⟩
  | ethernet _ unit _ _ next _ _ _ total prepared _ raw back ready _ _ _ _ _ sendTo _ header _ hint _ _ _ _ _
      asked missing _ dev_ _ _ state socks =>
    subst state socks dev_
    obtain ⟨reached, kept⟩ := keeps sendTo header
    exact ⟨⟨unit, ready⟩, rfl, congrArg (fun l : StackDriven.LinkState =>
      { s with stack := { s.stack with link := l, turn := .First } }) hint, reached, kept,
      ⟨_, raw, back, asked, missing, rfl⟩, .denied asked missing (.nil _), rfl⟩

theorem tcp_step_unasked_device_of_run (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set = ok (went, s', dev', set'))
    (nothing : went = .Nothing ∨ went = .Retry) :
    dev' = dev ∧ LinkDeviceTransmitTrace driver ts dev dev' [] [] := by
  have same : dev' = dev := by
    unfold iface.egress.InterfaceOf.tcp_step at step
    cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
    all_goals
      obtain ⟨⟨answer, _, _⟩, _, step⟩ := Library.bind_ok_inv step
      cases answer with
      | None | Retry =>
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at step
        exact step.2.2.1.symm
      | Emit _ =>
        obtain ⟨⟨sent, _, _, _⟩, _, step⟩ := Library.bind_ok_inv step
        cases sent <;>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step <;>
          rcases nothing with rfl | rfl <;> cases step.1
  exact ⟨same, by rw [same]; exact .nil _, rfl⟩

#print axioms tcp_step_full_lower_of_run
#print axioms tcp_step_unasked_device_of_run

end StackGlue.Poll
