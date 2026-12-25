import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpCount

/-! # Installed static-route preservation across `pollBeforeEgress`

Lifts `SameSettled` (`routes4`, `routes4_len`, `routes6`, `routes6_len`,
`route_limits`) unconditionally across frame delivery, `receive_frames`,
`drain_link_up`, `pull_phase`, and `pollBeforeEgress` when `changed = false`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open LinkLayerState
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollPullInstalledRoutes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem sync_link_due_keeps_ip_routes {s s' : Stack R MB}
    (h : Stack.sync_link_due s = ok s') : s'.ip = s.ip := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; rfl)

theorem deliver_ip_packet_keeps_installed_routes {U : Type} (upperInst : Upper U)
    {ip ip' : StackDriven.IpState R MB} {u u' : U} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {ref : Option fictionet_interface_packets.Taken}
    (hDel : deliver_ip_packet upperInst ip u now packet = ok (ref, ip', u')) :
    SameSettled ip ip' := by
  have hErrorTaken : ∀ {ip0 ip1 : StackDriven.IpState R MB} {u0 u1 : U},
      error_taken upperInst ip0 u0 now = ok (ip1, u1) → SameSettled ip0 ip1 := by
    intro ip0 ip1 u0 u1 het
    unfold error_taken at het
    obtain ⟨⟨o, _⟩, -, het⟩ := Library.bind_ok_inv het
    simp only [Std.uncurry_apply_pair] at het
    cases o with
    | none => cases (Library.ok_pair_inj het).1; exact SameSettled.refl _
    | some _ =>
      obtain ⟨_, hptb, het⟩ := Library.bind_ok_inv het
      cases (Library.ok_pair_inj het).1
      exact (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws hptb)).settled
  unfold deliver_ip_packet at hDel
  obtain ⟨⟨a, ip1⟩, harr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have h1 := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws harr)).settled
  cases a with
  | Done =>
    obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1
  | Refused _ =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1
  | Up _ =>
    obtain ⟨err, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨⟨o, _⟩, -, hDel⟩ := Library.bind_ok_inv hDel
    simp only [Std.uncurry_apply_pair] at hDel
    obtain ⟨ip2, hans, hDel⟩ := Library.bind_ok_inv hDel
    have h2 : SameSettled ip ip2 := by
      unfold answer_ip_refusal at hans
      cases o with
      | none => cases Library.ok_inj hans; exact h1
      | some _ => exact h1.trans (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws hans))
    cases err with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact h2
    | true =>
      obtain ⟨⟨_, _⟩, het, hDel⟩ := Library.bind_ok_inv hDel
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact h2.trans (hErrorTaken het)
  | Held =>
    obtain ⟨⟨_, _⟩, hheld, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    unfold deliver_ip_held at hheld
    obtain ⟨_, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨_, _⟩, -, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨⟨_, _⟩, het, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨_, hrel, hheld⟩ := Library.bind_ok_inv hheld
    cases (Library.ok_pair_inj hheld).1
    exact (h1.trans (hErrorTaken het)).trans (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hrel))

private theorem finish_ip_packet_keeps_ip {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {l : ArrayLink} {i : StackDriven.IpState R MB} {u u' : U}
    {ref : Option fictionet_interface_packets.Taken}
    (hFin : (do
        let (st1, u1) ← match ref with
          | none => ok ({ st with link := l, ip := i }, u)
          | some why => Stack.ip_refused upperInst { st with link := l, ip := i } u st.last_now why
        let st2 ← Stack.sync_link_due st1
        ok (st2, u1)) = ok (st', u')) :
    st'.ip = i := by
  obtain ⟨⟨st1, _⟩, h1, hFin⟩ := Library.bind_ok_inv hFin
  simp only [Std.uncurry_apply_pair] at hFin
  obtain ⟨_, hsync, hFin⟩ := Library.bind_ok_inv hFin
  cases (Library.ok_pair_inj hFin).1
  rw [sync_link_due_keeps_ip_routes hsync]
  cases ref with
  | none => cases (Library.ok_pair_inj h1).1; rfl
  | some _ =>
    dsimp only at h1
    unfold Stack.ip_refused at h1
    pop h1; pop h1; cases (Library.ok_pair_inj h1).1; rfl

theorem deliver_frame_keeps_installed_routes {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame upperInst st u frame = ok (st', u')) :
    SameSettled st.ip st'.ip := by
  unfold Stack.deliver_frame at hDel
  obtain ⟨⟨a, _⟩, -, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨⟨_, _⟩, hstep, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨_, hsync, hDel⟩ := Library.bind_ok_inv hDel
  cases (Library.ok_pair_inj hDel).1
  rw [sync_link_due_keeps_ip_routes hsync]
  cases a with
  | Done =>
    unfold Stack.link_took at hstep
    obtain ⟨_, hunb, hstep⟩ := Library.bind_ok_inv hstep
    pop hstep; cases (Library.ok_pair_inj hstep).1
    exact (SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads hunb).settled
  | Held =>
    pop hstep; cases (Library.ok_pair_inj hstep).1; exact SameSettled.refl _
  | Refused _ =>
    cases (Library.ok_pair_inj hstep).1; exact SameSettled.refl _
  | Up _ =>
    obtain ⟨⟨o, _, _⟩, hipDel, hstep⟩ := Library.bind_ok_inv hstep
    simp only [Std.uncurry_apply_pair] at hstep
    have h1 := deliver_ip_packet_keeps_installed_routes upperInst hipDel
    cases o with
    | none => cases (Library.ok_pair_inj hstep).1; exact h1
    | some _ =>
      dsimp only at hstep
      unfold Stack.ip_refused at hstep
      pop hstep; pop hstep; cases (Library.ok_pair_inj hstep).1; exact h1

private theorem deliver_frame_eth_keeps_installed_routes {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_eth upperInst st u frame = ok (st', u')) :
    SameSettled st.ip st'.ip := by
  unfold Stack.deliver_frame_eth at hDel
  dsimp only at hDel
  split at hDel
  · split at hDel
    · pop hDel
      split at hDel
      · iterate 20 pop hDel
        split at hDel
        · pop hDel; pop hDel
          obtain ⟨⟨_, _, _⟩, hipDel, hDel⟩ := Library.bind_ok_inv hDel
          simp only [Std.uncurry_apply_pair] at hDel
          rw [finish_ip_packet_keeps_ip upperInst hDel]
          exact deliver_ip_packet_keeps_installed_routes upperInst hipDel
        · exact deliver_frame_keeps_installed_routes upperInst hDel
      · exact deliver_frame_keeps_installed_routes upperInst hDel
    · exact deliver_frame_keeps_installed_routes upperInst hDel
  · exact deliver_frame_keeps_installed_routes upperInst hDel

private theorem deliver_frame_ip_keeps_installed_routes {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_ip upperInst st u frame = ok (st', u')) :
    SameSettled st.ip st'.ip := by
  unfold Stack.deliver_frame_ip at hDel
  obtain ⟨empty, -, hDel⟩ := Library.bind_ok_inv hDel
  cases empty with
  | true => exact deliver_frame_keeps_installed_routes upperInst hDel
  | false =>
    pop hDel
    split at hDel
    · iterate 2 pop hDel
      split at hDel
      · obtain ⟨⟨_, _, _⟩, hipDel, hDel⟩ := Library.bind_ok_inv hDel
        simp only [Std.uncurry_apply_pair] at hDel
        rw [finish_ip_packet_keeps_ip upperInst hDel]
        exact deliver_ip_packet_keeps_installed_routes upperInst hipDel
      · exact deliver_frame_keeps_installed_routes upperInst hDel
    · exact deliver_frame_keeps_installed_routes upperInst hDel

theorem receive_frames_keeps_installed_routes (isIp acquiring : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {ss ss' : Socks} {received : Bool}
    (hRx : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s ts dev ss =
      ok (received, s', dev', ss')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hRun := (receive_frames_loop_iff isIp acquiring driver tcp udp ts s dev ss false
    (received, s', dev', ss')).mp hRx
  have hAux : ∀ {s0 : iface.InterfaceOf R MB} {d0 ss0 rec0 res},
      ReceiveLoopRun isIp acquiring driver tcp udp ts s0 d0 ss0 rec0 res →
      SameSettled s0.stack.ip res.2.1.stack.ip ∧
        res.2.1.cx = s0.cx ∧ res.2.1.changed = s0.changed := by
    intro s0 d0 ss0 rec0 res run
    induction run with
    | stop _ => exact ⟨SameSettled.refl _, rfl, rfl⟩
    | @step s1 st1 _ _ _ _ _ _ _ _ _ delivered _ _ ih =>
      have hDel : SameSettled s1.stack.ip st1.ip := by
        unfold deliverForBranch at delivered
        cases acquiring with
        | true => exact deliver_frame_keeps_installed_routes (socketUpper tcp udp) delivered
        | false =>
          cases isIp with
          | true => exact deliver_frame_ip_keeps_installed_routes (socketUpper tcp udp) delivered
          | false => exact deliver_frame_eth_keeps_installed_routes (socketUpper tcp udp) delivered
      exact ⟨hDel.trans ih.1, ih.2.1, ih.2.2⟩
  exact hAux hRun

theorem drain_link_up_keeps_installed_routes {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U}
    (hDrain : Stack.drain_link_up upperInst st u = ok (st', u')) :
    SameSettled st.ip st'.ip := by
  unfold Stack.drain_link_up at hDrain
  obtain ⟨⟨lFin, iFin, uFin⟩, hloop, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨_, hsync, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hDrain
  rw [sync_link_due_keeps_ip_routes hsync]
  have hRun := (StackEffect.drain_link_up_loop_iff upperInst st.link st.ip u st.last_now
    (lFin, iFin, uFin)).mp hloop
  have hLoop : ∀ {l0 : ArrayLink} {i0 : StackDriven.IpState R MB} {u0 : U}
      {res : ArrayLink × StackDriven.IpState R MB × U},
      StackEffect.DrainRun upperInst st.last_now l0 i0 u0 res →
      SameSettled i0 res.2.1 := by
    intro l0 i0 u0 res run
    induction run with
    | stop _ => exact SameSettled.refl _
    | taken hpull _ _ => exact (link_pull_ne_taken hpull rfl).elim
    | up _ hdeliv hread _ _ _ ih =>
      have hi1 := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (deliver_link_up_notice_true_to_arrive hdeliv))).settled
      exact hi1.trans ((SameFitted.of_host (ip_take_failed_v6_keeps_now hread)).settled.trans ih)
  exact hLoop hRun

/-- The lower maintenance stages preserve the installed route table for any
actual upper callback. -/
theorem stack_poll_maintenance_now_keeps_installed_routes {U : Type} (upper : Upper U)
    {before after : Stack R MB} {u u' : U} {changed : Bool}
    (hMaint : Stack.poll_maintenance_now upper before u = ok (changed, after, u')) :
    SameSettled before.ip after.ip := by
  unfold Stack.poll_maintenance_now at hMaint
  obtain ⟨⟨_, lower, _⟩, pull, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨⟨_, _⟩, hsync6, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hMaint)
  unfold Stack.pull at pull
  obtain ⟨⟨drained, _⟩, hdrain, pull⟩ := Library.bind_ok_inv pull
  pop pull
  have lowerEq : drained = lower := congrArg (fun result => result.2.1) (Library.ok_inj pull)
  have hLow : SameSettled before.ip lower.ip := by
    rw [← lowerEq]
    split at hdrain
    · exact drain_link_up_keeps_installed_routes upper hdrain
    · obtain ⟨rfl, -⟩ := Library.ok_pair_inj hdrain; exact SameSettled.refl _
  unfold Stack.sync6 at hsync6
  pop hsync6
  split at hsync6
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6; exact hLow
  · obtain ⟨_, hcop, hsync6⟩ := Library.bind_ok_inv hsync6
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6
    rw [(copied_preserves_layers hcop).2.1]
    exact hLow

/-- Standalone maintenance preserves the installed routes of the interface it
reached after the pending configure decision. -/
theorem PublicMaintenanceRun.keeps_configured_routes
    {before timed configured after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    (stages : PublicMaintenanceRun before timestamp timed configured records lower changed after) :
    SameSettled configured.stack.ip after.stack.ip := by
  obtain ⟨_, pull⟩ := maintenancePull_iff.mpr ⟨records, stages.pull⟩
  have native : Stack.poll_maintenance_now NoTransports.Insts.Fictionet_stackUpper configured.stack () =
      ok (changed, after.stack, ()) := by
    unfold Stack.poll_maintenance_now
    simp only [pull, stages.sync, Std.bind_ok, Std.uncurry_apply_pair]
  exact stack_poll_maintenance_now_keeps_installed_routes _ native

theorem pull_phase_keeps_installed_routes
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ss ss' : Socks} {udpEmpty : Bool}
    (hPull : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', ss')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  unfold iface.InterfaceOf.pull_phase at hPull
  obtain ⟨⟨chg, st1, ss1⟩, hMaint, hPull⟩ := Library.bind_ok_inv hPull
  simp only [Std.uncurry_apply_pair] at hPull
  have hM := stack_poll_maintenance_now_keeps_installed_routes (socketUpper tcp udp) hMaint
  cases chg with
  | false =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
    exact ⟨hM, rfl, rfl⟩
  | true =>
    pop hPull; obtain ⟨needs, -, hPull⟩ := Library.bind_ok_inv hPull
    cases needs with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
      exact ⟨hM, rfl, rfl⟩
    | true =>
      pop hPull; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
      exact ⟨hM, rfl, rfl⟩

theorem set_acquiring4_keeps_installed_routes {st st' : Stack R MB} {active : Bool}
    (hset : Stack.set_acquiring4 st active = ok st') :
    SameSettled st.ip st'.ip := by
  unfold Stack.set_acquiring4 at hset
  cases hm : st.link.medium <;> (
    rw [hm] at hset
    obtain ⟨_, hi, hset⟩ := Library.bind_ok_inv hset
    cases Library.ok_inj hset
    exact (SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws hi)).settled)

end PollPullInstalledRoutes

#print axioms sync_link_due_keeps_ip_routes
#print axioms deliver_ip_packet_keeps_installed_routes
#print axioms deliver_frame_keeps_installed_routes
#print axioms receive_frames_keeps_installed_routes
#print axioms drain_link_up_keeps_installed_routes
#print axioms pull_phase_keeps_installed_routes
#print axioms set_acquiring4_keeps_installed_routes

end StackGlue.Poll
