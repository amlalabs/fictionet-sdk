import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedOps
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollLinkPullBranch
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.SyncLinkDue

/-! # Receiving, pulling and maintenance

The stages of a public call that take frames and drain the link, walked as
`PollPublicRouteLifecyclePollPullRoutes` walks them for the static routes. -/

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

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What a stage of a public call does to the stack: its clock stays, and IP's times are as after
calls of IP at that clock. -/
def StackTimed (a b : Stack R MB) : Prop := b.last_now = a.last_now ∧ IpTimed a.last_now a.ip b.ip

theorem StackTimed.refl (a : Stack R MB) : StackTimed a a := ⟨rfl, .refl _⟩

theorem StackTimed.trans {a b c : Stack R MB} (ab : StackTimed a b) (bc : StackTimed b c) :
    StackTimed a c := by
  obtain ⟨clock, first⟩ := ab
  obtain ⟨clock2, next⟩ := bc
  rw [clock] at next
  exact ⟨clock2.trans clock, first.trans next⟩

theorem sync_link_due_keeps {s s' : Stack R MB} (h : Stack.sync_link_due s = ok s') :
    s'.ip = s.ip ∧ s'.last_now = s.last_now := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; exact ⟨rfl, rfl⟩)

/-- Only the clock and IP are read. -/
theorem StackTimed.to {a b c : Stack R MB} (timed : StackTimed a b)
    (same : c.ip = b.ip ∧ c.last_now = b.last_now) : StackTimed a c := by
  obtain ⟨ip, clock⟩ := same
  unfold StackTimed
  rw [ip, clock]; exact timed

theorem StackTimed.of_same {a b : Stack R MB} (same : b.ip = a.ip ∧ b.last_now = a.last_now) :
    StackTimed a b := (StackTimed.refl a).to same

theorem ip_take_failed_v6_timed {now : U64} {ip ip' : StackEffect.StackIp R MB} {failure : Option U64}
    (ran : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (failure, ip')) : IpTimed now ip ip' := by
  rw [(Library.ok_pair_inj (ran.symm.trans (IpEffect.ip_take_failed_v6_effect (ipMem R MB) ip))).2]
  exact .of_host (HostTimed.refl _) rfl

theorem deliver_ip_packet_timed {U : Type} (upperInst : Upper U)
    {ip ip' : StackDriven.IpState R MB} {u u' : U} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {ref : Option fictionet_interface_packets.Taken}
    (hDel : deliver_ip_packet upperInst ip u now packet = ok (ref, ip', u')) :
    IpTimed now ip ip' := by
  have hErrorTaken : ∀ {ip0 ip1 : StackDriven.IpState R MB} {u0 u1 : U},
      error_taken upperInst ip0 u0 now = ok (ip1, u1) → IpTimed now ip0 ip1 := by
    intro ip0 ip1 u0 u1 het
    unfold error_taken at het
    obtain ⟨⟨o, _⟩, -, het⟩ := Library.bind_ok_inv het
    simp only [Std.uncurry_apply_pair] at het
    cases o with
    | none => cases (Library.ok_pair_inj het).1; exact .refl _
    | some _ =>
      obtain ⟨_, hptb, het⟩ := Library.bind_ok_inv het
      cases (Library.ok_pair_inj het).1
      exact ip_path_too_big_timed hptb
  unfold deliver_ip_packet at hDel
  obtain ⟨⟨a, ip1⟩, harr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have h1 := ip_arrive_timed harr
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
    have h2 : IpTimed now ip ip2 := by
      unfold answer_ip_refusal at hans
      cases o with
      | none => cases Library.ok_inj hans; exact h1
      | some _ => exact h1.trans (ip_refused_timed hans)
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
    exact (h1.trans (hErrorTaken het)).trans (ip_release_timed hrel)

theorem finish_ip_packet_keeps_ip {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {l : ArrayLink} {i : StackDriven.IpState R MB} {u u' : U}
    {ref : Option fictionet_interface_packets.Taken}
    (hFin : (do
        let (st1, u1) ← match ref with
          | none => ok ({ st with link := l, ip := i }, u)
          | some why => Stack.ip_refused upperInst { st with link := l, ip := i } u st.last_now why
        let st2 ← Stack.sync_link_due st1
        ok (st2, u1)) = ok (st', u')) :
    st'.ip = i ∧ st'.last_now = st.last_now := by
  obtain ⟨⟨st1, _⟩, h1, hFin⟩ := Library.bind_ok_inv hFin
  simp only [Std.uncurry_apply_pair] at hFin
  obtain ⟨_, hsync, hFin⟩ := Library.bind_ok_inv hFin
  cases (Library.ok_pair_inj hFin).1
  obtain ⟨ip, clock⟩ := sync_link_due_keeps hsync
  rw [ip, clock]
  cases ref with
  | none => cases (Library.ok_pair_inj h1).1; exact ⟨rfl, rfl⟩
  | some _ =>
    dsimp only at h1
    unfold Stack.ip_refused at h1
    pop h1; pop h1; cases (Library.ok_pair_inj h1).1; exact ⟨rfl, rfl⟩

theorem deliver_frame_timed {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame upperInst st u frame = ok (st', u')) :
    StackTimed st st' := by
  unfold Stack.deliver_frame at hDel
  obtain ⟨⟨a, _⟩, -, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨⟨_, _⟩, hstep, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨_, hsync, hDel⟩ := Library.bind_ok_inv hDel
  cases (Library.ok_pair_inj hDel).1
  refine .to ?_ (sync_link_due_keeps hsync)
  cases a with
  | Done =>
    unfold Stack.link_took at hstep
    obtain ⟨_, hunb, hstep⟩ := Library.bind_ok_inv hstep
    pop hstep; cases (Library.ok_pair_inj hstep).1
    exact ⟨rfl, ip_unblocked_timed hunb⟩
  | Held =>
    pop hstep; cases (Library.ok_pair_inj hstep).1; exact StackTimed.refl _
  | Refused _ =>
    cases (Library.ok_pair_inj hstep).1; exact StackTimed.refl _
  | Up _ =>
    obtain ⟨⟨o, _, _⟩, hipDel, hstep⟩ := Library.bind_ok_inv hstep
    simp only [Std.uncurry_apply_pair] at hstep
    have h1 := deliver_ip_packet_timed upperInst hipDel
    cases o with
    | none => cases (Library.ok_pair_inj hstep).1; exact ⟨rfl, h1⟩
    | some _ =>
      dsimp only at hstep
      unfold Stack.ip_refused at hstep
      pop hstep; pop hstep; cases (Library.ok_pair_inj hstep).1; exact ⟨rfl, h1⟩

theorem deliver_frame_eth_timed {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_eth upperInst st u frame = ok (st', u')) :
    StackTimed st st' := by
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
          obtain ⟨ip, clock⟩ := finish_ip_packet_keeps_ip upperInst hDel
          refine ⟨clock, ?_⟩
          rw [ip]; exact deliver_ip_packet_timed upperInst hipDel
        · exact deliver_frame_timed upperInst hDel
      · exact deliver_frame_timed upperInst hDel
    · exact deliver_frame_timed upperInst hDel
  · exact deliver_frame_timed upperInst hDel

theorem deliver_frame_ip_timed {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_ip upperInst st u frame = ok (st', u')) :
    StackTimed st st' := by
  unfold Stack.deliver_frame_ip at hDel
  obtain ⟨empty, -, hDel⟩ := Library.bind_ok_inv hDel
  cases empty with
  | true => exact deliver_frame_timed upperInst hDel
  | false =>
    pop hDel
    split at hDel
    · iterate 2 pop hDel
      split at hDel
      · obtain ⟨⟨_, _, _⟩, hipDel, hDel⟩ := Library.bind_ok_inv hDel
        simp only [Std.uncurry_apply_pair] at hDel
        obtain ⟨ip, clock⟩ := finish_ip_packet_keeps_ip upperInst hDel
        refine ⟨clock, ?_⟩
        rw [ip]; exact deliver_ip_packet_timed upperInst hipDel
      · exact deliver_frame_timed upperInst hDel
    · exact deliver_frame_timed upperInst hDel

theorem receive_frames_timed (isIp acquiring : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {ss ss' : Socks} {received : Bool}
    (hRx : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s ts dev ss =
      ok (received, s', dev', ss')) :
    StackTimed s.stack s'.stack ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hRun := (receive_frames_loop_iff isIp acquiring driver tcp udp ts s dev ss false
    (received, s', dev', ss')).mp hRx
  have hAux : ∀ {s0 : iface.InterfaceOf R MB} {d0 ss0 rec0 res},
      ReceiveLoopRun isIp acquiring driver tcp udp ts s0 d0 ss0 rec0 res →
      StackTimed s0.stack res.2.1.stack ∧
        res.2.1.cx = s0.cx ∧ res.2.1.changed = s0.changed := by
    intro s0 d0 ss0 rec0 res run
    induction run with
    | stop _ => exact ⟨StackTimed.refl _, rfl, rfl⟩
    | @step s1 st1 _ _ _ _ _ _ _ _ _ delivered _ _ ih =>
      have hDel : StackTimed s1.stack st1 := by
        unfold deliverForBranch at delivered
        cases acquiring with
        | true => exact deliver_frame_timed (socketUpper tcp udp) delivered
        | false =>
          cases isIp with
          | true => exact deliver_frame_ip_timed (socketUpper tcp udp) delivered
          | false => exact deliver_frame_eth_timed (socketUpper tcp udp) delivered
      exact ⟨hDel.trans ih.1, ih.2.1, ih.2.2⟩
  exact hAux hRun

theorem drain_link_up_timed {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U}
    (hDrain : Stack.drain_link_up upperInst st u = ok (st', u')) :
    StackTimed st st' := by
  unfold Stack.drain_link_up at hDrain
  obtain ⟨⟨lFin, iFin, uFin⟩, hloop, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨_, hsync, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hDrain
  refine .to (b := { st with link := lFin, ip := iFin }) ⟨rfl, ?_⟩ (sync_link_due_keeps hsync)
  have hRun := (StackEffect.drain_link_up_loop_iff upperInst st.link st.ip u st.last_now
    (lFin, iFin, uFin)).mp hloop
  have hLoop : ∀ {l0 : ArrayLink} {i0 : StackDriven.IpState R MB} {u0 : U}
      {res : ArrayLink × StackDriven.IpState R MB × U},
      StackEffect.DrainRun upperInst st.last_now l0 i0 u0 res →
      IpTimed st.last_now i0 res.2.1 := by
    intro l0 i0 u0 res run
    induction run with
    | stop _ => exact .refl _
    | taken hpull _ _ => exact (link_pull_ne_taken hpull rfl).elim
    | up _ hdeliv hread _ _ _ ih =>
      have hi1 := ip_arrive_timed (deliver_link_up_notice_true_to_arrive hdeliv)
      exact (hi1.trans (ip_take_failed_v6_timed hread)).trans ih
  exact hLoop hRun

theorem stack_poll_maintenance_now_timed {U : Type} (upper : Upper U)
    {before after : Stack R MB} {u u' : U} {changed : Bool}
    (hMaint : Stack.poll_maintenance_now upper before u = ok (changed, after, u')) :
    StackTimed before after := by
  unfold Stack.poll_maintenance_now at hMaint
  obtain ⟨⟨_, lower, _⟩, pull, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨⟨_, _⟩, hsync6, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hMaint)
  unfold Stack.pull at pull
  obtain ⟨⟨drained, _⟩, hdrain, pull⟩ := Library.bind_ok_inv pull
  pop pull
  have lowerEq : drained = lower := congrArg (fun result => result.2.1) (Library.ok_inj pull)
  have hLow : StackTimed before lower := by
    rw [← lowerEq]
    split at hdrain
    · exact drain_link_up_timed upper hdrain
    · obtain ⟨rfl, -⟩ := Library.ok_pair_inj hdrain; exact StackTimed.refl _
  unfold Stack.sync6 at hsync6
  pop hsync6
  split at hsync6
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6; exact hLow
  · obtain ⟨_, hcop, hsync6⟩ := Library.bind_ok_inv hsync6
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6
    exact hLow.to ⟨(copied_preserves_layers hcop).2.1, (copied_preserves_layers hcop).2.2.2.1⟩

theorem PublicMaintenanceRun.timed
    {before timed configured after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    (stages : PublicMaintenanceRun before timestamp timed configured records lower changed after) :
    StackTimed configured.stack after.stack := by
  obtain ⟨_, pull⟩ := maintenancePull_iff.mpr ⟨records, stages.pull⟩
  have native : Stack.poll_maintenance_now NoTransports.Insts.Fictionet_stackUpper configured.stack () =
      ok (changed, after.stack, ()) := by
    unfold Stack.poll_maintenance_now
    simp only [pull, stages.sync, Std.bind_ok, Std.uncurry_apply_pair]
  exact stack_poll_maintenance_now_timed _ native

theorem pull_phase_timed
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ss ss' : Socks} {udpEmpty : Bool}
    (hPull : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', ss')) :
    StackTimed s.stack s'.stack ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  unfold iface.InterfaceOf.pull_phase at hPull
  obtain ⟨⟨chg, st1, ss1⟩, hMaint, hPull⟩ := Library.bind_ok_inv hPull
  simp only [Std.uncurry_apply_pair] at hPull
  have hM := stack_poll_maintenance_now_timed (socketUpper tcp udp) hMaint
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

theorem set_acquiring4_timed {st st' : Stack R MB} {active : Bool}
    (hset : Stack.set_acquiring4 st active = ok st') :
    StackTimed st st' := by
  unfold Stack.set_acquiring4 at hset
  cases hm : st.link.medium <;> (
    rw [hm] at hset
    obtain ⟨_, hi, hset⟩ := Library.bind_ok_inv hset
    cases Library.ok_inj hset
    exact ⟨rfl, ip_set_acquiring4_timed hi⟩)

end StackGlue.Poll
