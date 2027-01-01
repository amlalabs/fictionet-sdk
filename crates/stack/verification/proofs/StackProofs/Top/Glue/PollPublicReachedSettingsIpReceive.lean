import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.LookupsKept
import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollEgressIpClockLeaves

/-! # Frames, pulls and maintenance keep what every IP call keeps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory} {P : StackEffect.StackIp im → Prop} {TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P' Rows Addr

theorem sync_link_due_keeps_ip_state {s s' : stackOn! lm im} (h : Stack.sync_link_due lm.mem im.mem s = ok s') : s'.ip = s.ip := by
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; rfl)

theorem deliver_ip_packet_keeps_ip_property (keep : IpAnswerKeeper P) {U : Type} (upperInst : Upper U)
    {ip ip' : StackDriven.IpState im} {u u' : U} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {ref : Option fictionet_interface_packets.Taken}
    (arrive : ∀ {a after}, (ipTakes im).arrive ip now packet = ok (a, after) → IpKept P ip after)
    (hDel : deliver_ip_packet upperInst im.mem ip u now packet = ok (ref, ip', u')) :
    IpKept P ip ip' := by
  have hErrorTaken : ∀ {ip0 ip1 : StackDriven.IpState im} {u0 u1 : U},
      error_taken upperInst im.mem ip0 u0 now = ok (ip1, u1) → IpKept P ip0 ip1 := by
    intro ip0 ip1 u0 u1 het
    unfold error_taken at het
    obtain ⟨⟨o, _⟩, -, het⟩ := Library.bind_ok_inv het
    simp only [Std.uncurry_apply_pair] at het
    cases o with
    | none => cases (Library.ok_pair_inj het).1; exact IpKept.refl _
    | some _ =>
      obtain ⟨_, hptb, het⟩ := Library.bind_ok_inv het
      cases (Library.ok_pair_inj het).1
      exact keep.path_too_big hptb
  unfold deliver_ip_packet at hDel
  obtain ⟨_, _, hDel⟩ := StackEffect.RouteTold.of_run hDel
  obtain ⟨⟨a, ip1⟩, harr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have h1 := arrive harr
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
    have h2 : IpKept P ip ip2 := by
      unfold answer_ip_refusal at hans
      cases o with
      | none => cases Library.ok_inj hans; exact h1
      | some _ => exact h1.trans (keep.refused hans)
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
    obtain ⟨_, hrel, het⟩ := Library.bind_ok_inv hheld
    exact (h1.trans (keep.release hrel)).trans (hErrorTaken het)

/-- A frame keeps what the other calls keep, if IP keeps it over the arrival of what Link hands up from the frame. -/
theorem deliver_frame_keeps_ip_property (keep : IpAnswerKeeper P) {U : Type} (upperInst : Upper U)
    {st st' : stackOn! lm im} {u u' : U} {frame : Slice U8}
    (arrive : ∀ {packet link a after}, lm.takes.arrive st.link st.last_now { bytes := frame } = ok (.Up packet, link) →
      (ipTakes im).arrive st.ip st.last_now packet = ok (a, after) → IpKept P st.ip after)
    (hDel : Stack.deliver_frame lm.mem im.mem upperInst st u frame = ok (st', u')) :
    IpKept P st.ip st'.ip := by
  unfold Stack.deliver_frame at hDel
  obtain ⟨⟨a, _⟩, up, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨⟨_, _⟩, hstep, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨_, hsync, hDel⟩ := Library.bind_ok_inv hDel
  cases (Library.ok_pair_inj hDel).1
  rw [sync_link_due_keeps_ip_state hsync]
  cases a with
  | Done =>
    unfold Stack.link_took at hstep
    obtain ⟨_, hunb, hstep⟩ := Library.bind_ok_inv hstep
    pop hstep; cases (Library.ok_pair_inj hstep).1
    exact keep.unblocked hunb
  | Held =>
    pop hstep; cases (Library.ok_pair_inj hstep).1; exact IpKept.refl _
  | Refused _ =>
    cases (Library.ok_pair_inj hstep).1; exact IpKept.refl _
  | Up _ =>
    obtain ⟨⟨o, _, _⟩, hipDel, hstep⟩ := Library.bind_ok_inv hstep
    simp only [Std.uncurry_apply_pair] at hstep
    have h1 := deliver_ip_packet_keeps_ip_property keep upperInst (arrive up) hipDel
    cases o with
    | none => cases (Library.ok_pair_inj hstep).1; exact h1
    | some _ =>
      dsimp only at hstep
      unfold Stack.ip_refused at hstep
      pop hstep; pop hstep; cases (Library.ok_pair_inj hstep).1; exact h1

theorem drain_link_up_keeps_ip_property (keep : IpPullKeeper P) {U : Type} (upperInst : Upper U)
    {st st' : stackOn! lm im} {u u' : U}
    (hDrain : Stack.drain_link_up lm.mem im.mem upperInst st u = ok (st', u')) :
    IpKept P st.ip st'.ip := by
  unfold Stack.drain_link_up at hDrain
  obtain ⟨⟨lFin, iFin, uFin⟩, hloop, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨_, hsync, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hDrain
  rw [sync_link_due_keeps_ip_state hsync]
  have hRun := (StackEffect.drain_link_up_loop_iff upperInst st.link st.ip u st.last_now
    (lFin, iFin, uFin)).mp hloop
  have hLoop : ∀ {l0 : lm.State} {i0 : StackDriven.IpState im} {u0 : U}
      {res : lm.State × StackDriven.IpState im × U},
      StackEffect.DrainRun upperInst st.last_now l0 i0 u0 res →
      IpKept P i0 res.2.1 := by
    intro l0 i0 u0 res run
    induction run with
    | stop _ => exact IpKept.refl _
    | taken hpull _ _ => exact (LinkLayerTop.pull_ne_taken _ _ _ hpull).elim
    | up hpull hdeliv hread _ _ _ ih =>
      have hi1 := keep.notice (LinkLayerTop.pull_no_packet hpull) (deliver_link_up_notice_true_to_arrive hdeliv)
      exact hi1.trans ((keep.take_failed_v6 hread).trans ih)
  exact hLoop hRun

/-- The maintenance every poll runs, with or without transports. -/
theorem stack_poll_maintenance_now_keeps_ip_property (keep : IpPullKeeper P) {U : Type} (upper : Upper U)
    {before after : stackOn! lm im} {u u' : U} {changed : Bool}
    (hMaint : Stack.poll_maintenance_now lm.mem im.mem upper before u = ok (changed, after, u')) :
    IpKept P before.ip after.ip := by
  unfold Stack.poll_maintenance_now at hMaint
  obtain ⟨⟨_, lower, _⟩, pull, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨⟨_, _⟩, hsync6, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hMaint)
  unfold Stack.pull at pull
  obtain ⟨⟨drained, _⟩, hdrain, pull⟩ := Library.bind_ok_inv pull
  pop pull
  have lowerEq : drained = lower := congrArg (fun result => result.2.1) (Library.ok_inj pull)
  have hLow : IpKept P before.ip lower.ip := by
    rw [← lowerEq]
    split at hdrain
    · exact drain_link_up_keeps_ip_property keep upper hdrain
    · obtain ⟨rfl, -⟩ := Library.ok_pair_inj hdrain; exact IpKept.refl _
  unfold Stack.sync6 at hsync6
  pop hsync6
  split at hsync6
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6; exact hLow
  · obtain ⟨_, hcop, hsync6⟩ := Library.bind_ok_inv hsync6
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6
    rw [(copied_preserves_layers hcop).2.1]
    exact hLow

theorem pull_phase_keeps_ip_property (keep : IpPullKeeper P)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : ifaceOn! lm im} {ss ss' : Socks} {udpEmpty : Bool}
    (hPull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (udpEmpty, s', ss')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  unfold iface.InterfaceOf.pull_phase at hPull
  obtain ⟨⟨chg, st1, ss1⟩, hMaint, hPull⟩ := Library.bind_ok_inv hPull
  simp only [Std.uncurry_apply_pair] at hPull
  have hM := stack_poll_maintenance_now_keeps_ip_property keep (socketUpper tcp udp) hMaint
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

theorem set_acquiring4_keeps_ip_property (keep : IpQuietKeeper P) {st st' : stackOn! lm im} {active : Bool}
    (hset : Stack.set_acquiring4 lm.mem im.mem st active = ok st') :
    IpKept P st.ip st'.ip := by
  unfold Stack.set_acquiring4 at hset
  cases hm : st.link.medium <;> (
    rw [hm] at hset
    obtain ⟨_, hi, hset⟩ := Library.bind_ok_inv hset
    cases Library.ok_inj hset
    exact keep.set_acquiring4 hi)

end StackGlue.Poll
