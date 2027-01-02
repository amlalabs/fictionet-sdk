import IpLayer.Top.HostWrap
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Top.Glue.IpWrapReading
import StackProofs.Top.Glue.PollIpExpireStep
import LinkLayer.Top.ClockBound
import LinkLayer.Top.Resolving
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! Each step of egress keeps `LowerStackReady`: `InterfaceOf.lower_step`, also where it does nothing,
`InterfaceOf.tcp_step` and `InterfaceOf.udp_step`, also where the answer is `.Retry`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkEffect LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem sync_link_due_keeps_ready {s s' : stackOn! lm im}
    (h : Stack.sync_link_due lm.mem im.mem s = ok s')
    (hl : s.link.now.val ≤ s.last_now.val) (hi : s.ip.host.now.val ≤ s.last_now.val) :
    LowerStackReady s' ∧ s'.last_now = s.last_now := by
  obtain ⟨_, hdue⟩ := sync_link_due_preserves h
  rw [StackEffect.sync_link_due_eq] at h
  split at h <;> (cases Library.ok_inj h; exact ⟨⟨hdue, hl, hi⟩, rfl⟩)

/-- A lookup put off may take its place: Link's clock stays at most the stack's, and its due time is noted. -/
theorem _root_.StackEffect.Tx.PlaceTaken.keeps_ready {s left : stackOn! lm im} (taken : StackEffect.Tx.PlaceTaken s left)
    (ready : LowerStackReady s) : LowerStackReady left ∧ left.last_now = s.last_now := by
  cases taken with
  | none => exact ⟨ready, rfl⟩
  | @asked hop link lookup_at _ _ want due =>
    have clock := LinkLayerTop.ClockBound.want (request := ⟨.V6 hop, 0#u32, 0#u8⟩) ready.linkClock le_rfl want
    exact sync_link_due_keeps_ready (s := { s with link, lookup_at }) due clock ready.ipClock

private theorem ready_turn {s : stackOn! lm im} {t : layer.Turn} (hr : LowerStackReady s) :
    LowerStackReady { s with turn := t } :=
  ⟨hr.linkDue, hr.linkClock, hr.ipClock⟩

/-! ## Section 1: Lower-step readiness (`InterfaceOf.lower_step`) -/

/-- `tx.Stack.prepare_link` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_link_keeps_ready {s mid : stackOn! lm im} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link lm.mem im.mem s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, l1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hl1 := LinkLayerTop.ClockBound.prepare hr.linkClock le_rfl hprep
  obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
  obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hr.ipClock
  cases next with
  | none => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
  | some _ => dsimp only at h; split at h <;> (cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩)

/-- `tx.Stack.prepare_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_ip_keeps_ready {s mid : stackOn! lm im} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip lm.mem im.mem s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  obtain ⟨now, due⟩ := prepare_ip_keeps_due h hr.linkDue
  obtain ⟨link, -⟩ := StackEffect.Tx.prepare_ip_link (P := (·.now.val ≤ s.last_now.val)) h hr.linkClock
    (fun header => by rw [LinkLayerTop.ClockBound.header header]; exact hr.linkClock)
    (fun before asked => LinkLayerTop.ClockBound.want_retry before le_rfl asked)
  have ip := StackEffect.Tx.prepare_ip_ip (P := (·.host.now.val ≤ s.last_now.val)) h
    (fun prepared => ip_prepare_clock_le prepared hr.ipClock le_rfl)
    fun _ before unsent => by rw [ip_unsent_keeps_now unsent]; exact before
  exact ⟨⟨due, now ▸ link, now ▸ ip⟩, now⟩

/-- `tx.Stack.prepare_lower_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_lower_ip_keeps_ready {s mid : stackOn! lm im} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hr1, hn1⟩ := prepare_ip_keeps_ready h1 hr
  cases o1 with
  | none => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨hr2, hn2⟩ := prepare_link_keeps_ready hpl hr1
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have hs3r : LowerStackReady s3 ∧ s3.last_now = s2.last_now := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact ⟨hr2, rfl⟩
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
          have hs4Eq : s4 = s2 := by
            split_ifs at hs4
            · pop hs4; split_ifs at hs4
              · pop hs4; pop hs4; exact (Library.ok_pair_inj hs4).1.symm
              · exact (Library.ok_pair_inj hs4).1.symm
            · exact (Library.ok_pair_inj hs4).1.symm
          subst hs4Eq
          obtain ⟨ip', hdef, hs3''⟩ := Library.bind_ok_inv hs3'
          cases Library.ok_inj hs3''
          exact ⟨⟨hr2.linkDue, hr2.linkClock,
            by rw [ip_deferred_for_keeps_now hdef]; exact hr2.ipClock⟩, rfl⟩
      cases next <;> (cases (Library.ok_pair_inj h).2; exact ⟨hs3r.1, hs3r.2.trans (hn2.trans hn1)⟩)

/-- `tx.Stack.prepare_lower` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_lower_keeps_ready {s mid : stackOn! lm im} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower lm.mem im.mem s = ok (o, mid)) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.prepare_lower at h
  obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    rw [ite_eq_left rfl] at h
    unfold tx.Stack.prepare_lower_link at h
    obtain ⟨⟨o1, s1⟩, hpl, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hr1, hn1⟩ := prepare_link_keeps_ready hpl hr
    cases o1 with
    | some _ => cases (Library.ok_pair_inj h).2; exact ⟨hr1, hn1⟩
    | none =>
      obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨hr2, hn2⟩ := prepare_lower_ip_keeps_ready h hr1
        exact ⟨hr2, hn2.trans hn1⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact ⟨⟨hr1.linkDue, hr1.linkClock, ip_host_path_mtu_clock_le hpmtu hr1.ipClock le_rfl⟩, hn1⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨lAdv, hadv, h⟩ := Library.bind_ok_inv h
    have hrAdv : LowerStackReady { s with link := lAdv } := by
      have hl : lAdv.now.val ≤ s.last_now.val := LinkLayerTop.ClockBound.advance hr.linkClock le_rfl hadv
      rw [LinkEffect.advance_eq] at hadv; cases Library.ok_inj hadv
      exact ⟨hr.linkDue, hl, hr.ipClock⟩
    obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | true =>
      rw [ite_eq_left rfl] at h
      obtain ⟨hr2, hn2⟩ := prepare_lower_ip_keeps_ready h hrAdv
      exact ⟨hr2, hn2⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact ⟨⟨hrAdv.linkDue, hrAdv.linkClock, ip_host_path_mtu_clock_le hpmtu hrAdv.ipClock le_rfl⟩, rfl⟩

/-- `tx.Stack.emit_lower` preserves `LowerStackReady` and `last_now`. -/
theorem emit_lower_keeps_ready {s mid : stackOn! lm im} {step : tx.LowerStep} {buf out' : Slice U8}
    (h : tx.Stack.emit_lower lm.mem im.mem s step buf = ok (mid, out')) (hr : LowerStackReady s) :
    LowerStackReady mid ∧ mid.last_now = s.last_now := by
  unfold tx.Stack.emit_lower at h
  cases step with
  | Link _ =>
    unfold tx.Stack.emit_link at h; dsimp only at h
    split at h
    · pop2 h
      obtain ⟨⟨l1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨ip1, hlp, h⟩ := Library.bind_ok_inv h
      pop h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      have hl1 := LinkLayerTop.ClockBound.emit hr.linkClock le_rfl hemit
      have hi1 : ip1.host.now.val ≤ s.last_now.val := by
        rw [ip_lower_progress_keeps_now hlp]; exact hr.ipClock
      obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hi1
      exact ⟨hr1, hn1⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨hr, rfl⟩
  | Ip _ =>
    unfold tx.Stack.emit_ip at h; dsimp only at h
    split at h
    · pop2 h
      obtain ⟨⟨ip1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop2 h
      obtain ⟨⟨l1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      pop h
      obtain ⟨s1, hsync, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      have hl1 := LinkLayerTop.ClockBound.wrap hr.linkClock le_rfl hwrap
      have hi1 := ip_emit_clock_le hemit hr.ipClock le_rfl
      obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hi1
      exact ⟨hr1, hn1⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨hr, rfl⟩

/-- Every returned `InterfaceOf.lower_step` preserves `LowerStackReady` and
`last_now` unconditionally. -/
theorem lower_step_keeps_ready {driver : device.Device D} {now : fictionet_core.Time}
    {s next : stackOn! lm im} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (ans, next, nextDev))
    (hr : LowerStackReady s) :
    LowerStackReady next ∧ next.last_now = s.last_now := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  obtain ⟨hr1, hn1⟩ := prepare_lower_keeps_ready hprep hr
  cases plan with
  | none => cases Library.ok_inj step; exact ⟨hr1, hn1⟩
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step; exact ⟨hr1, hn1⟩
    | some _ =>
      obtain ⟨⟨final, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step; cases Library.ok_inj step
      obtain ⟨hr2, hn2⟩ := emit_lower_keeps_ready hemit hr1
      exact ⟨{ hr2 with }, hn2.trans hn1⟩

/-- The state returned by a lower `.Nothing` before the next transport or quiet
step preserves `LowerStackReady` and `last_now` unconditionally. -/
theorem lower_step_nothing_ready {driver : device.Device D} {now : fictionet_core.Time}
    {s next : stackOn! lm im} {dev nextDev : D}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Nothing, next, nextDev))
    (hr : LowerStackReady s) :
    LowerStackReady next ∧ next.last_now = s.last_now :=
  lower_step_keeps_ready step hr

/-- What IP owes the host itself, settled at the stack's own clock, keeps the stack ready. -/
theorem LowerStackReady.settles {U : Type} {above : Upper U} {s s' : stackOn! lm im} {upper upper' : U} (ready : LowerStackReady s)
    (settles : StackEffect.Tx.SettlesInside above s upper s' upper') : LowerStackReady s' ∧ s'.last_now = s.last_now := by
  have clock : s'.ip.host.now.val ≤ s.last_now.val :=
    settles.keeps_ip (Kept := fun ip => ip.host.now.val ≤ s.last_now.val)
      (fun call held => call.kept.late.trans (max_le held le_rfl))
      (fun ended held => (ip_expire_keeps ended held (Nat.min_le_left ..)).1) ready.ipClock
  rw [settles.beside]
  exact ⟨{ ready with ipClock := clock }, rfl⟩

/-! ## Section 2: Transport-step readiness (`tcp_step`, `udp_step`, and `.Retry`) -/

/-- `tx.Stack.prepare_tcp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_tcp_ip_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (h : tx.Stack.prepare_tcp_ip lm.mem im.mem tcpMem st t = ok (step, st', t')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h with
  | idle _ => exact ⟨hr, rfl⟩
  | emit _ _ _ | never _ _ _ | inside _ _ _ => exact ⟨ready_turn hr, rfl⟩
  | later _ _ asked _ =>
    exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now asked]; exact hr.ipClock⟩, rfl⟩

/-- The stack stays ready when the link is asked for a next hop, or the lookup is put off. -/
private theorem asked_keeps_ready {st asked synced : stackOn! lm im} {link : lm.State} {hop : Option U128}
    {now : U64} {request : fictionet_interface_packets.Frame U32}
    (asks : StackEffect.Tx.ask st now request = ok asked)
    (resolving : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem
      asked.link request = ok (hop, link))
    (sync : Stack.sync_link_due lm.mem im.mem { asked with link } = ok synced)
    (hr : LowerStackReady st) (hn : now.val ≤ st.last_now.val) :
    LowerStackReady synced ∧ synced.last_now = st.last_now := by
  have clock := StackEffect.Tx.ask_link (P := (·.now.val ≤ st.last_now.val)) asks hr.linkClock
    fun _ _ want => LinkLayerTop.ClockBound.want hr.linkClock hn want
  rw [← LinkLayerTop.resolving_v6_same resolving] at clock
  rw [StackEffect.Tx.ask_frame asks] at sync
  exact sync_link_due_keeps_ready (s := { st with link, lookups := asked.lookups }) sync clock hr.ipClock

/-- `tx.Stack.defer_tcp_eth` preserves `LowerStackReady` and `last_now` when
invoked at `now ≤ st.last_now`. -/
theorem defer_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.defer_tcp_eth lm.mem im.mem tcpMem st t now req = ok (st', t'))
    (hr : LowerStackReady st) (hn : now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.DeferTcpEth.of_run h with
  | waits asks resolving _ sync _ =>
    obtain ⟨ready, clock⟩ := asked_keeps_ready asks resolving sync hr hn
    exact ⟨ready_turn ready, clock⟩

/-- `tx.Stack.prepare_tcp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (h : tx.Stack.prepare_tcp_eth lm.mem im.mem tcpMem st t = ok (step, st', t')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle _ => exact ⟨hr, rfl⟩
  | @emit _ _ _ _ l _ _ _ _ hto _ _ =>
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    exact ⟨ready_turn hrL, rfl⟩
  | @unresolved _ _ _ _ l _ _ _ hto hdef =>
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    obtain ⟨hr1, hn1⟩ := defer_tcp_eth_keeps_ready tcpMem hdef.run (ready_turn hrL) le_rfl
    exact ⟨hr1, hn1⟩
  | @refused _ _ _ _ l _ _ _ _ hto _ _ =>
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    exact ⟨ready_turn hrL, rfl⟩
  | later _ _ hw _ =>
    exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩
  | never _ _ _ | inside _ _ _ => exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_tcp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem emit_tcp_ip_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_ip lm.mem im.mem tcpMem st t plan buf = ok (st', t', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_tcp_ip at h; dsimp only at h
  split at h
  · pop2 h; split at h
    · pop2 h; pop2 h; pop2 h
      obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨⟨hr.linkDue, hr.linkClock, ip_wrap_clock_le (IpLayerTop.wrap_of_bare hwrap) hr.ipClock le_rfl⟩, rfl⟩
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_tcp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem emit_tcp_eth_keeps_ready
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_tcp_eth lm.mem im.mem tcpMem st t plan buf = ok (st', t', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_tcp_eth at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hip1 := ip_wrap_clock_le (IpLayerTop.wrap_of_bare hwrap) hr.ipClock le_rfl
    obtain ⟨⟨st1, _⟩, haddr, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 : LowerStackReady st1 ∧ st1.last_now = st.last_now := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
        pop2 haddr; pop haddr; pop haddr
        cases (Library.ok_pair_inj haddr).1
        exact ⟨⟨hr.linkDue, hr.linkClock, hip1⟩, rfl⟩
      | V6 _ =>
        rw [hnh] at haddr; pop2 haddr
        obtain ⟨⟨l1, _⟩, hlwrap, haddr⟩ := Library.bind_ok_inv haddr
        simp only [Std.uncurry_apply_pair] at haddr
        obtain ⟨s2, hsync, haddr⟩ := Library.bind_ok_inv haddr
        cases (Library.ok_pair_inj haddr).1
        have hl1 := LinkLayerTop.ClockBound.wrap_resolved hr.linkClock le_rfl hlwrap
        obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hsync hl1 hip1
        exact ⟨hr1, hn1⟩
    split at h
    · pop2 h; pop h; cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
  · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn hr, rfl⟩

/-- A turn that takes in a packet of the host leaves the stack ready. -/
private theorem turn_back_tcp_keeps_ready {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {plan : tx.IpPlan}
    {went : iface.Went} (back : StackEffect.Iface.TurnBackTcp tcp udp s set plan went s' set') (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  have clock := back.keeps_ip (Kept := (·.host.now.val ≤ s.stack.last_now.val))
    (fun call held => call.kept.late.trans (max_le held le_rfl)) hr.ipClock
  obtain ⟨_, _, _, rfl⟩ := back.beside
  exact ⟨⟨hr.linkDue, hr.linkClock, clock⟩, rfl, rfl⟩

/-- Every returned `InterfaceOf.tcp_step` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem tcp_step_keeps_ready (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_tcp_ip_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hprep hr
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨ready, now, clock⟩ := turn_back_tcp_keeps_ready (.of_run turned) hr1
      exact ⟨ready, now, clock.trans hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpIp.of_run hsend with
      | refused _ =>
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | sent _ hemit _ =>
        obtain ⟨hr2, hn2⟩ := emit_tcp_ip_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨⟨hr2.linkDue, hr2.linkClock, hr2.ipClock⟩, rfl, hn2.trans hn1⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_tcp_eth_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hprep hr
    cases tes with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨ready, now, clock⟩ := turn_back_tcp_keeps_ready (.of_run turned) hr1
      exact ⟨ready, now, clock.trans hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpEth.of_run hsend with
      | refused _ =>
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | sent _ hemit _ =>
        obtain ⟨hr2, hn2⟩ := emit_tcp_eth_keeps_ready tcp.fictionet_layer_tcpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨⟨hr2.linkDue, hr2.linkClock, hr2.ipClock⟩, rfl, hn2.trans hn1⟩)

/-- The native intermediate stack returned by `InterfaceOf.tcp_step` with
`.Retry` before its first lower step satisfies `LowerStackReady` (no `PollReach`
claim). -/
theorem tcp_step_retry_ready (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set'))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now :=
  tcp_step_keeps_ready isIp driver tcp udp step hr

/-- `tx.Stack.prepare_udp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_udp_ip_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip lm.mem im.mem udpMem st u = ok (step, st', u')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.PrepareUdpIp.of_run h with
  | idle _ => exact ⟨hr, rfl⟩
  | emit _ _ _ | never _ _ _ | inside _ _ _ => exact ⟨ready_turn hr, rfl⟩
  | later _ _ asked _ =>
    exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now asked]; exact hr.ipClock⟩, rfl⟩

/-- `tx.Stack.prepare_udp_unresolved_eth` preserves `LowerStackReady` and
`last_now` when invoked at `now ≤ st.last_now`. -/
theorem prepare_udp_unresolved_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem udpMem st u now req = ok (st', u'))
    (hr : LowerStackReady st) (hn : now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.DeferUdpEth.of_run h with
  | waits asks resolving _ sync _ =>
    obtain ⟨ready, clock⟩ := asked_keeps_ready asks resolving sync hr hn
    exact ⟨ready_turn ready, clock⟩

/-- `tx.Stack.prepare_udp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem prepare_udp_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth lm.mem im.mem udpMem st u = ok (step, st', u')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  cases StackEffect.Tx.PrepareUdpEth.of_run h with
  | idle _ => exact ⟨hr, rfl⟩
  | @emit _ _ _ ip0 _ l _ _ _ hhdr hto _ _ =>
    have hip0 : ip0 = st.ip := ip_header_keeps_ip hhdr
    subst hip0
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    exact ⟨ready_turn hrL, rfl⟩
  | @unresolved _ _ _ _ ip0 l _ _ hhdr hto hdef =>
    have hip0 : ip0 = st.ip := ip_header_keeps_ip hhdr
    subst hip0
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    obtain ⟨hr1, hn1⟩ := prepare_udp_unresolved_eth_keeps_ready udpMem hdef.run (ready_turn hrL) le_rfl
    exact ⟨hr1, hn1⟩
  | @refused _ _ _ _ ip0 l _ _ _ hhdr hto _ _ =>
    have hip0 : ip0 = st.ip := ip_header_keeps_ip hhdr
    subst hip0
    obtain ⟨hld, hla⟩ := send_to_keeps_due hto
    have hrL : LowerStackReady { st with link := l } :=
      ⟨by simpa [StackDueOk, hld, hla] using hr.linkDue,
       by rw [LinkLayerTop.ClockBound.send_to hto]; exact hr.linkClock, hr.ipClock⟩
    exact ⟨ready_turn hrL, rfl⟩
  | later _ _ hw _ =>
    exact ⟨⟨hr.linkDue, hr.linkClock, by rw [ip_want_keeps_now hw]; exact hr.ipClock⟩, rfl⟩
  | never _ _ _ | inside _ _ _ => exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_udp_ip` preserves `LowerStackReady` and `last_now`. -/
theorem emit_udp_ip_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.IpPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_ip lm.mem im.mem udpMem st u plan buf = ok (st', u', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_ip at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨⟨hr.linkDue, hr.linkClock, ip_wrap_clock_le hwrap hr.ipClock le_rfl⟩, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact ⟨ready_turn hr, rfl⟩

/-- `tx.Stack.emit_udp_eth` preserves `LowerStackReady` and `last_now`. -/
theorem emit_udp_eth_keeps_ready
    (udpMem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {st st' : stackOn! lm im} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out' : Slice U8}
    (h : tx.Stack.emit_udp_eth lm.mem im.mem udpMem st u plan buf = ok (st', u', out')) (hr : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold tx.Stack.emit_udp_eth at h; dsimp only at h
  split at h
  · pop2 h; pop2 h; pop2 h
    obtain ⟨⟨ip1, _⟩, hwrap, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hip1 := ip_wrap_clock_le hwrap hr.ipClock le_rfl
    pop2 h
    obtain ⟨⟨l1, _⟩, hlwrap, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    have hl1 := LinkLayerTop.ClockBound.wrap_resolved hr.linkClock le_rfl hlwrap
    obtain ⟨⟨_, b⟩, hb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨st1, hst1, h⟩ := Library.bind_ok_inv h
    have h1 : LowerStackReady st1 ∧ st1.last_now = st.last_now := by
      cases hnh : plan.link_request.next_hop with
      | V4 _ =>
        rw [hnh] at hb; cases (Library.ok_pair_inj hb).2; simp only [Bool.false_eq_true, ↓reduceIte] at hst1
        cases Library.ok_inj hst1
        obtain ⟨hld, hla⟩ := wrap_resolved_v4_keeps_due hnh hlwrap
        exact ⟨⟨by simpa [StackDueOk, hld, hla] using hr.linkDue, hl1, hip1⟩, rfl⟩
      | V6 _ =>
        rw [hnh] at hb; cases (Library.ok_pair_inj hb).2; simp only [↓reduceIte] at hst1
        obtain ⟨hr1, hn1⟩ := sync_link_due_keeps_ready hst1 hl1 hip1; exact ⟨hr1, hn1⟩
    split at h
    · pop2 h; pop h; cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
    · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn h1.1, h1.2⟩
  · cases (Library.ok_pair_inj h).1; exact ⟨ready_turn hr, rfl⟩

/-- A turn that takes in a packet of the host leaves the stack ready. -/
private theorem turn_back_udp_keeps_ready {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {plan : tx.IpPlan}
    {went : iface.Went} (back : StackEffect.Iface.TurnBackUdp tcp udp s set plan went s' set') (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  have clock := back.keeps_ip (Kept := (·.host.now.val ≤ s.stack.last_now.val))
    (fun call held => call.kept.late.trans (max_le held le_rfl)) hr.ipClock
  obtain ⟨_, _, _, rfl⟩ := back.beside
  exact ⟨⟨hr.linkDue, hr.linkClock, clock⟩, rfl, rfl⟩

/-- Every returned `InterfaceOf.udp_step` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem udp_step_keeps_ready (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_udp_ip_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hprep hr
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨ready, now, clock⟩ := turn_back_udp_keeps_ready (.of_run turned) hr1
      exact ⟨ready, now, clock.trans hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpIp.of_run hsend with
      | refused _ =>
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | sent _ hemit _ =>
        obtain ⟨hr2, hn2⟩ := emit_udp_ip_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨⟨hr2.linkDue, hr2.linkClock, hr2.ipClock⟩, rfl, hn2.trans hn1⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, st1, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    obtain ⟨hr1, hn1⟩ := prepare_udp_eth_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hprep hr
    cases ues with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      obtain ⟨ready, now, clock⟩ := turn_back_udp_keeps_ready (.of_run turned) hr1
      exact ⟨ready, now, clock.trans hn1⟩
    | Emit _ =>
      obtain ⟨⟨_, st2, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpEth.of_run hsend with
      | refused _ =>
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨hr1, rfl, hn1⟩)
      | sent _ hemit _ =>
        obtain ⟨hr2, hn2⟩ := emit_udp_eth_keeps_ready udp.fictionet_layer_udpmemoryMemoryInst hemit hr1
        split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, rfl, -⟩ := step; exact ⟨⟨hr2.linkDue, hr2.linkClock, hr2.ipClock⟩, rfl, hn2.trans hn1⟩)

/-- The native intermediate stack returned by `InterfaceOf.udp_step` with
`.Retry` before its first lower step satisfies `LowerStackReady` (no `PollReach`
claim). -/
theorem udp_step_retry_ready (isIp : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set'))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now :=
  udp_step_keeps_ready isIp driver tcp udp step hr

#print axioms prepare_link_keeps_ready
#print axioms prepare_ip_keeps_ready
#print axioms prepare_lower_ip_keeps_ready
#print axioms prepare_lower_keeps_ready
#print axioms emit_lower_keeps_ready
#print axioms lower_step_keeps_ready
#print axioms lower_step_nothing_ready
#print axioms prepare_tcp_ip_keeps_ready
#print axioms defer_tcp_eth_keeps_ready
#print axioms prepare_tcp_eth_keeps_ready
#print axioms emit_tcp_ip_keeps_ready
#print axioms emit_tcp_eth_keeps_ready
#print axioms tcp_step_keeps_ready
#print axioms tcp_step_retry_ready
#print axioms prepare_udp_ip_keeps_ready
#print axioms prepare_udp_unresolved_eth_keeps_ready
#print axioms prepare_udp_eth_keeps_ready
#print axioms emit_udp_ip_keeps_ready
#print axioms emit_udp_eth_keeps_ready
#print axioms udp_step_keeps_ready
#print axioms udp_step_retry_ready

end StackGlue.Poll
