import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollEgressFrameLower

/-! Pure native `LowerStackReady` preservation across the constructors
(`Stack.new`, `InterfaceOf.new`) and the full pre-egress poll prefix
(`advance_time`, `Stack.configure`, `routes_due`, `set_acquiring4`,
`deliver_frame`, `deliver_frame_eth`, `deliver_frame_ip`, `receive_frames`,
`drain_link_up`, `poll_maintenance_now`, `pull_phase`, and all three branches
of `pollBeforeEgress`).

Note that `Stack.configure` preserves native `LowerStackReady` unconditionally
(keeping `link.now`, `ip.host.now`, and `last_now` unchanged and syncing
`link_due`), independent of Link RFC history replay across configuration. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-! ## Section 1: Constructor readiness (`Stack.new` and `InterfaceOf.new`) -/

/-- `Stack.new` establishes all three `LowerStackReady` legs unconditionally:
`link_due = min link.due link.arp_due`, `link.now ≤ last_now` (from
`advancedNow 0 initMs ≤ initMs`), and `ip.host.now = 0 ≤ last_now`. -/
theorem stack_new_lowerStackReady
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (initMs : U64)
    {st : Stack R MB}
    (hNew : Stack.new R MB medium address mtu sources initMs = ok (some st)) :
    LowerStackReady st := by
  obtain ⟨⟨larenas, link0, _, hLinkNew, hLinkEq⟩, hLastNow, _, hDue, hLDue, hArp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hIpNow⟩ :=
    stack_new_initial_parts medium address mtu sources initMs st hNew
  have hLink0Now : link0.now = 0#u64 := by
    match LinkEffect.link_new_to_run StackEffect.Tx.linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) (some link0) hLinkNew with
    | .created (fields := f) .. => exact f.nowEq
  refine
    { linkDue := by rw [hDue, hLDue, hArp, min_self]
      linkClock := by
        rw [hLinkEq, hLastNow]
        exact advancedNow_val_le (by rw [hLink0Now]; exact Nat.zero_le _) (Nat.le_refl _)
      ipClock := by rw [hIpNow]; exact Nat.zero_le _ }

/-- `InterfaceOf.new` establishes all three `LowerStackReady` legs
unconditionally on `s.stack`. -/
theorem iface_new_lowerStackReady
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    LowerStackReady s.stack := by
  have facts := iface_new_initial_facts driver address linkSources ports dev dev' now s hNew
  obtain ⟨_, medium, linkAddr, _, larenas, link0, _, _, _, _, _, _, hLinkNew, hLinkEq,
      _, _, _, _, _, _, _, _, _, hIpNow⟩ := facts.readback
  have hLink0Now : link0.now = 0#u64 := by
    match LinkEffect.link_new_to_run StackEffect.Tx.linkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
    | .created (fields := f) .. => exact f.nowEq
  refine
    { linkDue := facts.ifaceInvariants.linkDue
      linkClock := by
        rw [hLinkEq]
        exact advancedNow_val_le (by rw [hLink0Now]; exact Nat.zero_le _) (Nat.le_refl _)
      ipClock := by rw [hIpNow]; exact Nat.zero_le _ }

/-! ## Section 2: Clock advance, configuration, and acquisition mode -/

/-- `InterfaceOf.advance_time` monotonically advances `last_now` while leaving
Link, IP, and `link_due` untouched, preserving `LowerStackReady`. -/
theorem advance_time_keeps_ready
    {self self' : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (hAdv : iface.InterfaceOf.advance_time self timestamp = ok (eff, self'))
    (hReady : LowerStackReady self.stack) :
    LowerStackReady self'.stack ∧
    self.stack.last_now.val ≤ self'.stack.last_now.val ∧
    self'.now = eff := by
  unfold iface.InterfaceOf.advance_time time.Instant.total_micros Stack.impl.last_now
    time.Instant.from_micros at hAdv
  simp only [Std.bind_ok] at hAdv
  by_cases hsame : timestamp.micros = self.now.micros
  · rw [ite_eq_left hsame, ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    exact ⟨hReady, le_refl _, by cases timestamp; cases h : self.now; simp only [h] at hsame; subst hsame; rfl⟩
  · rw [ite_eq_right hsame] at hAdv
    obtain ⟨clamped, hclamp, hmsVal, hadv, _⟩ :=
      clamp_micros_spec self.now.micros self.stack.last_now timestamp.micros
    rw [hclamp, Std.bind_ok] at hAdv
    have hle : self.stack.last_now.val ≤ clamped.ms.val := by omega
    obtain ⟨st1, hst1, hAdv⟩ := Library.bind_ok_inv hAdv
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hAdv
    have hstEq : st1 = { self.stack with last_now := clamped.ms } := by
      cases h : clamped.ms_advanced with
      | false =>
        rw [h, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
        subst st1
        rw [h] at hadv
        have hnotlt := decide_eq_false_iff_not.mp hadv.symm
        have heq : clamped.ms = self.stack.last_now := UScalar.eq_of_val_eq (by omega)
        rw [heq]
      | true =>
        rw [h, ite_eq_left rfl] at hst1
        obtain ⟨⟨_, st2⟩, hclk, hst1⟩ := Library.bind_ok_inv hst1
        cases Library.ok_inj hst1
        unfold Stack.advance_clock Stack.clamped_now at hclk
        have hnotLt : ¬ (clamped.ms < self.stack.last_now) := by
          show ¬ (clamped.ms.val < self.stack.last_now.val); omega
        rw [ite_eq_right hnotLt, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hclk
        exact hclk.2.symm
    rw [hstEq]
    exact ⟨⟨hReady.linkDue, hReady.linkClock.trans hle, hReady.ipClock.trans hle⟩, hle, rfl⟩

/-- `Stack.configure` preserves `LowerStackReady` and `last_now`
unconditionally, whether configuration is accepted or rejected. -/
theorem stack_configure_keeps_ready
    {st st' : Stack R MB}
    {addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} {applied : Bool}
    (hCfg : Stack.configure st addrs4 n4 addrs6 n6 routing = ok (applied, st'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  obtain ⟨hl0, hl1, hl2, hl3⟩ := stack_configure_loops_keep_now (R := R) (MB := MB)
  unfold Stack.configure at hCfg
  iterate 4 obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨b, -, hCfg⟩ := Library.bind_ok_inv hCfg
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
    obtain ⟨-, rfl⟩ := hCfg
    exact ⟨hReady, rfl⟩
  | true =>
    simp only [↓reduceIte] at hCfg
    obtain ⟨res0, h0, hCfg⟩ := Library.bind_ok_inv hCfg
    have hnow0 : res0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = st.link.now := hl0 st.link res0 h0
    obtain ⟨⟨host0, link0, _, _⟩, h1, hCfg⟩ := Library.bind_ok_inv hCfg
    simp only [Std.uncurry_apply_pair] at hCfg
    obtain ⟨h1H, h1L⟩ := hl1 addrs4 _ _ _ _ 0#usize 0#usize _ h1
    obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨link1, hbcast, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨link2, h2, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨res3, h3, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨host1, hroutes, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨ip1, hconf, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨ip2, hconf6, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨st1, hcop, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨st2, hsync, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hCfg
    obtain ⟨hcL, hcI, _, hcNow, _, _⟩ := copied_preserves_layers hcop
    obtain ⟨hsNow, hsDue⟩ := sync_link_due_preserves hsync
    have hsL : st2.link = st1.link := by
      rw [StackEffect.sync_link_due_eq] at hsync
      split at hsync <;> (cases Library.ok_inj hsync; rfl)
    have hsI : st2.ip = st1.ip := by
      rw [StackEffect.sync_link_due_eq] at hsync
      split at hsync <;> (cases Library.ok_inj hsync; rfl)
    have hLinkNow : st2.link.now = st.link.now := by
      rw [hsL, hcL]
      have h3now := hl3 addrs6 st.last_now _ link2 0#usize res3 h3
      have h2now := hl2 addrs6 st.last_now _ link1 0#usize link2 h2
      have hbcNow := link_set_ipv4_broadcasts_keeps_now hbcast
      dsimp only
      exact h3now.trans (h2now.trans (hbcNow.trans (h1L.trans hnow0)))
    have hIpNow : st2.ip.host.now = st.ip.host.now := by
      rw [hsI, hcI]
      exact (ip_configure6_keeps_now hconf6).trans
        ((ip_configured_keeps_now hconf).trans ((install_routes_keeps_now hroutes).trans h1H))
    have hLastNow : st2.last_now = st.last_now := hsNow.trans hcNow
    exact ⟨⟨hsDue, by rw [hLinkNow, hLastNow]; exact hReady.linkClock,
      by rw [hIpNow, hLastNow]; exact hReady.ipClock⟩, hLastNow⟩

/-- `InterfaceOf.routes_due` preserves `LowerStackReady`, `last_now`, and `now`. -/
theorem routes_due_keeps_ready
    {self self' : iface.InterfaceOf R MB}
    (hRoutes : iface.InterfaceOf.routes_due self = ok self')
    (hReady : LowerStackReady self.stack) :
    LowerStackReady self'.stack ∧
    self'.stack.last_now = self.stack.last_now ∧
    self'.now = self.now := by
  unfold iface.InterfaceOf.routes_due at hRoutes
  obtain ⟨⟨_, st'⟩, hCfg, hRoutes⟩ := Library.bind_ok_inv hRoutes
  cases Library.ok_inj hRoutes
  obtain ⟨hr, hl⟩ := stack_configure_keeps_ready hCfg hReady
  exact ⟨hr, hl, rfl⟩

/-- `Stack.set_acquiring4` preserves `LowerStackReady` and `last_now`. -/
theorem set_acquiring4_keeps_ready
    {st st' : Stack R MB} {acquiring : Bool}
    (hSet : Stack.set_acquiring4 st acquiring = ok st')
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold Stack.set_acquiring4 fictionet_layer_ip.Ip.set_acquiring4 at hSet
  cases hm : st.link.medium <;> (
    simp only [hm] at hSet
    obtain ⟨i1, hi1, hSet⟩ := Library.bind_ok_inv hSet
    cases Library.ok_inj hSet
    split at hi1 <;> (cases Library.ok_inj hi1; exact ⟨⟨hReady.linkDue, hReady.linkClock, hReady.ipClock⟩, rfl⟩))

/-! ## Section 3: Frame delivery and receive loop -/

theorem deliver_ip_packet_clock_le {U : Type} (upperInst : Upper U)
    {ip ip' : StackDriven.IpState R MB} {u u' : U} {now bound : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {ref : Option fictionet_interface_packets.Taken}
    (hDel : deliver_ip_packet upperInst ip u now packet = ok (ref, ip', u'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  have hErrorTaken : ∀ {ip0 ip1 : StackDriven.IpState R MB} {u0 u1 : U},
      error_taken upperInst ip0 u0 now = ok (ip1, u1) →
      ip0.host.now.val ≤ bound.val → ip1.host.now.val ≤ bound.val := by
    intro ip0 ip1 u0 u1 het h0
    unfold error_taken at het
    obtain ⟨⟨o, _⟩, -, het⟩ := Library.bind_ok_inv het
    simp only [Std.uncurry_apply_pair] at het
    cases o with
    | none => cases (Library.ok_pair_inj het).1; exact h0
    | some tb =>
      obtain ⟨ip2, hptb, het⟩ := Library.bind_ok_inv het
      cases (Library.ok_pair_inj het).1
      exact ip_path_too_big_clock_le hptb h0 hnow
  unfold deliver_ip_packet at hDel
  obtain ⟨⟨a, ip1⟩, harr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have h1le := ip_arrive_clock_le harr hcur hnow
  cases a with
  | Done =>
    obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1le
  | Refused _ =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    exact h1le
  | Up _ =>
    obtain ⟨err, -, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨⟨o, _⟩, -, hDel⟩ := Library.bind_ok_inv hDel
    simp only [Std.uncurry_apply_pair] at hDel
    obtain ⟨ip2, hans, hDel⟩ := Library.bind_ok_inv hDel
    have h2le : ip2.host.now.val ≤ bound.val := by
      unfold answer_ip_refusal at hans
      cases o with
      | none => cases Library.ok_inj hans; exact h1le
      | some why => exact ip_refused_clock_le hans h1le hnow
    cases err with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact h2le
    | true =>
      obtain ⟨⟨ip3, _⟩, het, hDel⟩ := Library.bind_ok_inv hDel
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
      exact hErrorTaken het h2le
  | Held =>
    obtain ⟨⟨ip2, _⟩, hheld, hDel⟩ := Library.bind_ok_inv hDel
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hDel)
    unfold deliver_ip_held at hheld
    obtain ⟨_, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨_, ref1⟩, -, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨⟨ip3, _⟩, het, hheld⟩ := Library.bind_ok_inv hheld
    simp only [Std.uncurry_apply_pair] at hheld
    obtain ⟨ip4, hrel, hheld⟩ := Library.bind_ok_inv hheld
    cases (Library.ok_pair_inj hheld).1
    exact ip_release_clock_le hrel (hErrorTaken het h1le) hnow

private theorem sync_link_due_ready {st st' : Stack R MB}
    (hsync : Stack.sync_link_due st = ok st')
    (hl : st.link.now.val ≤ st.last_now.val) (hi : st.ip.host.now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  obtain ⟨hnow, hdue⟩ := sync_link_due_preserves hsync
  have hL : st'.link = st.link := by
    rw [StackEffect.sync_link_due_eq] at hsync; split at hsync <;> (cases Library.ok_inj hsync; rfl)
  have hI : st'.ip = st.ip := by
    rw [StackEffect.sync_link_due_eq] at hsync; split at hsync <;> (cases Library.ok_inj hsync; rfl)
  exact ⟨⟨hdue, by rw [hL, hnow]; exact hl, by rw [hI, hnow]; exact hi⟩, hnow⟩

private theorem finish_ip_packet_ready {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {l : ArrayLink} {i : StackDriven.IpState R MB} {u u' : U}
    {ref : Option fictionet_interface_packets.Taken}
    (hFin : (do
        let (st1, u1) ← match ref with
          | none => ok ({ st with link := l, ip := i }, u)
          | some why => Stack.ip_refused upperInst { st with link := l, ip := i } u st.last_now why
        let st2 ← Stack.sync_link_due st1
        ok (st2, u1)) = ok (st', u'))
    (hl : l.now.val ≤ st.last_now.val) (hi : i.host.now.val ≤ st.last_now.val) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  obtain ⟨⟨st1, _⟩, h1, hFin⟩ := Library.bind_ok_inv hFin
  simp only [Std.uncurry_apply_pair] at hFin
  obtain ⟨st2, hsync, hFin⟩ := Library.bind_ok_inv hFin
  cases (Library.ok_pair_inj hFin).1
  cases ref with
  | none =>
    cases (Library.ok_pair_inj h1).1
    have h := sync_link_due_ready hsync hl hi
    exact h
  | some why =>
    dsimp only at h1
    unfold Stack.ip_refused at h1
    obtain ⟨l1, href, h1⟩ := Library.bind_ok_inv h1
    obtain ⟨_, -, h1⟩ := Library.bind_ok_inv h1
    cases (Library.ok_pair_inj h1).1
    have hl1 : l1 = l := link_refused_keeps_now (now := st.last_now) (why := why) href
    subst hl1
    have h := sync_link_due_ready hsync hl hi
    exact h

/-- Every succeeding `Stack.deliver_frame` preserves `LowerStackReady` and `last_now`. -/
theorem deliver_frame_keeps_ready {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame upperInst st u frame = ok (st', u'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold Stack.deliver_frame at hDel
  obtain ⟨⟨a, l⟩, hlArr, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  have hlLe := link_arrive_clock_le hlArr hReady.linkClock (Nat.le_refl _)
  obtain ⟨⟨st1, _⟩, hstep, hDel⟩ := Library.bind_ok_inv hDel
  simp only [Std.uncurry_apply_pair] at hDel
  obtain ⟨st2, hsync, hDel⟩ := Library.bind_ok_inv hDel
  cases (Library.ok_pair_inj hDel).1
  cases a with
  | Done =>
    unfold Stack.link_took at hstep
    obtain ⟨i1, hunb, hstep⟩ := Library.bind_ok_inv hstep
    obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
    cases (Library.ok_pair_inj hstep).1
    have hiLe : i1.host.now.val ≤ st.last_now.val := by
      rw [ip_unblocked_keeps_now hunb]; exact hReady.ipClock
    have h := sync_link_due_ready hsync hlLe hiLe
    exact h
  | Held =>
    obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
    cases (Library.ok_pair_inj hstep).1
    have h := sync_link_due_ready hsync hlLe hReady.ipClock
    exact h
  | Refused _ =>
    cases (Library.ok_pair_inj hstep).1
    have h := sync_link_due_ready hsync hlLe hReady.ipClock
    exact h
  | Up pkt =>
    obtain ⟨⟨o, ip1, u1⟩, hipDel, hstep⟩ := Library.bind_ok_inv hstep
    simp only [Std.uncurry_apply_pair] at hstep
    have hiLe := deliver_ip_packet_clock_le upperInst hipDel hReady.ipClock (Nat.le_refl _)
    cases o with
    | none =>
      cases (Library.ok_pair_inj hstep).1
      have h := sync_link_due_ready hsync hlLe hiLe
      exact h
    | some why =>
      dsimp only at hstep
      unfold Stack.ip_refused at hstep
      obtain ⟨l1, href, hstep⟩ := Library.bind_ok_inv hstep
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      cases (Library.ok_pair_inj hstep).1
      have hl1 : l1 = l := link_refused_keeps_now (now := st.last_now) (why := why) href
      subst hl1
      have h := sync_link_due_ready hsync hlLe hiLe
      exact h

/-- Every succeeding `Stack.deliver_frame_eth` preserves `LowerStackReady` and
`last_now` unconditionally (without requiring `st.link.medium = .Ethernet`). -/
theorem deliver_frame_eth_keeps_ready {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_eth upperInst st u frame = ok (st', u'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold Stack.deliver_frame_eth at hDel
  dsimp only at hDel
  split at hDel
  · split at hDel
    · obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
      split at hDel
      · iterate 20 obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
        split at hDel
        · obtain ⟨l, hadv, hDel⟩ := Library.bind_ok_inv hDel
          have hlLe := link_advance_clock_le hadv hReady.linkClock (Nat.le_refl _)
          obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
          obtain ⟨⟨o, ip1, u1⟩, hipDel, hDel⟩ := Library.bind_ok_inv hDel
          simp only [Std.uncurry_apply_pair] at hDel
          have hiLe := deliver_ip_packet_clock_le upperInst hipDel hReady.ipClock (Nat.le_refl _)
          exact finish_ip_packet_ready upperInst hDel hlLe hiLe
        · exact deliver_frame_keeps_ready upperInst hDel hReady
      · exact deliver_frame_keeps_ready upperInst hDel hReady
    · exact deliver_frame_keeps_ready upperInst hDel hReady
  · exact deliver_frame_keeps_ready upperInst hDel hReady

/-- Every succeeding `Stack.deliver_frame_ip` preserves `LowerStackReady` and
`last_now` unconditionally (without requiring `st.link.medium = .Ip`). -/
theorem deliver_frame_ip_keeps_ready {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (hDel : Stack.deliver_frame_ip upperInst st u frame = ok (st', u'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold Stack.deliver_frame_ip at hDel
  obtain ⟨empty, -, hDel⟩ := Library.bind_ok_inv hDel
  cases empty with
  | true => exact deliver_frame_keeps_ready upperInst hDel hReady
  | false =>
    obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
    split at hDel
    · iterate 2 obtain ⟨_, -, hDel⟩ := Library.bind_ok_inv hDel
      split at hDel
      · obtain ⟨⟨o, ip1, u1⟩, hipDel, hDel⟩ := Library.bind_ok_inv hDel
        simp only [Std.uncurry_apply_pair] at hDel
        have hiLe := deliver_ip_packet_clock_le upperInst hipDel hReady.ipClock (Nat.le_refl _)
        exact finish_ip_packet_ready upperInst hDel hReady.linkClock hiLe
      · exact deliver_frame_keeps_ready upperInst hDel hReady
    · exact deliver_frame_keeps_ready upperInst hDel hReady

private theorem deliverForBranch_keeps_ready (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {frame : Slice U8}
    (hDel : deliverForBranch IS_IP ACQUIRING tcp udp st ss frame = ok (st', ss'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold deliverForBranch at hDel
  cases ACQUIRING with
  | true => exact deliver_frame_keeps_ready (socketUpper tcp udp) hDel hReady
  | false =>
    cases IS_IP with
    | true => exact deliver_frame_ip_keeps_ready (socketUpper tcp udp) hDel hReady
    | false => exact deliver_frame_eth_keeps_ready (socketUpper tcp udp) hDel hReady

/-- Every succeeding `InterfaceOf.receive_frames` preserves `LowerStackReady`,
`last_now`, and `now` across all `(IS_IP, ACQUIRING)` branches. -/
theorem receive_frames_keeps_ready (IS_IP ACQUIRING : Bool)
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {received : Bool}
    (hRx : iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING driver tcp udp s ts dev ss =
      ok (received, s', dev', ss'))
    (hReady : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.stack.last_now = s.stack.last_now ∧ s'.now = s.now := by
  have hRun := (receive_frames_loop_iff IS_IP ACQUIRING driver tcp udp ts s dev ss false
    (received, s', dev', ss')).mp hRx
  have hAux : ∀ {s0 : iface.InterfaceOf R MB} {d0 ss0 rec0 res},
      ReceiveLoopRun IS_IP ACQUIRING driver tcp udp ts s0 d0 ss0 rec0 res →
      LowerStackReady s0.stack →
      LowerStackReady res.2.1.stack ∧ res.2.1.stack.last_now = s0.stack.last_now ∧
        res.2.1.now = s0.now := by
    intro s0 d0 ss0 rec0 res run
    induction run with
    | stop _ => intro hr; exact ⟨hr, rfl, rfl⟩
    | step _ delivered _ _ ih =>
      intro hr
      obtain ⟨hr1, hl1⟩ := deliverForBranch_keeps_ready IS_IP ACQUIRING tcp udp delivered hr
      obtain ⟨hr2, hl2, hn2⟩ := ih hr1
      exact ⟨hr2, hl2.trans hl1, hn2⟩
  exact hAux hRun hReady

/-! ## Section 4: Link-up drain, maintenance, pull phase, and `pollBeforeEgress` -/

/-- Every succeeding `Stack.drain_link_up` preserves `LowerStackReady` and `last_now`. -/
theorem drain_link_up_keeps_ready {U : Type} (upperInst : Upper U)
    {st st' : Stack R MB} {u u' : U}
    (hDrain : Stack.drain_link_up upperInst st u = ok (st', u'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold Stack.drain_link_up at hDrain
  obtain ⟨⟨lFin, iFin, uFin⟩, hloop, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨stSync, hsync, hDrain⟩ := Library.bind_ok_inv hDrain
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hDrain
  have hRun := (StackEffect.drain_link_up_loop_iff upperInst st.link st.ip u st.last_now
    (lFin, iFin, uFin)).mp hloop
  have hLoop : ∀ {l0 : ArrayLink} {i0 : StackDriven.IpState R MB} {u0 : U}
      {res : ArrayLink × StackDriven.IpState R MB × U},
      StackEffect.DrainRun upperInst st.last_now l0 i0 u0 res →
      l0.now.val ≤ st.last_now.val → i0.host.now.val ≤ st.last_now.val →
      res.1.now.val ≤ st.last_now.val ∧ res.2.1.host.now.val ≤ st.last_now.val := by
    intro l0 i0 u0 res run
    induction run with
    | stop hpull =>
      intro hl hi
      exact ⟨link_pull_clock_le hpull hl (Nat.le_refl _), hi⟩
    | taken hpull _ _ =>
      intro _ _; exact (link_pull_ne_taken hpull rfl).elim
    | up hpull hdeliv hread _ _ _ ih =>
      intro hl hi
      have hl1 := link_pull_clock_le hpull hl (Nat.le_refl _)
      have hi1 := ip_arrive_clock_le (deliver_link_up_notice_true_to_arrive hdeliv) hi (Nat.le_refl _)
      exact ih hl1 (by rw [ip_take_failed_v6_keeps_now hread]; exact hi1)
  obtain ⟨hlFin, hiFin⟩ := hLoop hRun hReady.linkClock hReady.ipClock
  have h := sync_link_due_ready hsync hlFin hiFin
  exact h

/-- Every succeeding `Stack.poll_maintenance_now` preserves `LowerStackReady` and `last_now`. -/
theorem poll_maintenance_now_keeps_ready
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {st st' : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {changed : Bool}
    (hMaint : Stack.poll_maintenance_now (socketUpper tcp udp) st ss = ok (changed, st', ss'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  rw [poll_maintenance_now_eq] at hMaint
  obtain ⟨⟨lower, _⟩, hdrain, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨_, -, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨⟨_, synced⟩, hsync6, hMaint⟩ := Library.bind_ok_inv hMaint
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hMaint)
  have hLow : LowerStackReady lower ∧ lower.last_now = st.last_now := by
    split at hdrain
    · exact drain_link_up_keeps_ready (socketUpper tcp udp) hdrain hReady
    · obtain ⟨rfl, -⟩ := Library.ok_pair_inj hdrain
      exact ⟨hReady, rfl⟩
  unfold Stack.sync6 at hsync6
  obtain ⟨_, -, hsync6⟩ := Library.bind_ok_inv hsync6
  split at hsync6
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6; exact hLow
  · obtain ⟨s1, hcop, hsync6⟩ := Library.bind_ok_inv hsync6
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hsync6
    obtain ⟨hcL, hcI, _, hcNow, hcDue, _⟩ := copied_preserves_layers hcop
    exact ⟨⟨by rw [hcDue, hcL]; exact hLow.1.linkDue,
      by rw [hcL, hcNow]; exact hLow.1.linkClock,
      by rw [hcI, hcNow]; exact hLow.1.ipClock⟩, hcNow.trans hLow.2⟩

/-- Every succeeding `InterfaceOf.pull_phase` preserves `LowerStackReady`,
`last_now`, and `now`. -/
theorem pull_phase_keeps_ready
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {udpEmpty : Bool}
    (hPull : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', ss'))
    (hReady : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.stack.last_now = s.stack.last_now ∧ s'.now = s.now := by
  unfold iface.InterfaceOf.pull_phase at hPull
  obtain ⟨⟨chg, st1, ss1⟩, hMaint, hPull⟩ := Library.bind_ok_inv hPull
  simp only [Std.uncurry_apply_pair] at hPull
  obtain ⟨hr1, hl1⟩ := poll_maintenance_now_keeps_ready tcp udp hMaint hReady
  cases chg with
  | false =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
    exact ⟨hr1, hl1, rfl⟩
  | true =>
    obtain ⟨_, -, hPull⟩ := Library.bind_ok_inv hPull
    obtain ⟨needs, -, hPull⟩ := Library.bind_ok_inv hPull
    cases needs with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
      exact ⟨hr1, hl1, rfl⟩
    | true =>
      obtain ⟨_, -, hPull⟩ := Library.bind_ok_inv hPull
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hPull)
      exact ⟨hr1, hl1, rfl⟩

/-- Every succeeding `pollBeforeEgress` preserves `LowerStackReady` across all
three dispatch branches (steady-state ordinary, `sync_sockets_slow` ordinary,
and `acquisitionBeforeEgress`), with or without `routes_due` / `Stack.configure`,
and monotonically advances `last_now`. -/
theorem poll_before_egress_keeps_ready
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (hPre : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (hReady : LowerStackReady start.ifaceState.stack) :
    LowerStackReady input.state.ifaceState.stack ∧
    start.ifaceState.stack.last_now.val ≤ input.state.ifaceState.stack.last_now.val := by
  have hRxPull : ∀ {isIp : Bool} {st0 : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {now0 : time.Instant},
      (do
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp st0.ifaceState now0 st0.dev st0.sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ now0 isIp received udpEmpty)) = ok input →
      LowerStackReady st0.ifaceState.stack →
      LowerStackReady input.state.ifaceState.stack ∧
        input.state.ifaceState.stack.last_now = st0.ifaceState.stack.last_now := by
    intro isIp st0 now0 hrun hr0
    obtain ⟨⟨_, s1, _, _⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨⟨_, s2, _⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
    cases Library.ok_inj hrun
    obtain ⟨hr1, hl1, _⟩ := receive_frames_keeps_ready isIp false driver tcp udp hrx hr0
    obtain ⟨hr2, hl2, _⟩ := pull_phase_keeps_ready tcp udp hpull hr1
    exact ⟨hr2, hl2.trans hl1⟩
  unfold pollBeforeEgress at hPre
  obtain ⟨isIp, -, hPre⟩ := Library.bind_ok_inv hPre
  obtain ⟨⟨now, s1⟩, hAdv, hPre⟩ := Library.bind_ok_inv hPre
  simp only [Std.uncurry_apply_pair] at hPre
  obtain ⟨hr1, hle1, _⟩ := advance_time_keeps_ready hAdv hReady
  obtain ⟨s2, hRoutes, hPre⟩ := Library.bind_ok_inv hPre
  have h2 : LowerStackReady s2.stack ∧ s2.stack.last_now = s1.stack.last_now := by
    split at hRoutes
    · obtain ⟨hr2, hl2, _⟩ := routes_due_keeps_ready hRoutes hr1
      exact ⟨hr2, hl2⟩
    · cases Library.ok_inj hRoutes; exact ⟨hr1, rfl⟩
  obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
  split at hPre
  · obtain ⟨boot, -, hPre⟩ := Library.bind_ok_inv hPre
    cases boot with
    | false =>
      obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr3, hl3⟩ := hRxPull hPre h2.1
      exact ⟨hr3, by rw [hl3, h2.2]; exact hle1⟩
    | true =>
      obtain ⟨⟨_, _⟩, -, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨⟨_, s3, _⟩, hpull1, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hr3, hl3, _⟩ := pull_phase_keeps_ready tcp udp hpull1 h2.1
      obtain ⟨⟨_, _⟩, -, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨stAcq, hset1, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr4, hl4⟩ := set_acquiring4_keeps_ready hset1 hr3
      obtain ⟨⟨_, s4, _, _⟩, hrx, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hr5, hl5, _⟩ := receive_frames_keeps_ready false true driver tcp udp hrx hr4
      obtain ⟨stReset, hset2, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr6, hl6⟩ := set_acquiring4_keeps_ready hset2 hr5
      obtain ⟨⟨_, s5, _⟩, hpull2, hPre⟩ := Library.bind_ok_inv hPre
      simp only [Std.uncurry_apply_pair] at hPre
      obtain ⟨hr7, hl7, _⟩ := pull_phase_keeps_ready tcp udp hpull2 hr6
      obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
      cases Library.ok_inj hPre
      exact ⟨hr7, by rw [hl7, hl6, hl5, hl4, hl3, h2.2]; exact hle1⟩
  · obtain ⟨hr3, hl3⟩ := hRxPull hPre h2.1
    exact ⟨hr3, by rw [hl3, h2.2]; exact hle1⟩

end StackGlue.Poll
