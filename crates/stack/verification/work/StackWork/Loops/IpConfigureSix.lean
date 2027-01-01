import FictionetLayerIpCounted.Ip_configure6_loop
import FictionetLayerIpCounted.Configured6_reported_loop
import IpWork.BuildAddrs
import IpLayer.Effect.Host.Add6
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of IP's IPv6 configuration, as the stack's `configure` calls it

`Ip.configure6` copies at most the given addresses into its configured set,
one round each, and each looks through the old set for what the link reported
of it (`Configured6.reported`), so a round costs one step per address
configured before; then `Ip.apply6` installs each assigned one with `Host.add6`
(`Host.hold6`, once for the addresses in use and once for the deprecated ones)
and revalidates the owed IPv6 sends once. The revalidation's work is a
premise about the host it actually revalidates (the same ICMP queue and IPv6
routes, at most the IPv6 address limit of addresses);
`IpConfigureSixCost.lean` supplies it. -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip.Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem configured6_work : Bounded CONFIGURED6 1 := by
  unfold CONFIGURED6
  bound_done

theorem configured6_reported_loop_work (self : fictionet_layer_ip.Configured6) (address : U128)
    (at_ : Usize) :
    Bounded (Configured6.reported_loop self address at_) (self.len.val - at_.val) := by
  generalize hk : self.len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Configured6.reported_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ self.len (by scalar_tac)
      have IH : Bounded (Configured6.reported_loop self address nxt) (self.len.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

/-- What the link reported of an address: one step per address configured. -/
theorem configured6_reported_work (self : fictionet_layer_ip.Configured6) (address : U128) :
    Bounded (Configured6.reported self address) (1 + self.len.val) := by
  unfold Configured6.reported
  exact Bounded.bind_tick (configured6_reported_loop_work self address 0#usize)

theorem ip_configure6_loop_work (addresses : Slice fictionet_layer_ip.Cidr6)
    (old six : fictionet_layer_ip.Configured6) (at_ : Usize) :
    Bounded (Ip.configure6_loop addresses old six at_)
      (((Slice.len addresses).val - at_.val) * (3 + old.len.val) + 1) := by
  generalize hk : (Slice.len addresses).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing six at_ with
  | _ k ih =>
    subst hk
    rw [Ip.configure6_loop]
    have conf := configured6_work
    rw [show ((Slice.len addresses).val - at_.val) * (3 + old.len.val) + 1 =
      1 + ((Slice.len addresses).val - at_.val) * (3 + old.len.val) by omega]
    apply Bounded.bind conf
    intro limit
    bound_ite
    · rename_i hlt
      have hlt' : at_.val < (Slice.len addresses).val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        scalar_tac
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len addresses) hlt'
      have hstep := Counted.mul_step (3 + old.len.val) hnxtv hlt'
      have IH : ∀ six, Bounded (Ip.configure6_loop addresses old six nxt)
          (((Slice.len addresses).val - nxt.val) * (3 + old.len.val) + 1) :=
        fun six => ih _ (by scalar_tac) six nxt rfl
      have look := fun a => configured6_reported_work old a
      clear ih
      bound_walk_split
      all_goals omega
    · bound_done

/-- A configured-set copy ends at an index no past the given addresses. -/
theorem ip_configure6_loop_at_le (addresses : Slice fictionet_layer_ip.Cidr6)
    (old six : fictionet_layer_ip.Configured6) (at_ : Usize)
    (r : fictionet_layer_ip.Configured6 × Usize)
    (run : fictionet_layer_ip.Ip.configure6_loop addresses old six at_ = ok r)
    (start : at_.val ≤ (Slice.len addresses).val) :
    r.2.val ≤ (Slice.len addresses).val := by
  generalize hk : (Slice.len addresses).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing six at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Ip.configure6_loop] at run
    obtain ⟨limit, _, run⟩ := bind_ok_inv run
    split at run
    · rename_i hlt
      have hlt' : at_.val < (Slice.len addresses).val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        scalar_tac
      obtain ⟨c, _, run⟩ := bind_ok_inv run
      obtain ⟨flags, _, run⟩ := bind_ok_inv run
      obtain ⟨a, _, run⟩ := bind_ok_inv run
      obtain ⟨a1, _, run⟩ := bind_ok_inv run
      obtain ⟨a2, _, run⟩ := bind_ok_inv run
      obtain ⟨a3, _, run⟩ := bind_ok_inv run
      obtain ⟨a4, _, run⟩ := bind_ok_inv run
      obtain ⟨nxt, hnxt, run⟩ := bind_ok_inv run
      obtain ⟨nxt', hnxt', hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len addresses) hlt'
      rw [hnxt'] at hnxt
      have e := Library.ok_inj hnxt
      subst e
      exact ih _ (by scalar_tac) _ _ run (by scalar_tac) rfl
    · have e := Library.ok_inj run
      subst e
      exact start

/-- `Host.add6` keeps the configured IPv6 set. -/
theorem host_add6_six (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entry : fictionet_layer_ip.Cidr6) (r : Bool × fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (run : fictionet_layer_ip.Host.add6 mem host entry = ok r) : r.2.six = host.six := by
  rw [IpEffect.add6_eq] at run
  obtain ⟨valid, _, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨pair, _, run⟩ := bind_ok_inv run
    rcases pair with ⟨places, back⟩
    change (if (decide (host.v6_len ≥ Slice.len places) ||
      decide (host.v6_len ≥ host.address_limits.2)) = true then _ else _) = ok r at run
    split at run
    · have e := Library.ok_inj run
      subst e
      rfl
    · obtain ⟨updated, _, run⟩ := bind_ok_inv run
      obtain ⟨count, _, run⟩ := bind_ok_inv run
      have e := Library.ok_inj run
      subst e
      rfl
  · have e := Library.ok_inj run
    subst e
    rfl

/-- The fields `Host.hold6_loop` answers, read from a host. -/
abbrev hold6Fields (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (h.config, h.v4, h.v4_len, h.v6, h.v6_len, h.last4, h.last6, h.limit, h.limit4, h.icmp,
    h.payload_max, h.routes4_len, h.routes6_len, h.default4, h.default6, h.now, h.last4_until, h.last6_until, h.routes4,
    h.routes6, h.want_wake, h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_set,
    h.redirect4_gw, h.redirect4_router, h.groups4_len, h.groups6_len, h.groups4, h.groups6, h.reports, h.pmtu6, h.path_mtu_entries,
    h.has_pmtu4, h.has_pmtu6, h.ident4, h.ident6, h.link_mtu6, h.six.addresses, h.six.len,
    h.six.assigned, h.six.deprecated, h.six.refused, h.six.duplicate, h.six.gateway, h.six.router, h.six.changes, h.acquiring4,
    h.pmtu4, h.address_limits, h.route_limits)

/-- `Host.hold6_loop` keeps the configured IPv6 set. -/
theorem host_hold6_loop_six (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (deprecated : Bool) :
    ∀ (fuel : Nat) (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize),
      host.six.len.val - at_.val = fuel → ∀ r,
      fictionet_layer_ip.Host.hold6_loop mem host deprecated at_ = ok r →
      ∃ host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
        host'.six = host.six ∧ r = hold6Fields host' := by
  intro fuel
  induction fuel with
  | zero =>
    intro host at_ rest r run
    rw [fictionet_layer_ip.Host.hold6_loop] at run
    have done : ¬ at_ < host.six.len := by scalar_tac
    rw [ite_eq_right done] at run
    exact ⟨host, rfl, (Library.ok_inj run).symm⟩
  | succ fuel ih =>
    intro host at_ rest r run
    rw [fictionet_layer_ip.Host.hold6_loop] at run
    have more : at_ < host.six.len := by scalar_tac
    rw [ite_eq_left more] at run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨host1, step, run⟩ := bind_ok_inv run
    have same : host1.six = host.six := by
      split at step
      · obtain ⟨cidr, _, step⟩ := bind_ok_inv step
        obtain ⟨pair, added, step⟩ := bind_ok_inv step
        rcases pair with ⟨b, host2⟩
        have e := Library.ok_inj step
        subst e
        exact host_add6_six mem host cidr (b, host2) added
      · exact (Library.ok_inj step) ▸ rfl
    obtain ⟨nxt, hnxt, run⟩ := bind_ok_inv run
    obtain ⟨nxt', hnxt', hnxtv⟩ := Loop.loopIndex_next at_ host.six.len more
    rw [hnxt'] at hnxt
    have e := Library.ok_inj hnxt
    subst e
    obtain ⟨host', six', hr⟩ := ih host1 nxt' (by rw [same]; scalar_tac) r run
    exact ⟨host', six'.trans same, hr⟩

/-- `Host.hold6` keeps the configured IPv6 set. -/
theorem host_hold6_six (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (deprecated : Bool)
    (run : fictionet_layer_ip.Host.hold6 mem host deprecated = ok host') : host'.six = host.six := by
  unfold fictionet_layer_ip.Host.hold6 at run
  obtain ⟨r, loop, run⟩ := bind_ok_inv run
  obtain ⟨h2, six, hr⟩ := host_hold6_loop_six mem deprecated _ host 0#usize rfl r loop
  subst hr
  have e := Library.ok_inj run
  subst e
  exact six

/-- What `Host.add6` reads back: the ICMP queue, the IPv6 route count and
the address limits stay, and the IPv6 address count does not pass the
larger of its old value and the IPv6 address limit. -/
theorem host_add6_frame (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entry : fictionet_layer_ip.Cidr6) (r : Bool × fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (run : fictionet_layer_ip.Host.add6 mem host entry = ok r) :
    r.2.icmp = host.icmp ∧ r.2.routes6_len = host.routes6_len ∧
      r.2.address_limits = host.address_limits ∧
      r.2.v6_len.val ≤ max host.v6_len.val host.address_limits.2.val := by
  rw [IpEffect.add6_eq] at run
  obtain ⟨valid, _, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨pair, _, run⟩ := bind_ok_inv run
    rcases pair with ⟨places, back⟩
    change (if (decide (host.v6_len ≥ Slice.len places) ||
      decide (host.v6_len ≥ host.address_limits.2)) = true then _ else _) = ok r at run
    split at run
    · have e := Library.ok_inj run
      subst e
      exact ⟨rfl, rfl, rfl, Nat.le_max_left _ _⟩
    · rename_i room
      obtain ⟨updated, _, run⟩ := bind_ok_inv run
      obtain ⟨count, hcount, run⟩ := bind_ok_inv run
      have e := Library.ok_inj run
      subst e
      have below : host.v6_len.val < host.address_limits.2.val := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
        scalar_tac
      obtain ⟨c', hc', value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := host.v6_len) (y := 1#usize) (by scalar_tac))
      rw [hc'] at hcount
      have e2 := Library.ok_inj hcount
      subst e2
      refine ⟨rfl, rfl, rfl, ?_⟩
      have : c'.val = host.v6_len.val + 1 := by rw [value]; rfl
      change c'.val ≤ _
      omega
  · have e := Library.ok_inj run
    subst e
    exact ⟨rfl, rfl, rfl, Nat.le_max_left _ _⟩

/-- What `Host.hold6_loop` keeps: the configured set, the ICMP queue, the
IPv6 route count and the address limits; the IPv6 address count stays at or
below the larger of its old value and the IPv6 address limit. -/
theorem host_hold6_loop_frame (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (deprecated : Bool) :
    ∀ (fuel : Nat) (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize),
      host.six.len.val - at_.val = fuel → ∀ r,
      fictionet_layer_ip.Host.hold6_loop mem host deprecated at_ = ok r →
      ∃ host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
        host'.six = host.six ∧ host'.icmp = host.icmp ∧ host'.routes6_len = host.routes6_len ∧
        host'.address_limits = host.address_limits ∧
        host'.v6_len.val ≤ max host.v6_len.val host.address_limits.2.val ∧
        r = hold6Fields host' := by
  intro fuel
  induction fuel with
  | zero =>
    intro host at_ rest r run
    rw [fictionet_layer_ip.Host.hold6_loop] at run
    have done : ¬ at_ < host.six.len := by scalar_tac
    rw [ite_eq_right done] at run
    exact ⟨host, rfl, rfl, rfl, rfl, Nat.le_max_left _ _, (Library.ok_inj run).symm⟩
  | succ fuel ih =>
    intro host at_ rest r run
    rw [fictionet_layer_ip.Host.hold6_loop] at run
    have more : at_ < host.six.len := by scalar_tac
    rw [ite_eq_left more] at run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨host1, step, run⟩ := bind_ok_inv run
    have kept : host1.six = host.six ∧ host1.icmp = host.icmp ∧
        host1.routes6_len = host.routes6_len ∧ host1.address_limits = host.address_limits ∧
        host1.v6_len.val ≤ max host.v6_len.val host.address_limits.2.val := by
      split at step
      · obtain ⟨cidr, _, step⟩ := bind_ok_inv step
        obtain ⟨pair, added, step⟩ := bind_ok_inv step
        rcases pair with ⟨b, host2⟩
        have e := Library.ok_inj step
        subst e
        obtain ⟨i, r6, lim, len⟩ := host_add6_frame mem host cidr (b, host2) added
        exact ⟨host_add6_six mem host cidr (b, host2) added, i, r6, lim, len⟩
      · have e := Library.ok_inj step
        subst e
        exact ⟨rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩
    obtain ⟨same, icmp, r6, lim, len⟩ := kept
    obtain ⟨nxt, hnxt, run⟩ := bind_ok_inv run
    obtain ⟨nxt', hnxt', hnxtv⟩ := Loop.loopIndex_next at_ host.six.len more
    rw [hnxt'] at hnxt
    have e := Library.ok_inj hnxt
    subst e
    obtain ⟨host', six', icmp', r6', lim', len', hr⟩ :=
      ih host1 nxt' (by rw [same]; scalar_tac) r run
    refine ⟨host', six'.trans same, icmp'.trans icmp, r6'.trans r6, lim'.trans lim, ?_, hr⟩
    rw [lim] at len'
    omega

/-- What `Host.hold6` keeps, as `host_hold6_loop_frame` states it. -/
theorem host_hold6_frame (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (deprecated : Bool)
    (run : fictionet_layer_ip.Host.hold6 mem host deprecated = ok host') :
    host'.icmp = host.icmp ∧ host'.routes6_len = host.routes6_len ∧
      host'.address_limits = host.address_limits ∧
      host'.v6_len.val ≤ max host.v6_len.val host.address_limits.2.val := by
  unfold fictionet_layer_ip.Host.hold6 at run
  obtain ⟨r, loop, run⟩ := bind_ok_inv run
  obtain ⟨h2, _, icmp, r6, lim, len, hr⟩ := host_hold6_loop_frame mem deprecated _ host 0#usize rfl r loop
  subst hr
  have e := Library.ok_inj run
  subst e
  exact ⟨icmp, r6, lim, len⟩

theorem ip_hold6_loop_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (deprecated : Bool) (at_ : Usize) :
    Bounded (Host.hold6_loop mem host deprecated at_) ((host.six.len.val - at_.val) * 5) := by
  generalize hk : host.six.len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [Host.hold6_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ host.six.len (by scalar_tac)
      have remaining : host.six.len.val - at_.val = (host.six.len.val - nxt.val) + 1 := by
        scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      rw [show (host.six.len.val - nxt.val) * 5 + 5 = 1 + (4 + (host.six.len.val - nxt.val) * 5)
        by omega]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro assigned _
      apply Bounded.bind_lift
      intro dep _
      apply Bounded.bind_dep (K₁ := 4)
      · apply Bounded.ite_same
        · intro _
          apply Bounded.bind_lift
          intro cidr _
          apply (Bounded.bind (K₂ := 0) (Host.add6.work mem host cidr)
            (fun pair => by rcases pair with ⟨_, host2⟩; exact Bounded.pure host2)).mono
          omega
        · intro _
          exact Bounded.pure_le host 4
      · intro host1 c run
        have same : host1.six = host.six := by
          split at run
          · obtain ⟨cidr, c1, c2, read, run, _⟩ := run_bind_inv_explicit run
            obtain ⟨pair, c3, c4, added, run, _⟩ := run_bind_inv_explicit run
            rcases pair with ⟨b, host2⟩
            obtain ⟨eq, _⟩ := run_pure_value_ok run
            rw [eq]
            have native := (Host.add6.erase mem host cidr (b, host2)).mpr ⟨c3, added⟩
            exact host_add6_six mem host cidr (b, host2) native
          · obtain ⟨eq, _⟩ := run_pure_value_ok run
            rw [eq]
        apply Bounded.bind_lift
        intro at1 hat1
        rw [hnxt] at hat1
        have e := Library.ok_inj hat1
        subst e
        apply ih _ (by scalar_tac) host1 nxt
        rw [same]
    · bound_done

theorem ip_hold6_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (deprecated : Bool) :
    Bounded (Host.hold6 mem host deprecated) (1 + host.six.len.val * 5) := by
  unfold Host.hold6
  have loop := ip_hold6_loop_work mem host deprecated 0#usize
  bound_done_split

theorem ip_apply6_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (V : Nat)
    (revalidateCost : ∀ host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      host.icmp = self.host.icmp → host.routes6_len = self.host.routes6_len →
      host.v6_len.val ≤ self.host.address_limits.2.val →
      Bounded (Host.revalidate_owed mem host now .V6) V) :
    Bounded (Ip.apply6 mem self now) (3 + self.host.six.len.val * 10 + V) := by
  unfold Ip.apply6
  rw [show 3 + self.host.six.len.val * 10 + V =
    1 + ((1 + self.host.six.len.val * 5) + ((1 + self.host.six.len.val * 5) + V)) by omega]
  apply Bounded.bind_tick
  apply Bounded.bind_dep (ip_hold6_work mem { self.host with v6_len := 0#usize } false)
  intro host c run
  have native := (Host.hold6.erase mem _ false host).mpr ⟨c, run⟩
  have six := host_hold6_six mem _ host false native
  obtain ⟨icmp1, r61, lim1, len1⟩ := host_hold6_frame mem _ host false native
  have second := ip_hold6_work mem host true
  rw [six] at second
  apply Bounded.bind_dep second
  intro host1 c1 run1
  have native1 := (Host.hold6.erase mem _ true host1).mpr ⟨c1, run1⟩
  obtain ⟨icmp2, r62, lim2, len2⟩ := host_hold6_frame mem _ host1 true native1
  have reval := revalidateCost
  have fits : host1.v6_len.val ≤ self.host.address_limits.2.val := by
    simp only at len1 lim1
    rw [lim1] at len2
    have : (0#usize : Usize).val = 0 := rfl
    omega
  have revalHere : ∀ host2 : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      host2.icmp = host1.icmp → host2.routes6_len = host1.routes6_len →
      host2.v6_len = host1.v6_len → Bounded (Host.revalidate_owed mem host2 now .V6) V :=
    fun host2 e1 e2 e3 => reval host2 (by rw [e1, icmp2, icmp1])
      (by rw [e2, r62, r61]) (by rw [e3]; exact fits)
  clear reval
  bound_done_split

theorem ip_configure6_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice fictionet_layer_ip.Cidr6) (gateway : U128) (V : Nat)
    (revalidateCost : ∀ host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      host.icmp = self.host.icmp → host.routes6_len = self.host.routes6_len →
      host.v6_len.val ≤ self.host.address_limits.2.val →
      Bounded (Host.revalidate_owed mem host now .V6) V) :
    Bounded (Ip.configure6 mem self now addresses gateway)
      (5 + (13 + self.host.six.len.val) * (Slice.len addresses).val + V) := by
  unfold Ip.configure6
  rw [show 5 + (13 + self.host.six.len.val) * (Slice.len addresses).val + V =
    1 + (((Slice.len addresses).val - (0#usize).val) * (3 + self.host.six.len.val) + 1 +
      (3 + (Slice.len addresses).val * 10 + V)) by
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]; ring]
  apply Bounded.bind_tick
  apply Bounded.bind_dep (ip_configure6_loop_work addresses self.host.six self.host.six 0#usize)
  rintro ⟨six, at_⟩ c run
  have native := (Ip.configure6_loop.erase addresses self.host.six self.host.six 0#usize (six, at_)).mpr ⟨c, run⟩
  have le := ip_configure6_loop_at_le addresses self.host.six self.host.six 0#usize (six, at_) native (by simp)
  simp only at le
  dsimp only
  refine (ip_apply6_work mem _ now V ?_).mono ?_
  · intro host a b c
    exact revalidateCost host a b c
  · simp only
    omega

end fictionet_stack.Counted
