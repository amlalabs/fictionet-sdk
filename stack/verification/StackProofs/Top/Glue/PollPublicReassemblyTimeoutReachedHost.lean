import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedModel
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import IpLayer.Top.LaterClock
import IpLayer.Effect.PathMtuClock
import IpLayer.Effect.Host.Add6
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.HostParts
import CoreProofs.Lemmas.Loop.Admissible

/-! # What IP's host calls keep of the timed fields

`HostKept` is the setting, the identification table and the clock unchanged. `HostTimed now` is the
same for a call at `now`, where the clock may move up to `now`. The calls are walked as
`PollPublicRouteLifecycleIpOps` walks them for the static routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The setting, the identification table and the clock are unchanged. -/
def HostKept (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.config.reassembly_timeout_ms = h.config.reassembly_timeout_ms ∧ h'.ident4 = h.ident4 ∧
    h'.now = h.now

theorem HostKept.refl (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : HostKept h h := ⟨rfl, rfl, rfl⟩

theorem HostKept.trans {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (ab : HostKept a b)
    (bc : HostKept b c) : HostKept a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.trans ab.2.2⟩

/-- A host call at `now`, no earlier than the host's clock: the setting and the table are unchanged,
and the clock moves forward to `now` at most. -/
def HostTimed (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.now.val ≤ now.val → now.val < U64.max →
    h'.config.reassembly_timeout_ms = h.config.reassembly_timeout_ms ∧ h'.ident4 = h.ident4 ∧
      h.now.val ≤ h'.now.val ∧ h'.now.val ≤ now.val

theorem HostKept.timed {now : U64} {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept h h') : HostTimed now h h' := fun early _ =>
  ⟨kept.1, kept.2.1, by rw [kept.2.2], by rw [kept.2.2]; exact early⟩

theorem HostTimed.refl {now : U64} (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : HostTimed now h h :=
  (HostKept.refl h).timed

theorem HostTimed.trans {now : U64} {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (first : HostTimed now a b) (next : HostTimed now b c) : HostTimed now a c := fun early below =>
  have ⟨set1, table1, clock1, late1⟩ := first early below
  have ⟨set2, table2, clock2, late2⟩ := next late1 below
  ⟨set2.trans set1, table2.trans table1, clock1.trans clock2, late2⟩

/-- Every clock but the last one is read as it is. -/
theorem call_time_of_lt {now read : U64} (below : now.val < U64.max)
    (ran : layer.call_time now = ok read) : read = now := by
  rw [Machines.call_time_eq] at ran
  cases Library.ok_inj ran
  exact Machines.callNow_of_lt below

theorem if_ok_split {α : Type _} {c : Prop} [Decidable c] {t e : Result α} {r : α}
    (h : (if c then t else e) = ok r) : t = ok r ∨ e = ok r := by
  split at h
  · exact .inl h
  · exact .inr h

/-- A tick at `now` reads `now`, if the host's clock is no later. -/
theorem host_tick_timed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}
    (ran : Host.tick mem h now = ok (t, h')) :
    HostTimed now h h' ∧ (h.now.val ≤ now.val → now.val < U64.max → t = now) := by
  unfold Host.tick at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · rename_i later
    have later : h.now.val < read.val := later
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    refine ⟨fun early below => ?_, fun _ below => call_time_of_lt below time⟩
    have := call_time_of_lt below time
    subst this
    exact ⟨rfl, rfl, early, Nat.le_refl _⟩
  · rename_i later
    have later : ¬ h.now.val < read.val := later
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    refine ⟨.refl _, fun early below => ?_⟩
    rw [call_time_of_lt below time] at later
    exact UScalar.eq_of_val_eq (by omega)

theorem host_set_now_timed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (ran : Host.set_now mem h now = ok h') : HostTimed now h h' := by
  intro early below
  unfold Host.set_now at ran
  obtain ⟨read, time, ran⟩ := Library.bind_ok_inv ran
  have := call_time_of_lt below time
  subst this
  obtain ⟨clock, pick, ran⟩ := Library.bind_ok_inv ran
  rw [IpLayerHost.later_clock_of_le early] at pick
  cases Result.ok_injective pick
  pop2 ran
  split at ran <;> (cases Library.ok_inj ran; exact ⟨rfl, rfl, early, Nat.le_refl _⟩)

theorem host_path_mtu_clock_timed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (ran : Host.path_mtu_clock mem h now = ok h') : HostTimed now h h' := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact (host_tick_timed tick).1
  · cases Library.ok_inj ran; exact .refl h

theorem host_settle_owed_timed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (ran : Host.settle_owed mem h now = ok h') : HostTimed now h h' := by
  unfold Host.settle_owed at ran
  pop2 ran; pop ran; pop ran; pop ran; pop2 ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases Library.ok_inj ran
    have ticked := (host_tick_timed tick).1
    exact ticked
  · cases Library.ok_inj ran; exact HostTimed.refl h

end

private def unpackTimedHostFlat {R MB : Usize}
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Array Cidr6 8#usize × Usize × Array Bool 8#usize × Array Bool 8#usize × U128 × U128 × U64 ×
      Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) :
    StackIpHost R MB :=
  match t with
  | (c, t0, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, a2,
     i18, a3, a4, i19, i20, i21, a5, t6, p3, p4) =>
    { config := c, v4 := t0, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := Configured6.mk a2 i18 a3 a4 i19 i20 i21,
      acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

theorem owed_only_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : HostKept h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.config.reassembly_timeout_ms) hf, congrArg (·.ident4) hf, congrArg (·.now) hf⟩

theorem paths_only_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : HostKept h h' := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact ⟨congrArg (·.config.reassembly_timeout_ms) hf, congrArg (·.ident4) hf, congrArg (·.now) hf⟩

theorem host_link_parameters_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {params : fictionet_interface_packets.LinkParameters}
    (hp : Host.link_parameters (ipMem R MB) h params = ok h') : HostKept h h' := by
  unfold Host.link_parameters at hp
  pop hp
  split at hp
  · iterate 3 pop hp
    pop2 hp
    cases Library.ok_inj hp
    exact HostKept.refl h
  · cases Library.ok_inj hp
    exact HostKept.refl h

theorem host_add6_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : Cidr6} {b : Bool}
    (ha : Host.add6 (ipMem R MB) h cidr = ok (b, h')) : HostKept h h' := by
  rw [IpEffect.add6_eq] at ha
  pop ha
  split at ha
  · pop2 ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact HostKept.refl h
    · pop ha; pop ha; cases (Library.ok_pair_inj ha).2; exact HostKept.refl h
  · cases (Library.ok_pair_inj ha).2; exact HostKept.refl h

theorem host_hold6_loop_kept {R MB : Usize}
    {h : StackIpHost R MB} {dep : Bool} {at_ : Usize} {res}
    (hl : Host.hold6_loop (ipMem R MB) h dep at_ = ok res) :
    HostKept h (unpackTimedHostFlat res) := by
  revert h at_ res hl
  apply Host.hold6_loop.fixpoint_induct
    (motive := fun f => ∀ h at_ res, f h at_ = ok res → HostKept h (unpackTimedHostFlat res))
  · exact Loop.answers_admissible2 _
  · intro f ih h at_ res hl
    dsimp only at hl
    split at hl
    · pop hl; pop hl
      obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
      have hSame : HostKept h h1 := by
        split at hh1
        · pop hh1
          obtain ⟨⟨_, _⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
          cases Library.ok_inj hh1
          exact host_add6_kept hadd
        · cases Library.ok_inj hh1; exact HostKept.refl h
      obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
      exact hSame.trans (ih h1 at1 res hl)
    · cases Library.ok_inj hl; exact HostKept.refl h

theorem host_hold6_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {dep : Bool}
    (hh : Host.hold6 (ipMem R MB) h dep = ok h') : HostKept h h' := by
  unfold Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  have hEq : h' = unpackTimedHostFlat res := by
    cases res; exact (Library.ok_inj hh).symm
  rw [hEq]
  exact host_hold6_loop_kept hloop

theorem host_revalidate_owed_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {family : reasm.Version}
    (hr : Host.revalidate_owed (ipMem R MB) h now family = ok h') : HostKept h h' := by
  unfold Host.revalidate_owed at hr
  pop hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  exact HostKept.refl h

theorem ip_apply6_kept {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : Ip.apply6 (ipMem R MB) ip now = ok ip') : HostKept ip.host ip'.host := by
  unfold Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  pop ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  pop ha
  cases Library.ok_inj ha
  have h12 : HostKept ip.host h2 :=
    (host_hold6_kept hh1).trans (host_hold6_kept hh2)
  split at hh3
  · have h3 := host_revalidate_owed_kept hh3
    exact h12.trans h3
  · cases Library.ok_inj hh3; exact h12

theorem v4_timed_out_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v4.timed_out (ipMem R MB) h rsm at_ now = ok h') : HostKept h h' := by
  have hEq : v4.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v4.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.timed_out
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_kept hEq ht

theorem v6_timed_out_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {rsm} {at_ : Usize} {now : U64}
    (ht : v6.timed_out (ipMem R MB) h rsm at_ now = ok h') : HostKept h h' := by
  have hEq : v6.timed_out (ipMem R MB) h rsm at_ now =
      Std.bind (v6.timed_out (ipMem R MB) h rsm at_ now)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.timed_out
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_kept hEq ht

theorem v4_echo_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {hdr : fictionet_proto_ip.ipv4.Header}
    {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : v4.echo (ipMem R MB) h hdr req p = ok h') : HostKept h h' := by
  have hEq : v4.echo (ipMem R MB) h hdr req p =
      Std.bind (v4.echo (ipMem R MB) h hdr req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v4.echo
    frame_steps closing (IpLayerTop.v4_send_owed _ _ _ _ _)
  exact owed_only_kept hEq he

theorem v4_handle_redirect_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {sender : U32} {msg : Slice U8}
    (hr : v4.handle_redirect (ipMem R MB) h sender msg = ok h') : HostKept h h' := by
  have hEq : v4.handle_redirect (ipMem R MB) h sender msg =
      Std.bind (v4.handle_redirect (ipMem R MB) h sender msg)
        (fun r => ok { r with config := h.config, ident4 := h.ident4, now := h.now }) := by
    unfold v4.handle_redirect
    frame_steps
  rw [hr, Std.bind_ok, ok.injEq] at hEq
  exact ⟨congrArg (·.config.reassembly_timeout_ms) hEq, congrArg (·.ident4) hEq, congrArg (·.now) hEq⟩

theorem v6_echo_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {req : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    (he : v6.echo (ipMem R MB) h pkt at_ req p = ok h') : HostKept h h' := by
  have hEq : v6.echo (ipMem R MB) h pkt at_ req p =
      Std.bind (v6.echo (ipMem R MB) h pkt at_ req p)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.echo
    frame_steps closing (IpLayerTop.v6_send_owed _ _ _ _ _ _)
  exact owed_only_kept hEq he

theorem v6_echo_whole_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {pkt : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {p : Slice U8}
    (he : v6.echo_whole (ipMem R MB) h pkt at_ p = ok h') : HostKept h h' := by
  unfold v6.echo_whole at he
  obtain ⟨o, -, he⟩ := Library.bind_ok_inv he
  cases o with
  | none => cases Library.ok_inj he; exact HostKept.refl _
  | some m =>
    cases m with
    | V6EchoRequest _ _ =>
      obtain ⟨b, -, he⟩ := Library.bind_ok_inv he
      cases b with
      | true => cases Library.ok_inj he; exact HostKept.refl _
      | false => exact v6_echo_kept he
    | _ => cases Library.ok_inj he; exact HostKept.refl _

theorem v6_parameter_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {prob : v6.Problem}
    (hp : v6.parameter (ipMem R MB) h now cast p prob = ok h') : HostKept h h' := by
  have hEq : v6.parameter (ipMem R MB) h now cast p prob =
      Std.bind (v6.parameter (ipMem R MB) h now cast p prob)
        (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))) := by
    unfold v6.parameter
    frame_steps closing (IpLayerTop.v6_report_owed _ _ _ _ _ _)
  exact owed_only_kept hEq hp

theorem v6_icmp_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {frags : Bool} {d : Slice U8} {a}
    (hi : v6.icmp (ipMem R MB) h now frags d = ok (a, h')) : HostKept h h' := by
  unfold v6.icmp at hi
  obtain ⟨r, -, hi⟩ := Library.bind_ok_inv hi
  cases r with
  | Err _ => cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
  | Ok pkt =>
    cases htail : pkt.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      simp only [htail] at hi; cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
    | Upper _ _ =>
      simp only [htail] at hi
      obtain ⟨o, -, hi⟩ := Library.bind_ok_inv hi
      cases o with
      | none => cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
      | some msg =>
        cases msg with
        | V6EchoRequest _ _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | true => cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
          | false =>
            obtain ⟨_, hecho, hi⟩ := Library.bind_ok_inv hi
            cases (Library.ok_pair_inj hi).2
            exact v6_echo_kept hecho
        | V6PacketTooBig _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
          | true =>
            obtain ⟨_, -, hi⟩ := Library.bind_ok_inv hi
            split at hi
            · cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
            · obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
              cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact HostKept.refl _)
        | _ =>
          obtain ⟨b, -, hi⟩ := Library.bind_ok_inv hi
          cases b with
          | false => cases (Library.ok_pair_inj hi).2; exact HostKept.refl _
          | true =>
            obtain ⟨o1, -, hi⟩ := Library.bind_ok_inv hi
            cases o1 <;> (cases (Library.ok_pair_inj hi).2; exact HostKept.refl _)

end StackGlue.Poll
