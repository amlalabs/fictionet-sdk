import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedFragment

/-! # An arrival at IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

theorem ip_unblocked_timed {R MB : Usize} {now : U64}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : IpTimed now s s' := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
  cases Library.ok_inj h
  exact .of_host (HostTimed.refl _) rfl

theorem ip_lower_progress_timed {R MB : Usize} {now : U64}
    {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : IpTimed now s s' := by
  unfold ipTakes at h
  dsimp only at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl
  · cases Library.ok_inj h; exact .of_host (HostTimed.refl _) rfl

theorem ip_apply6_slots {R MB : Usize} {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ran : Ip.apply6 (ipMem R MB) ip now = ok ip') : ip'.reasm.slots = ip.reasm.slots := by
  unfold Ip.apply6 at ran
  iterate 5 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

theorem ip_apply6_timed {R MB : Usize} {ip ip' : StackEffect.StackIp R MB} {t now : U64}
    (ran : Ip.apply6 (ipMem R MB) ip now = ok ip') : IpTimed t ip ip' :=
  .of_host (ip_apply6_kept ran).timed (ip_apply6_slots ran)

theorem ip_arrive_timed {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (ipTakes R MB).arrive ip now below = ok (a, ip')) : IpTimed now ip ip' := by
  dsimp only [ipTakes] at ha
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ha
  obtain ⟨now1, time, ha⟩ := Library.bind_ok_inv ha
  suffices timed : IpTimed now1 ip ip' from fun early below => by
    obtain rfl := call_time_of_lt below time
    exact timed early below
  cases below with
  | Packet ii =>
    cases ii with
    | Ipv4 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Same : HostTimed now1 ip.host h1 := by
        split at hh1
        · exact host_set_now_timed hh1
        · cases Library.ok_inj hh1; exact HostTimed.refl _
      refine IpTimed.trans (b := { ip with host := h1 }) (.of_host h1Same rfl) ?_
      unfold v4.arrive at ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact .of_host (HostTimed.refl _) rfl
      | some _ =>
        obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | true =>
          obtain ⟨⟨_, b1⟩, -, ha⟩ := Library.bind_ok_inv ha
          simp only [Std.uncurry_apply_pair] at ha
          cases b1 with
          | true =>
            obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2; exact .of_host (HostTimed.refl _) rfl
          | false => cases (Library.ok_pair_inj ha).2; exact .of_host (HostTimed.refl _) rfl
        | false =>
          obtain ⟨frag, -, ha⟩ := Library.bind_ok_inv ha
          cases frag with
          | true => exact v4_fragment_timed ha
          | false =>
            obtain ⟨⟨_, _⟩, hdel, ha⟩ := Library.bind_ok_inv ha
            cases (Library.ok_pair_inj ha).2
            unfold v4.deliver at hdel
            split at hdel
            · exact .of_host (v4_icmp_timed hdel) rfl
            · iterate 2 obtain ⟨_, -, hdel⟩ := Library.bind_ok_inv hdel
              cases (Library.ok_pair_inj hdel).2; exact .of_host (HostTimed.refl _) rfl
    | Ipv6 _ _ =>
      obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
      have h1Same : HostTimed now1 ip.host h1 := by
        split at hh1
        · exact host_set_now_timed hh1
        · cases Library.ok_inj hh1; exact HostTimed.refl _
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      unfold v6.arrive at ha
      obtain ⟨dec, -, ha⟩ := Library.bind_ok_inv ha
      obtain ⟨o, -, ha⟩ := Library.bind_ok_inv ha
      cases o with
      | none => cases (Library.ok_pair_inj ha).2; exact .of_host h1Same rfl
      | some _ =>
        obtain ⟨b, -, ha⟩ := Library.bind_ok_inv ha
        cases b with
        | false => cases (Library.ok_pair_inj ha).2; exact .of_host h1Same rfl
        | true =>
          obtain ⟨b1, -, ha⟩ := Library.bind_ok_inv ha
          cases b1 with
          | false => cases (Library.ok_pair_inj ha).2; exact .of_host h1Same rfl
          | true =>
            cases dec with
            | Ok pkt =>
              have hdel : ∀ {h2 : StackIpHost R MB} {link d a'},
                  v6.deliver (ipMem R MB) h1 now1 pkt link false d = ok (a', h2) →
                  HostTimed now1 ip.host h2 := by
                intro h2 link d a' hd
                unfold v6.deliver at hd
                cases htail : pkt.tail with
                | Ipsec _ _ | NoNext _ | Fragment _ =>
                  simp only [htail] at hd; cases (Library.ok_pair_inj hd).2; exact h1Same
                | Upper _ _ =>
                  simp only [htail] at hd
                  obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                  rcases if_ok_split hd with hd | hd
                  · cases (Library.ok_pair_inj hd).2; exact h1Same
                  · rcases if_ok_split hd with hd | hd
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      rcases if_ok_split hd with hd | hd
                      · obtain ⟨_, hset, hd⟩ := Library.bind_ok_inv hd
                        have h3Same := h1Same.trans (host_settle_owed_timed hset)
                        rcases if_ok_split hd with hd | hd
                        · cases (Library.ok_pair_inj hd).2; exact h3Same
                        · obtain ⟨⟨_, _⟩, ht, hd⟩ := Library.bind_ok_inv hd
                          simp only [Std.uncurry_apply_pair] at hd
                          exact h3Same.trans (host_tick_then ht (v6_icmp_kept hd).timed)
                      · obtain ⟨⟨_, _⟩, ht, hd⟩ := Library.bind_ok_inv hd
                        simp only [Std.uncurry_apply_pair] at hd
                        exact h1Same.trans (host_tick_then ht (v6_icmp_kept hd).timed)
                    · obtain ⟨_, -, hd⟩ := Library.bind_ok_inv hd
                      cases (Library.ok_pair_inj hd).2; exact h1Same
              cases htail : pkt.tail with
              | Upper _ _ | Ipsec _ _ | NoNext _ =>
                simp only [htail] at ha
                obtain ⟨⟨_, _⟩, hd, ha⟩ := Library.bind_ok_inv ha
                cases (Library.ok_pair_inj ha).2; exact .of_host (hdel hd) rfl
              | Fragment _ =>
                simp only [htail] at ha
                simp only [↓reduceIte] at ha
                exact .trans (b := { ip with host := h1 }) (.of_host h1Same rfl) (v6_gather_timed ha)
            | Err _ =>
              obtain ⟨o1, -, ha⟩ := Library.bind_ok_inv ha
              cases o1 with
              | none => cases (Library.ok_pair_inj ha).2; exact .of_host h1Same rfl
              | some _ =>
                dsimp only at ha
                rcases if_ok_split ha with ha | ha
                · obtain ⟨_, hset, ha⟩ := Library.bind_ok_inv ha
                  have h2Same := h1Same.trans (host_settle_owed_timed hset)
                  rcases if_ok_split ha with ha | ha
                  · cases (Library.ok_pair_inj ha).2; exact .of_host h2Same rfl
                  · obtain ⟨⟨_, _⟩, ht, ha⟩ := Library.bind_ok_inv ha
                    simp only [Std.uncurry_apply_pair] at ha
                    obtain ⟨_, hp, ha⟩ := Library.bind_ok_inv ha
                    cases (Library.ok_pair_inj ha).2
                    exact .of_host (h2Same.trans (host_tick_then ht (v6_parameter_kept hp).timed)) rfl
                · obtain ⟨⟨_, _⟩, ht, ha⟩ := Library.bind_ok_inv ha
                  simp only [Std.uncurry_apply_pair] at ha
                  obtain ⟨_, hp, ha⟩ := Library.bind_ok_inv ha
                  cases (Library.ok_pair_inj ha).2
                  exact .of_host (h1Same.trans (host_tick_then ht (v6_parameter_kept hp).timed)) rfl
    | Failure _ => cases (Library.ok_pair_inj ha).2; exact .of_host (HostTimed.refl _) rfl
  | Address rep =>
    obtain ⟨ip1, ha6, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h1Same : IpTimed now1 ip ip1 := by
      unfold Ip.address6 at ha6
      cases rep <;> (
        obtain ⟨⟨_, _, _, _, _, _, _, chg⟩, -, ha6⟩ := Library.bind_ok_inv ha6
        simp only [Std.uncurry_apply_pair] at ha6
        cases chg with
        | true =>
          simp only [↓reduceIte] at ha6
          refine .trans ?_ (ip_apply6_timed ha6)
          exact .of_host (HostTimed.refl _) rfl
        | false => cases Library.ok_inj ha6; exact .of_host (HostTimed.refl _) rfl)
    exact h1Same.trans (ip_lower_progress_timed hlp)
  | Unreachable _ =>
    obtain ⟨ip1, hunr, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h1Same : IpTimed now1 ip ip1 := by
      unfold Ip.unreachable at hunr
      iterate 2 obtain ⟨_, -, hunr⟩ := Library.bind_ok_inv hunr
      split at hunr <;> (cases Library.ok_inj hunr; exact .of_host (HostTimed.refl _) rfl)
    exact h1Same.trans (ip_lower_progress_timed hlp)
  | Parameters _ =>
    obtain ⟨h1, hlp0, ha⟩ := Library.bind_ok_inv ha
    have h1Same := IpTimed.of_host (now := now1) (a := ip) (b := { ip with host := h1 }) (host_link_parameters_kept hlp0).timed rfl
    obtain ⟨ip1, hrt, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨_, hlp, ha⟩ := Library.bind_ok_inv ha
    cases (Library.ok_pair_inj ha).2
    have h2Same : IpTimed now1 { ip with host := h1 } ip1 := by
      unfold Ip.router6 at hrt
      split at hrt
      · refine .trans ?_ (ip_apply6_timed hrt)
        exact .of_host (HostTimed.refl _) rfl
      · cases Library.ok_inj hrt; exact .of_host (HostTimed.refl _) rfl
    exact (h1Same.trans h2Same).trans (ip_lower_progress_timed hlp)

end StackGlue.Poll
