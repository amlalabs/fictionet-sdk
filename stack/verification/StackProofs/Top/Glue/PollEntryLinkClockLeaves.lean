import Library
import CallTime
import CoreProofs.Lemmas.Loop.Admissible
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollEgressLinkClockLeaves
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.Owe
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.PullPop
import LinkLayer.Effect.Refused
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import StackProofs.Top.Glue.PollRankLowerOps
import StackProofs.Top.Glue.PollRankLowerTimers

/-! Pure native Link clock-bound leaves for the pre-egress poll prefix:
address configuration, broadcast installation, IPv6 discovery requests,
frame arrival, refusals, and link-up pulls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Shared clock-bound arithmetic -/

theorem advancedNow_val_le {cur now bound : U64}
    (hcur : cur.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    (LinkEffect.advancedNow cur now).val ≤ bound.val := by
  rw [LinkEffect.advancedNow_val]
  omega

private theorem same_now_eq {a b : ArrayLink} (h : LinkRecord.Part.now.Same a b) :
    b.now = a.now := by
  simpa [LinkRecord.Part.Same] using h

/-! ## Section 2: Link clock preservation across configure, arrive, refused, and pull -/

private theorem link_withdraw4_keeps_now
    {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU} {addr : U32}
    (h : fictionet_layer_link.Link.withdraw4 mem s addr = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.Link.withdraw4 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; rfl
  · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    iterate 4 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h; rfl

theorem link_address4_keeps_now
    {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {req : fictionet_interface_packets.Address4Request}
    (h : fictionet_layer_link.Link.address4 mem s req = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.Link.address4 at h
  cases req with
  | Install _ =>
    obtain ⟨b, -, h⟩ := Library.bind_ok_inv h
    cases b with
    | true => cases Library.ok_inj h; rfl
    | false =>
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      split at h
      · iterate 3 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h; rfl
      · cases Library.ok_inj h; rfl
  | Withdraw _ => exact link_withdraw4_keeps_now h

private theorem set_ipv4_broadcasts_loop_keeps_now
    {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {cur final : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (r : LinkEffect.SetIpv4BroadcastsLoopRun mem cur at_ final) : final.now = cur.now := by
  induction r with
  | done _ => rfl
  | clear _ _ _ _ hforget _ _ _ _ ih =>
    rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    exact ih
  | keep _ _ _ _ _ _ ih => exact ih

theorem link_set_ipv4_broadcasts_keeps_now
    {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU} {bcasts : Slice U32}
    (h : fictionet_layer_link.Link.set_ipv4_broadcasts mem s bcasts = ok s') : s'.now = s.now := by
  obtain ⟨⟨_, _, _, _, afterLoop, afterTrim, arpDue⟩, run⟩ :=
    LinkEffect.set_ipv4_broadcasts_to_run mem s bcasts s' h
  have h1 := set_ipv4_broadcasts_loop_keeps_now run.loopRun
  have htrim := (LinkEffect.trim_neighbours_effect mem afterLoop afterTrim).mp run.trimCall
  cases htrim with
  | ok _ _ =>
    rw [run.outEq]
    exact h1

private theorem drop_owed_na_loop_keeps_now {s : ArrayLink} {addr : U128} {size k : Usize} {res}
    (h : fictionet_layer_link.discovery.Link.drop_owed_na_loop Mem s addr size k = ok res) :
    res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.now := by
  revert s k res h
  apply fictionet_layer_link.discovery.Link.drop_owed_na_loop.fixpoint_induct
    (motive := fun f => ∀ s k res, f s k = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.now)
  · exact Loop.answers_admissible2 _
  · intro f ih s k res h
    dsimp only at h
    split at h
    · iterate 3 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨drop, -, h⟩ := Library.bind_ok_inv h
      cases drop with
      | true =>
        obtain ⟨⟨_, s1⟩, hpop, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have hnow : s1.now = s.now :=
          same_now_eq (LinkEffect.pop_owed_keeps_parts Mem hpop .now (by decide))
        exact (ih s1 k res h).trans hnow
      | false =>
        obtain ⟨k1, -, h⟩ := Library.bind_ok_inv h
        exact ih s k1 res h
    · cases Library.ok_inj h; rfl

private theorem drop_owed_na_keeps_now {s s' : ArrayLink} {addr : U128}
    (h : fictionet_layer_link.discovery.Link.drop_owed_na Mem s addr = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.drop_owed_na at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨res, hloop, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact drop_owed_na_loop_keeps_now hloop

private theorem withdraw_own_keeps_now {s s' : ArrayLink} {addr : U128}
    (h : fictionet_layer_link.discovery.Link.withdraw_own Mem s addr = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.withdraw_own at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; rfl
  · iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    iterate 3 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h; rfl

private theorem new_own_keeps_now {s s' : ArrayLink} {now : U64} {addr : U128} {anyc : Bool}
    {own : fictionet_layer_link.nd.Own}
    (h : fictionet_layer_link.discovery.Link.new_own Mem s now addr anyc = ok (own, s')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.new_own at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨s1, hsch, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    exact same_now_eq (LinkEffect.schedule_keeps_parts Mem hsch .now (by decide))
  · cases (Library.ok_pair_inj h).2; rfl

theorem link_request_keeps_now {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (h : fictionet_layer_link.discovery.Link.request Mem s now req = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.request at h
  cases req with
  | Withdraw _ =>
    unfold fictionet_layer_link.discovery.Link.withdraw at h
    obtain ⟨s1, h1, h⟩ := Library.bind_ok_inv h
    exact (withdraw_own_keeps_now h).trans (drop_owed_na_keeps_now h1)
  | Install _ _ _ _ =>
    dsimp only at h
    split at h
    · cases Library.ok_inj h; rfl
    · unfold fictionet_layer_link.discovery.Link.install at h
      iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; rfl
      · iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
        have h1 : s1.now = s.now := by
          split at hs1
          · cases Library.ok_inj hs1; rfl
          · exact drop_owed_na_keeps_now hs1
        obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
        have h2 : s2.now = s.now := (withdraw_own_keeps_now hs2).trans h1
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · cases Library.ok_inj h; exact h2
        · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
          have h3 : s3.now = s.now := by
            split at hs3
            · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, -, hs3⟩ := Library.bind_ok_inv hs3
              simp only [Std.uncurry_apply_pair] at hs3
              iterate 3 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              have hsch := same_now_eq (LinkEffect.schedule_keeps_parts Mem hs3 .now (by decide))
              exact hsch.trans h2
            · cases Library.ok_inj hs3; exact h2
          obtain ⟨⟨_, s4⟩, hs4, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          have h4 : s4.now = s.now := (new_own_keeps_now hs4).trans h3
          iterate 3 (obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h)
          iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨⟨_, s5⟩, hs5, h⟩ := Library.bind_ok_inv h
            cases Library.ok_inj h
            exact (owe_up_work_le 0#u64 hs5).now.trans h4
          · cases Library.ok_inj h; exact h4

private theorem link_learn_keeps_now {s s' : ArrayLink} {addr : U32}
    {mac : Std.Array U8 6#usize} {now : U64} {ins : fictionet_layer_link.Insert}
    {ann : fictionet_layer_link.Announced} {b : Bool}
    (h : fictionet_layer_link.Link.learn Mem s addr mac now ins ann = ok (b, s')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.Link.learn at h
  obtain ⟨g, -, h⟩ := Library.bind_ok_inv h
  cases g with
  | true => cases (Library.ok_pair_inj h).2; rfl
  | false =>
    iterate 3 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨held, -, h⟩ := Library.bind_ok_inv h
    cases held with
    | true =>
      iterate 2 (obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h)
      iterate 3 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases (Library.ok_pair_inj h).2; rfl
      · obtain ⟨s1, hrem, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        have hfr := ((LinkEffect.remember_neighbour_effect Mem _ s' _).mp hrem).frame
        rw [hfr]
    | false =>
      obtain ⟨noIns, -, h⟩ := Library.bind_ok_inv h
      cases noIns with
      | true => cases (Library.ok_pair_inj h).2; rfl
      | false =>
        obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · cases (Library.ok_pair_inj h).2; rfl
        · iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨s1, hrem, h⟩ := Library.bind_ok_inv h
          cases (Library.ok_pair_inj h).2
          have hfr := ((LinkEffect.remember_neighbour_effect Mem _ s' _).mp hrem).frame
          rw [hfr]

private theorem link_arp_keeps_now {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (h : fictionet_layer_link.Link.arp Mem s now p = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.Link.arp at h
  obtain ⟨r, -, h⟩ := Library.bind_ok_inv h
  cases r with
  | Err _ => cases Library.ok_inj h; rfl
  | Ok _ =>
    iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · cases Library.ok_inj h; rfl
    · split at h
      · cases Library.ok_inj h; rfl
      · iterate 5 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · cases Library.ok_inj h; rfl
        · iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨g1, -, h⟩ := Library.bind_ok_inv h
          cases g1 with
          | true => cases Library.ok_inj h; rfl
          | false =>
            obtain ⟨g2, -, h⟩ := Library.bind_ok_inv h
            cases g2 with
            | true => cases Library.ok_inj h; rfl
            | false =>
              obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨merged, s1⟩, hl1, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              have h1 := link_learn_keeps_now hl1
              obtain ⟨ours, -, h⟩ := Library.bind_ok_inv h
              cases ours with
              | false => cases Library.ok_inj h; exact h1
              | true =>
                obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
                have h2 : s2.now = s.now := by
                  cases merged with
                  | true => cases Library.ok_inj hs2; exact h1
                  | false =>
                    obtain ⟨⟨_, s3⟩, hl2, hs2⟩ := Library.bind_ok_inv hs2
                    cases Library.ok_inj hs2
                    exact (link_learn_keeps_now hl2).trans h1
                obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
                split at h
                · obtain ⟨⟨_, s3⟩, howe, h⟩ := Library.bind_ok_inv h
                  cases Library.ok_inj h
                  exact (same_now_eq (LinkEffect.owe_keeps_parts Mem howe .now (by decide))).trans h2
                · cases Library.ok_inj h; exact h2

private theorem routers_changed_keeps_now {s s' : ArrayLink} {count : U64}
    (h : fictionet_layer_link.discovery.Link.routers_changed Mem s count = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.routers_changed at h
  iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨b, s1⟩, howe, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 : s1.now = s.now := (owe_up_work_le 0#u64 howe).now
    cases b <;> (cases Library.ok_inj h; exact h1)
  · cases Library.ok_inj h; rfl

private theorem router_lifetime_keeps_now {s s' : ArrayLink} {now : U64} {router : U128}
    {seconds : U16} (h : fictionet_layer_link.discovery.Link.router_lifetime Mem s now router seconds = ok s') :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      have hrc := routers_changed_keeps_now h
      exact hrc
    · cases Library.ok_inj h; rfl
  · iterate 5 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; rfl
      · iterate 4 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨s1, hrc, h⟩ := Library.bind_ok_inv h
        have h1 := routers_changed_keeps_now hrc
        exact (same_now_eq (LinkEffect.schedule_keeps_parts Mem h .now (by decide))).trans h1
    · iterate 2 (obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h)
      obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hs1
      exact same_now_eq (LinkEffect.schedule_keeps_parts Mem h .now (by decide))

private theorem router_advertised_keeps_now {s s' : ArrayLink} {now : U64}
    {env : fictionet_layer_link.ndwire.Envelope} {rd : fictionet_layer_link.ndwire.Read}
    (h : fictionet_layer_link.discovery.Link.router_advertised Mem s now env rd = ok s') :
    s'.now = s.now := by
  match (LinkEffect.router_advertised_effect Mem s now env rd s').mp h with
  | .other _ => rfl
  | .advertised (seconds := seconds) (s1 := s1) (s2 := s2) (s3 := s3) steps =>
    have h1 : s1.now = s.now := (apply6_work_le 0#u64 steps.apply6).now
    have h2 := router_lifetime_keeps_now steps.lifetime
    dsimp only at h2
    have h3 : s3.now = s2.now := by
      cases steps.report with
      | report _ howe => exact (owe_parameters_work_le 0#u64 howe).now
      | quiet _ => rfl
    have h4 : (LinkEffect.raSolicited seconds s3).now = s3.now := by
      unfold LinkEffect.raSolicited; split <;> rfl
    have h5 : s'.now = (LinkEffect.raSolicited seconds s3).now := by
      cases steps.deadlines with
      | refresh _ href _ =>
        unfold fictionet_layer_link.discovery.Link.refresh_deadlines at href
        iterate 3 obtain ⟨_, -, href⟩ := Library.bind_ok_inv href
        cases Library.ok_inj href; rfl
      | keep _ => rfl
    exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

private theorem found_duplicate_keeps_now {s s' : ArrayLink} {at_ : Usize}
    (h : fictionet_layer_link.discovery.Link.found_duplicate Mem s at_ = ok s') : s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.found_duplicate at h
  iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  iterate 4 (obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h)
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, s1⟩, hs1, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact (owe_up_work_le 0#u64 hs1).now

private theorem discovery_keeps_now {s s' : ArrayLink} {now : U64}
    {from_ : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (h : fictionet_layer_link.discovery.Link.discovery Mem s now from_ p = ok (b, s')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.discovery at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (Library.ok_pair_inj h).2; rfl
  · obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
    cases o with
    | none => cases (Library.ok_pair_inj h).2; rfl
    | some _ =>
      obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
      have h1 : s1.now = s.now := by
        split at hs1
        · exact (timers_work_le 0#u64 hs1).now
        · cases Library.ok_inj hs1; rfl
      iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases (Library.ok_pair_inj h).2; exact h1
      · iterate 4 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨o1, -, h⟩ := Library.bind_ok_inv h
        cases o1 with
        | none => cases (Library.ok_pair_inj h).2; exact h1
        | some rd =>
          obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
          have h2 : s2.now = s.now := by
            split at hs2
            · exact (expire_anycast_owed_work_le 0#u64 hs2).now.trans h1
            · cases Library.ok_inj hs2; exact h1
          cases hh : rd.header <;> rw [hh] at h
          · cases (Library.ok_pair_inj h).2; exact h2
          · obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact (router_advertised_keeps_now hs3).trans h2
          · obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            unfold fictionet_layer_link.discovery.Link.solicited at hs3
            obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
            split at hs3
            · cases Library.ok_inj hs3; exact h2
            · iterate 2 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, -, hs3⟩ := Library.bind_ok_inv hs3
              simp only [Std.uncurry_apply_pair] at hs3
              split at hs3
              · iterate 2 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                split at hs3
                · exact (found_duplicate_keeps_now hs3).trans h2
                · cases Library.ok_inj hs3; exact h2
              · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                split at hs3
                · obtain ⟨⟨admitted, s4⟩, hadm, hs3⟩ := Library.bind_ok_inv hs3
                  simp only [Std.uncurry_apply_pair] at hs3
                  have h4 : s4.now = s.now := by
                    cases (LinkEffect.admit_solicited_effect Mem s2 _ admitted s4).mp hadm with
                    | run _ pr _ =>
                      cases pr with
                      | pruned _ hpr => exact (prune_owed_work_le 0#u64 hpr).now.trans h2
                      | spare => exact h2
                  cases admitted with
                  | false => cases Library.ok_inj hs3; exact h4
                  | true =>
                    iterate 2 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                    obtain ⟨s5, hs5, hs3⟩ := Library.bind_ok_inv hs3
                    have h5 : s5.now = s.now := (apply6_work_le 0#u64 hs5).now.trans h4
                    obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                    obtain ⟨o2, -, hs3⟩ := Library.bind_ok_inv hs3
                    cases o2 with
                    | none => cases Library.ok_inj hs3; exact h5
                    | some _ =>
                      dsimp only at hs3
                      obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                      split at hs3 <;> (
                        obtain ⟨⟨_, s6⟩, howe, hs3⟩ := Library.bind_ok_inv hs3
                        cases Library.ok_inj hs3
                        exact (same_now_eq (LinkEffect.owe_nd_keeps_parts Mem howe .now (by decide))).trans h5)
                · cases Library.ok_inj hs3; exact h2
          · obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            unfold fictionet_layer_link.discovery.Link.advertised at hs3
            obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
            split at hs3
            · iterate 2 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, -, hs3⟩ := Library.bind_ok_inv hs3
              simp only [Std.uncurry_apply_pair] at hs3
              split at hs3
              · exact (found_duplicate_keeps_now hs3).trans h2
              · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                split at hs3
                · cases Library.ok_inj hs3; exact h2
                · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                  obtain ⟨⟨_, _⟩, -, hs3⟩ := Library.bind_ok_inv hs3
                  simp only [Std.uncurry_apply_pair] at hs3
                  obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
                  exact (apply6_work_le 0#u64 hs3).now.trans h2
            · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, -, hs3⟩ := Library.bind_ok_inv hs3
              simp only [Std.uncurry_apply_pair] at hs3
              obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
              exact (apply6_work_le 0#u64 hs3).now.trans h2
          · obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            unfold fictionet_layer_link.discovery.Link.redirected at hs3
            iterate 2 obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
            obtain ⟨s4, hs4, hs3⟩ := Library.bind_ok_inv hs3
            obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
            cases Library.ok_inj hs3
            exact (apply6_work_le 0#u64 hs4).now.trans h2

private theorem link_client_keeps_now {s s' : ArrayLink} {from_ : Std.Array U8 6#usize}
    {kind : U16} {cast : fictionet_interface_packets.LinkCast} {data : Slice U8} {a}
    (h : fictionet_layer_link.Link.client Mem s from_ kind cast data = ok (a, s')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.Link.client at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (Library.ok_pair_inj h).2; rfl
  · obtain ⟨o, -, h⟩ := Library.bind_ok_inv h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨s1, harp, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact LinkEffect.arp_frame_preserves (P := fun st => st.now = s.now) rfl
          (fun prev ht => (timers_work_le 0#u64 ht).now.trans prev)
          (fun prev hpr => (prune_owed_work_le 0#u64 hpr).now.trans prev)
          (fun prev ha => (link_arp_keeps_now ha).trans prev) harp
      · cases (Library.ok_pair_inj h).2; rfl
    | some _ =>
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · cases (Library.ok_pair_inj h).2; rfl
        · obtain ⟨⟨_, s1⟩, hdisc, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          split at h <;> (cases (Library.ok_pair_inj h).2; exact discovery_keeps_now hdisc)
      · cases (Library.ok_pair_inj h).2; rfl

theorem link_arrive_clock_le {s s' : ArrayLink} {now bound : U64}
    {wire : fictionet_interface_frames.Wire (Slice U8)} {a}
    (h : StackDriven.Prepare.linkTakes.arrive s now wire = ok (a, s'))
    (hcur : s.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    s'.now.val ≤ bound.val := by
  cases (LinkEffect.arrive_effect Mem s now wire (a, s')).mp h with
  | overLimitIp | ip => exact hcur
  | overLimitEth hct _ hadv _ =>
    exact link_advance_clock_le hadv hcur ((call_time_val_le hct).trans hnow)
  | fast4 hct _ hadv _ _ _ =>
    exact link_advance_clock_le hadv hcur ((call_time_val_le hct).trans hnow)
  | @short _ afterState _ hct _ hadv _ _ _ run =>
    have ha := link_advance_clock_le hadv hcur ((call_time_val_le hct).trans hnow)
    rcases LinkEffect.arrive_short_client_or_drop run with same | ⟨_, _, _, _, hcl⟩
    · have hst : s' = afterState := congrArg Prod.snd same
      rw [hst]; exact ha
    · rw [link_client_keeps_now hcl]; exact ha
  | eth hct _ hadv _ eth _ _ =>
    have ha := link_advance_clock_le hadv hcur ((call_time_val_le hct).trans hnow)
    cases eth with
    | decodeErr | tagged | otherUnicast | llc => exact ha
    | client _ _ _ _ _ _ _ hcl => rw [link_client_keeps_now hcl]; exact ha

theorem link_refused_keeps_now {s s' : ArrayLink} {now : U64}
    {why : fictionet_interface_packets.Taken}
    (h : StackDriven.Prepare.linkTakes.refused s now why = ok s') : s' = s := by
  have heq := LinkEffect.refused_eq Mem s now why
  exact (Library.ok_inj (heq.symm.trans h)).symm

theorem link_pull_clock_le {s s' : ArrayLink} {now bound : U64} {p}
    (h : StackDriven.Prepare.linkTakes.pull s now = ok (p, s'))
    (hcur : s.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    s'.now.val ≤ bound.val := by
  dsimp only [StackDriven.Prepare.linkTakes] at h
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · cases (Library.ok_pair_inj h).2; exact hcur
  · unfold fictionet_layer_link.Link.pull_owed at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have h1 := link_advance_clock_le hadv hcur hnow
    obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
    have h2 : s2.now = s1.now := by
      split at hs2
      · exact (timers_work_le 0#u64 hs2).now
      · cases Library.ok_inj hs2; rfl
    obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
    have h3 : s3.now = s2.now := by
      split at hs3
      · exact (fail_due_arp_work_le _ hs3).now
      · cases Library.ok_inj hs3; rfl
    split at h
    · cases (Library.ok_pair_inj h).2; rw [h3, h2]; exact h1
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨item, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨start, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨used, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, hretry, h⟩ := Library.bind_ok_inv h
      have h4 : s4.now = s3.now := by
        have hkept := LinkEffect.retryAfterPop_fields Mem (before := s3)
          (popped := { s3 with owed_up_start := start, owed_up_len := used }) rfl hretry
        rw [hkept]
      cases item with
      | Address _ | Parameters _ =>
        cases (Library.ok_pair_inj h).2; rw [h4, h3, h2]; exact h1
      | Unreachable _ | Unreachable4 _ =>
        iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2; rw [h4, h3, h2]; exact h1

end StackGlue.Poll
