import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Top.Deps.Now
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6

/-! # The ARP table across Neighbor Discovery: ArpKeptRx

Address changes, solicitations and the arrival of Neighbor Discovery messages (`discovery`) keep the ARP table. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

theorem withdraw_own_arp_unchanged {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw_own Mem s address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.withdraw_own at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem withdraw_arp_unchanged {s s' : ArrayLink} {address : U128}
    (h : discovery.Link.withdraw Mem s address = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.withdraw at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  exact (drop_owed_na_arp_unchanged hs1).trans (withdraw_own_arp_unchanged h)

theorem new_own_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool} {own : nd.Own}
    (h : discovery.Link.new_own Mem s now address anycast = ok (own, s')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.new_own at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact arp_of_eq (schedule_arp_unchanged hs1)
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

theorem install_arp_unchanged {s s' : ArrayLink} {now : U64} {address : U128}
    {anycast : Bool}
    (h : discovery.Link.install Mem s now address anycast = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.install at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : ArpCacheUnchanged s s1 := by
      split at hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
      · exact drop_owed_na_arp_unchanged hs1
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 := h1.trans (withdraw_own_arp_unchanged hs2)
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h2
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
      have h3 : ArpCacheUnchanged s2 s3 := by
        split at hs3
        · obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, _, -, hs3⟩ := bind_pair_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          obtain ⟨_, -, hs3⟩ := bind_ok_elim hs3
          exact arp_of_eq (schedule_arp_unchanged hs3)
        · rw [ok.injEq] at hs3; rw [← hs3]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
      have h4 := (h2.trans h3).trans (new_own_arp_unchanged hs4)
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, s5, hs5, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact h4.trans (arp_of_eq (owe_up_arp_unchanged hs5))
      · rw [ok.injEq] at h; rw [← h]; exact h4

theorem request_arp_unchanged {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request Mem s now req = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.request at h
  cases req with
  | Install addr anycast pref valid =>
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · exact install_arp_unchanged h
  | Withdraw addr =>
    dsimp only at h
    exact withdraw_arp_unchanged h

theorem emit_rs_arp_unchanged {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs Mem s now out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩

theorem emit_ns_arp_unchanged {s s' : ArrayLink} {now : U64} {place : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_ns Mem s now place out = ok (s', out')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, h⟩ := bind_triple_ok_elim h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, rfl⟩

theorem emit_dad_arp_unchanged {s s' : ArrayLink} {now : U64} {at_ : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_dad Mem s now at_ out = ok (s', out')) : ArpCacheUnchanged s s' := by
  obtain ⟨_, _, _, rest⟩ := LinkLayerNdWire.emit_dad_own_update h
  obtain ⟨_, _, _, rest⟩ := rest
  obtain ⟨_, frame⟩ := rest
  rw [← frame]
  exact ⟨rfl, rfl, rfl⟩

theorem write_nd_ready_arp_unchanged {s s' : ArrayLink} {now : U64} {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
    exact emit_dad_arp_unchanged hs1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
      exact emit_ns_arp_unchanged hs1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
        exact emit_rs_arp_unchanged hs1
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact ⟨rfl, rfl, rfl⟩

theorem router_lifetime_arp_unchanged {s s' : ArrayLink} {now : U64} {router : U128}
    {seconds : U16}
    (h : discovery.Link.router_lifetime Mem s now router seconds = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact arp_of_eq (schedule_arp_unchanged h)
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact arp_of_eq (schedule_arp_unchanged h)

theorem refresh_deadlines_arp_unchanged {s s' : ArrayLink}
    (h : discovery.Link.refresh_deadlines Mem s = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.refresh_deadlines at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem router_advertised_arp_unchanged {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (h : discovery.Link.router_advertised Mem s now env rd = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.router_advertised at h
  cases hh : rd.header <;> rw [hh] at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 := apply6_arp_unchanged hs1
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    have h2 : ArpCacheUnchanged s1 s2 := by
      split at hs2
      · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
        obtain ⟨_, s3, hs3, hs2⟩ := bind_pair_ok_elim hs2
        rw [ok.injEq] at hs2; rw [← hs2]
        exact arp_of_eq (owe_up_arp_unchanged hs3)
      · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
    have h3 := (h1.trans h2).trans (router_lifetime_arp_unchanged hs3)
    obtain ⟨s4, hs4, h⟩ := bind_ok_elim h
    have h4 : ArpCacheUnchanged s3 s4 := by
      split at hs4 <;> (rw [ok.injEq] at hs4; rw [← hs4]; exact ⟨rfl, rfl, rfl⟩)
    split at h
    · obtain ⟨s5, hs5, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq] at h; rw [← h]
      exact (h3.trans h4).trans (arp_eq_of (refresh_deadlines_arp_unchanged hs5))
    · rw [ok.injEq] at h; rw [← h]; exact h3.trans h4
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem found_duplicate_arp_unchanged {s s' : ArrayLink} {at_ : Usize}
    (h : discovery.Link.found_duplicate Mem s at_ = ok s') : ArpCacheUnchanged s s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact arp_of_eq (owe_up_arp_unchanged hs1)

theorem advertised_arp_unchanged {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.advertised Mem s now target flags tlla = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.advertised at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · exact found_duplicate_arp_unchanged h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        exact apply6_arp_unchanged h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    exact apply6_arp_unchanged h

theorem redirected_arp_unchanged {s s' : ArrayLink} {now : U64} {target destination : U128}
    {tlla : Option (Std.Array U8 6#usize)}
    (h : discovery.Link.redirected Mem s now target destination tlla = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.redirected at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact arp_eq_of (apply6_arp_unchanged hs1)

theorem admit_solicited_arp_unchanged {s s' : ArrayLink} {now : U64} {b : Bool}
    (h : discovery.Link.admit_solicited Mem s now = ok (b, s')) :
    ArpCacheUnchanged s s' := by
  cases (LinkEffect.admit_solicited_effect Mem s now b s').mp h with
  | run _ prune _ =>
    cases prune with
    | pruned _ run => exact prune_owed_arp_unchanged run
    | spare => exact ⟨rfl, rfl, rfl⟩

theorem solicited_arp_unchanged {s s' : ArrayLink} {now : U64} {env : ndwire.Envelope}
    {target : U128} {read : ndwire.Read}
    (h : discovery.Link.solicited Mem s now env target read = ok s') :
    ArpCacheUnchanged s s' := by
  unfold discovery.Link.solicited at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · exact arp_of_eq (found_duplicate_arp_unchanged h)
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨b2, s1, hs1, h⟩ := bind_pair_ok_elim h
        have h1 := admit_solicited_arp_unchanged hs1
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          rw [← h]; exact h1
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 := h1.trans (apply6_arp_unchanged hs2)
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨o1, -, h⟩ := bind_ok_elim h
          cases o1 with
          | none => rw [ok.injEq] at h; rw [← h]; exact h2
          | some _ =>
            dsimp only at h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact h2.trans (owe_nd_arp_unchanged hs4)
            · obtain ⟨_, s4, hs4, h⟩ := bind_pair_ok_elim h
              rw [ok.injEq] at h; rw [← h]
              exact h2.trans (owe_nd_arp_unchanged hs4)
      · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩

theorem discovery_arp_unchanged {s s' : ArrayLink} {now : U64} {from_ : Std.Array U8 6#usize}
    {p : Slice U8} {b : Bool}
    (h : discovery.Link.discovery Mem s now from_ p = ok (b, s')) : ArpCacheUnchanged s s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    | some env =>
      obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
      have h1 : ArpCacheUnchanged s s1 := by
        split at hs1
        · exact timers_arp_unchanged hs1
        · rw [ok.injEq] at hs1; rw [← hs1]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨_, -, h⟩ := bind_ok_elim h
        obtain ⟨o1, -, h⟩ := bind_ok_elim h
        cases o1 with
        | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1
        | some rd =>
          obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
          have h2 : ArpCacheUnchanged s1 s2 := by
            split at hs2
            · exact expire_anycast_owed_arp_unchanged hs2
            · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl, rfl⟩
          cases hh : rd.header <;> rw [hh] at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact h1.trans h2
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (router_advertised_arp_unchanged hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (solicited_arp_unchanged hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (advertised_arp_unchanged hs3)
          · obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact (h1.trans h2).trans (redirected_arp_unchanged hs3)

end LinkLayerArp
