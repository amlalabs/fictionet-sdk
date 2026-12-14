import LinkLayer.Effect.Discovery.ArpKeptRx
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.PullPop
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArpFrame
import LinkLayer.Top.Deps.Now
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6

/-! # The composite entry points keep what their steps keep

`wrap_resolved`, `wrap`, `call`, `want`, `prepare`, `emit`, `unsent`,
`pull` and `arrive` keep any property of the link that their steps keep
(`Keeper`): the steps that keep the ARP table, and the ones that write it
(`destination_for_send`, `resolve4`, `request_header`, `write_request`,
`fail_due_arp`, `arp`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

/-- What a property of the link needs to be kept by the composite entry
points: kept by every step that keeps the ARP table, and by each step that
writes it. -/
structure Keeper (P : ArrayLink → Prop) : Prop where
  unch : ∀ {a b : ArrayLink}, P a → ArpCacheUnchanged a b → P b
  dfs : ∀ {a b : ArrayLink} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)}, P a → Link.destination_for_send Mem a hop = ok (o, b) → P b
  resolve4 : ∀ {a b : ArrayLink} {now : U64} {address : U32}, P a →
    Link.resolve4 Mem a now address = ok b → P b
  requestHeader : ∀ {a b : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}, P a →
    Link.request_header Mem a = ok (o, b) → P b
  writeRequest : ∀ {a b : ArrayLink} {out out' : Slice U8}, P a →
    Link.write_request Mem a out = ok (b, out') → P b
  failDueArp : ∀ {a b : ArrayLink} {now : U64}, P a → Link.fail_due_arp Mem a now = ok b → P b
  arp : ∀ {a b : ArrayLink} {now : U64} {p : Slice U8}, P a → Link.arp Mem a now p = ok b → P b

theorem Keeper.upd {P : ArrayLink → Prop} (K : Keeper P) {s1 s2 s3 : ArrayLink}
    (coh : P s1) (step : P s2 → P s3)
    (heq : ArpCacheUnchanged s1 s2 := by exact ⟨rfl, rfl, rfl⟩) : P s3 :=
  step (K.unch coh heq)

private theorem wrapping6_arp_unchanged {s s' : ArrayLink} {now : U64} {hop : U128}
    {out : Slice U8} (h : Link.wrapping6 Mem s now hop out = ok s') : ArpCacheUnchanged s s' := by
  unfold Link.wrapping6 at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  exact (advance_arp_unchanged hs1).trans (sending6_arp_unchanged h)

theorem wrap_resolved_arp_unchanged {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved Mem s now req to_ out = ok (s', out')) : ArpCacheUnchanged s s' := by
  have mediumOnly (m : Medium) : ArpCacheUnchanged s { s with medium := m } := ⟨rfl, rfl, rfl⟩
  unfold Link.wrap_resolved at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, bind_ok, uncurry_apply_pair, ite_true] at h
    exact (Library.ok_pair_inj h).1 ▸ mediumOnly .Ip
  | Ethernet =>
    simp only [hm, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false] at h
    cases hop : req.next_hop with
    | V4 hop4 =>
      rw [hop] at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact (Library.ok_pair_inj h).1 ▸ mediumOnly .Ethernet
    | V6 hop6 =>
      rw [hop] at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨wrapped, wrap, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [← (Library.ok_pair_inj h).1]
      exact (mediumOnly .Ethernet).trans (wrapping6_arp_unchanged wrap)

theorem wrap_resolved_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8} (coh : P s)
    (h : Link.wrap_resolved Mem s now req to_ out = ok (s', out')) : P s' :=
  K.unch coh (wrap_resolved_arp_unchanged h)

theorem wrap_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8} (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now req out =
      ok (s', out')) : P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact K.unch coh ⟨rfl, rfl, rfl⟩
  · obtain ⟨o, s1, hs1, h⟩ := bind_pair_ok_elim h
    have coh1 : P s1 :=
      K.upd coh (fun c => K.dfs c hs1)
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh1
    | some _ => exact wrap_resolved_preserves K coh1 h

theorem call_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {c : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (coh : P s) (h : Link.call Mem s now c = ok (ans, s')) : P s' := by
  unfold Link.call at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := K.unch coh (advance_arp_unchanged hs1)
  cases c with
  | Address4 _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.unch coh1 (address4_arp_unchanged hs2)
  | Address _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.unch coh1 (request_arp_unchanged hs2)
  | Confirm _ =>
    obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact K.unch coh1 (confirm6_arp_unchanged hs2)
  | Report _ =>
    obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
  | Parameters =>
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1

theorem want_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now req = ok s') :
    P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact K.unch coh ⟨rfl, rfl, rfl⟩
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have coh1 := K.upd coh (fun c => K.unch c (advance_arp_unchanged hs1))
    cases hh : req.next_hop <;> rw [hh] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact K.resolve4 coh1 h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact K.unch coh1 (resolve6_arp_unchanged h)

theorem prepare_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (o, s')) : P s' := by
  have run := (LinkEffect.prepare_effect Mem s now o s').mp h
  have settled : ∀ {s1 s2 s3 : ArrayLink}, LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      P s3 := by
    intro s1 s2 s3 settle
    have coh1 := K.unch coh (advance_arp_unchanged settle.advance)
    have coh2 : P s2 := by
      cases settle.timers with
      | due _ run => exact K.unch coh1 (timers_arp_unchanged run)
      | early _ => exact coh1
    cases settle.prune with
    | owed _ run => exact K.unch coh2 (prune_owed_arp_unchanged run)
    | empty _ => exact coh2
  have arp : ∀ {at_ : U64} {t s'' : ArrayLink}
      {hd : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)},
      P t → LinkEffect.PrepareArp Mem at_ t hd s'' → P s'' := by
    intro at_ t s'' hd ct tail
    cases tail with
    | quiet _ => exact ct
    | request _ r => exact K.requestHeader ct r
  cases run with
  | owed settle => exact settled settle
  | nd settle => exact settled settle
  | held settle _ held =>
    cases held <;> first | exact settled settle | exact K.unch (settled settle) ⟨rfl, rfl, rfl⟩
  | due settle _ _ _ _ _ _ tail =>
    refine arp ?_ tail
    exact K.unch (settled settle) ⟨rfl, rfl, rfl⟩
  | idle settle _ _ _ tail => exact arp (settled settle) tail

theorem emit_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out =
      ok (s', out')) : P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := K.unch coh (advance_arp_unchanged hs1)
  split at h
  · obtain ⟨b, s2, h⟩ := bind_triple_ok_elim h
    obtain ⟨_, hs2, h⟩ := h
    have coh2 := K.unch coh1 (write_nd_ready_arp_unchanged hs2)
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2
    · exact K.writeRequest coh2 h
  · obtain ⟨owed, s2, hs2, h⟩ := bind_pair_ok_elim h
    have coh2 := K.unch coh1 (pop_owed_arp_unchanged hs2)
    cases owed with
    | Arp _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2
    | Nd _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact coh2

theorem drop_unsent_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    (coh : P s) (h : Link.drop_unsent Mem s now = ok s') : P s' := by
  unfold Link.drop_unsent at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      dsimp only at h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact emit_preserves K coh hs1
      · rw [ok.injEq] at h; rw [← h]; exact coh
    · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
      have coh1 := K.requestHeader coh hs1
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨s2, _, hs2, h⟩ := bind_pair_ok_elim h
          rw [ok.injEq] at h; rw [← h]
          exact emit_preserves K coh1 hs2
        · rw [ok.injEq] at h; rw [← h]; exact coh1
      · rw [ok.injEq] at h; rw [← h]; exact coh1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    dsimp only at h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq] at h; rw [← h]
      exact emit_preserves K coh hs1
    · rw [ok.injEq] at h; rw [← h]; exact coh

theorem unsent_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now why =
      ok s') : P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := K.unch coh (advance_arp_unchanged hs1)
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · exact K.unch coh1 (dad_refused_arp_unchanged h)
    · exact drop_unsent_preserves K coh1 h
  · exact drop_unsent_preserves K coh1 h

theorem pull_owed_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : P s) (h : Link.pull_owed Mem s now = ok (p, s')) : P s' := by
  unfold Link.pull_owed at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have coh1 := K.unch coh (advance_arp_unchanged hs1)
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have coh2 : P s2 := by
    split at hs2
    · exact K.unch coh1 (timers_arp_unchanged hs2)
    · rw [ok.injEq] at hs2; rw [← hs2]; exact coh1
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have coh3 : P s3 := by
    split at hs3
    · exact K.failDueArp coh2 hs3
    · rw [ok.injEq] at hs3; rw [← hs3]; exact coh2
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh3
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨item, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨start, -, h⟩ := bind_ok_elim h
    obtain ⟨used, -, h⟩ := bind_ok_elim h
    obtain ⟨s4, retry, h⟩ := bind_ok_elim h
    have kept := LinkEffect.retryAfterPop_fields Mem (before := s3)
      (popped := { s3 with owed_up_start := start, owed_up_len := used }) rfl retry
    have coh4 : P s4 := K.unch coh3 (by rw [kept]; exact ⟨rfl, rfl, rfl⟩)
    cases item with
    | Address _ | Parameters _ =>
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh4
    | Unreachable _ | Unreachable4 _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh4

theorem pull_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem s now = ok (p, s')) : P s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · exact pull_owed_preserves K coh h

theorem arp_frame_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {p : Slice U8}
    (coh : P s) (h : Link.arp_frame Mem s p = ok s') : P s' := by
  exact LinkEffect.arp_frame_preserves coh (fun c run => K.unch c (timers_arp_unchanged run))
    (fun c run => K.unch c (prune_owed_arp_unchanged run)) K.arp h

theorem client_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {from_ : Std.Array U8 6#usize}
    {kind : U16} {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : P s) (h : Link.client Mem s from_ kind cast data = ok (a, s')) :
    P s' := by
  unfold Link.client at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
  · obtain ⟨o, -, h⟩ := bind_ok_elim h
    cases o with
    | none =>
      dsimp only at h
      split at h
      · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact arp_frame_preserves K coh hs1
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
    | some _ =>
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh
        · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
          have coh1 := K.unch coh (discovery_arp_unchanged hs1)
          split at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh1)
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact coh

theorem arrive_preserves {P : ArrayLink → Prop} (K : Keeper P) {s s' : ArrayLink} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : P s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below = ok (a, s')) : P s' := by
  cases (LinkEffect.arrive_effect Mem s now below (a, s')).mp h with
  | overLimitIp => exact K.unch coh ⟨rfl, rfl, rfl⟩
  | ip => exact K.unch coh ⟨rfl, rfl, rfl⟩
  | overLimitEth _ _ advance _ =>
    exact K.upd coh (fun eth => K.unch eth (advance_arp_unchanged advance))
  | fast4 _ _ advance _ _ _ =>
    exact K.upd coh (fun eth => K.unch eth (advance_arp_unchanged advance))
  | @short _ afterState _ _ _ advance _ _ _ run =>
    have after := K.upd coh (fun eth => K.unch eth (advance_arp_unchanged advance))
    rcases LinkEffect.arrive_short_client_or_drop run with same | ⟨_, _, _, _, client⟩
    · have sameState : s' = afterState := congrArg Prod.snd same
      rw [sameState]
      exact after
    · exact client_preserves K after client
  | eth _ _ advance _ eth _ _ =>
    have after := K.upd coh (fun ethernet => K.unch ethernet (advance_arp_unchanged advance))
    cases eth with
    | decodeErr => exact after
    | tagged => exact after
    | otherUnicast => exact after
    | llc => exact after
    | client _ _ _ _ _ _ _ client => exact client_preserves K after client

end LinkLayerArp
