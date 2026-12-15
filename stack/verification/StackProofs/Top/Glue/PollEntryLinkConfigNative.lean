import StackProofs.Top.Glue.PollEntryLinkBroadcastNative
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Discovery.ArpKeptRx

/-! # Pure native Link `request6`, `pull`, and `applyLinkRoutesCall` laws (Lane 10-Native)

Builds on `PollEntryLinkBroadcastNative` to complete the pure native Link-layer
configuration laws at unchanged native clock (`s'.now = s.now`):
1. `link_request6_native_frame`: exact field frame, ARP-table invariance, FIFO
   pending-report preservation (unchanged or single tail append on `Install`),
   and unchanged-clock `Link.call (.Address rq)` correspondence.
2. `link_pull_preserves_head_report`: exact preservation of the front Link-to-IP
   answer `p` and remaining pending-report order across any operation keeping
   the report-pull fields (`medium`, `nd`, `owed_up*`, `upward_notices`, `now`, `due`)
   with no due timer.
3. `applyLinkRoutesCall_keeps_clock_and_reports`: uniform summary over all three
   constructors of `LinkRoutesCall`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

private theorem queue_up_ring_prefix {s s' : StackDriven.LinkState} {item : OwedUp}
    {limit : Usize} {added : Bool}
    (hs : s.owed_up_start.val < 32) (hlim : limit.val ≤ 32)
    (run : Link.queue_up StackEffect.Tx.linkMem s item limit = ok (added, s')) :
    linkPendingReports s' = linkPendingReports s ∨
    linkPendingReports s' = linkPendingReports s ++ [item] := by
  by_cases hlt : s.owed_up_len.val < limit.val
  · obtain ⟨s1, hpost⟩ := queue_up_spec s item limit hs hlim hlt
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpost.run.symm.trans run)
    exact Or.inr hpost.ring
  · unfold Link.queue_up at run
    have hnot : ¬ (s.owed_up_len < limit) := hlt
    simp only [hnot, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl⟩ := run
    exact Or.inl rfl

private theorem drop_owed_na_keeps_owed_up {a b : StackDriven.LinkState} {addr : U128}
    (run : discovery.Link.drop_owed_na StackEffect.Tx.linkMem a addr = ok b) :
    b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧
    b.owed_up_len = a.owed_up_len ∧ b.upward_notices = a.upward_notices := by
  unfold discovery.Link.drop_owed_na at run
  obtain ⟨sl, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨t, hloop, run⟩ := Library.bind_ok_inv run
  have hb : b = unpackLoop0 t := by
    cases t; exact (Result.ok_injective run).symm
  rw [hb]
  clear hb run
  revert hloop
  refine discovery.Link.drop_owed_na_loop.fixpoint_induct StackEffect.Tx.linkMem addr (Slice.len sl)
    (motive := fun f => ∀ cur k t, f cur k = ok t →
      (unpackLoop0 t).owed_up = cur.owed_up ∧
      (unpackLoop0 t).owed_up_start = cur.owed_up_start ∧
      (unpackLoop0 t).owed_up_len = cur.owed_up_len ∧
      (unpackLoop0 t).upward_notices = cur.upward_notices)
    (Loop.answers_admissible2 fun (cur : StackDriven.LinkState) _ t =>
      (unpackLoop0 t).owed_up = cur.owed_up ∧
      (unpackLoop0 t).owed_up_start = cur.owed_up_start ∧
      (unpackLoop0 t).owed_up_len = cur.owed_up_len ∧
      (unpackLoop0 t).upward_notices = cur.upward_notices)
    ?_ a 0#usize t
  intro rec ih cur k t h
  dsimp only at h
  by_cases hlt : k < cur.owed_len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨dropIt, _, h⟩ := Library.bind_ok_inv h
    cases dropIt with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, cur1⟩, hpop, h⟩ := Library.bind_ok_inv h
      have hk := pop_owed_keeps_parts StackEffect.Tx.linkMem hpop
      obtain ⟨r1, r2, r3, r4⟩ := ih cur1 k t h
      exact ⟨r1.trans (hk .owedUp (by decide)), r2.trans (hk .owedUpStart (by decide)),
        r3.trans (hk .owedUpLen (by decide)), r4.trans (hk .upwardNotices (by decide))⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k1, _, h⟩ := Library.bind_ok_inv h
      exact ih cur k1 t h
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem withdraw_own_keeps_owed_up {a b : StackDriven.LinkState} {addr : U128}
    (run : discovery.Link.withdraw_own StackEffect.Tx.linkMem a addr = ok b) :
    b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧
    b.owed_up_len = a.owed_up_len ∧ b.upward_notices = a.upward_notices := by
  unfold discovery.Link.withdraw_own at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem schedule_keeps_owed_up {a b : StackDriven.LinkState} {at' : U64}
    (run : Link.schedule StackEffect.Tx.linkMem a at' = ok b) :
    b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧
    b.owed_up_len = a.owed_up_len ∧ b.upward_notices = a.upward_notices := by
  have hk := schedule_keeps_parts StackEffect.Tx.linkMem run
  exact ⟨hk .owedUp (by decide), hk .owedUpStart (by decide),
    hk .owedUpLen (by decide), hk .upwardNotices (by decide)⟩

private theorem new_own_keeps_owed_up {a b : StackDriven.LinkState}
    {t : U64} {addr : U128} {anyc : Bool} {own : nd.Own}
    (run : discovery.Link.new_own StackEffect.Tx.linkMem a t addr anyc = ok (own, b)) :
    b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧
    b.owed_up_len = a.owed_up_len ∧ b.upward_notices = a.upward_notices := by
  unfold discovery.Link.new_own at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨a1, hsch, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    simpa using schedule_keeps_owed_up hsch
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj run); exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact native field frame and pending-report FIFO preservation for
`discovery.Link.request`: leaves `now`, IPv4 addresses, broadcasts, ARP cache,
and `arp_due` unchanged, preserves all pre-existing pending reports in FIFO
order (appending at most one notice on `Install`, none on `Withdraw`), and
matches `Link.call (.Address rq)` at `now = s.now`. -/
theorem link_request6_native_frame
    {s s' : StackDriven.LinkState} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (hs : s.owed_up_start.val < 32) (hcap : s.upward_notices.val ≤ 32)
    (run : discovery.Link.request StackEffect.Tx.linkMem s now rq = ok s') :
    LinkRequest6Keeps s s' ∧
    s'.neighbours = s.neighbours ∧ s'.neighbours_used = s.neighbours_used ∧
    s'.neighbour_hint = s.neighbour_hint ∧ s'.upward_notices = s.upward_notices ∧
    (linkPendingReports s' = linkPendingReports s ∨
      ∃ item, linkPendingReports s' = linkPendingReports s ++ [item]) ∧
    (now = s.now → Link.call StackEffect.Tx.linkMem s s.now (.Address rq) = ok (.Done, s')) := by
  have hk := request6_keeps run
  have harp := LinkLayerArp.request_arp_unchanged run
  have hcall : now = s.now → Link.call StackEffect.Tx.linkMem s s.now (.Address rq) = ok (.Done, s') := by
    intro hEq; subst hEq
    unfold Link.call
    rw [link_advance_self_eq s, Std.bind_ok]
    dsimp only
    rw [run, Std.bind_ok]
  have hrep : s'.upward_notices = s.upward_notices ∧
      (linkPendingReports s' = linkPendingReports s ∨
        ∃ item, linkPendingReports s' = linkPendingReports s ++ [item]) := by
    unfold discovery.Link.request at run
    cases rq with
    | Withdraw addr =>
      unfold discovery.Link.withdraw at run
      obtain ⟨s1, hd, run⟩ := Library.bind_ok_inv run
      obtain ⟨a1, a2, a3, a4⟩ := drop_owed_na_keeps_owed_up hd
      obtain ⟨b1, b2, b3, b4⟩ := withdraw_own_keeps_owed_up run
      exact ⟨b4.trans a4, Or.inl (by simp [linkPendingReports, b1.trans a1, b2.trans a2, b3.trans a3])⟩
    | Install addr anycast pref valid =>
      dsimp only at run
      split at run
      · cases Library.ok_inj run; exact ⟨rfl, Or.inl rfl⟩
      · unfold discovery.Link.install at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Library.ok_inj run; exact ⟨rfl, Or.inl rfl⟩
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨keepNa, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨s1, hs1, run⟩ := Library.bind_ok_inv run
          have h1 : s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧
              s1.owed_up_len = s.owed_up_len ∧ s1.upward_notices = s.upward_notices := by
            cases keepNa with
            | true => simp only [↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs1; exact drop_owed_na_keeps_owed_up hs1
          obtain ⟨s2, hs2, run⟩ := Library.bind_ok_inv run
          have h2 := withdraw_own_keeps_owed_up hs2
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · cases Library.ok_inj run
            exact ⟨h2.2.2.2.trans h1.2.2.2,
              Or.inl (by simp [linkPendingReports, h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1])⟩
          · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨s3, hs3, run⟩ := Library.bind_ok_inv run
            have h3 : s3.owed_up = s2.owed_up ∧ s3.owed_up_start = s2.owed_up_start ∧
                s3.owed_up_len = s2.owed_up_len ∧ s3.upward_notices = s2.upward_notices := by
              split at hs3
              · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
                obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3
                obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
                obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
                obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
                simpa using schedule_keeps_owed_up hs3
              · cases Library.ok_inj hs3; exact ⟨rfl, rfl, rfl, rfl⟩
            obtain ⟨⟨own, s4⟩, hs4, run⟩ := Library.bind_ok_inv run
            have h4 := new_own_keeps_owed_up hs4
            obtain ⟨⟨_, assignedNow⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            have hPre : s4.owed_up = s.owed_up ∧ s4.owed_up_start = s.owed_up_start ∧
                s4.owed_up_len = s.owed_up_len ∧ s4.upward_notices = s.upward_notices :=
              ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
               h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.2.1)),
               h4.2.2.1.trans (h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1)),
               h4.2.2.2.trans (h3.2.2.2.trans (h2.2.2.2.trans h1.2.2.2))⟩
            cases assignedNow with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
              subst run
              exact ⟨hPre.2.2.2, Or.inl (by simp [linkPendingReports, hPre.1, hPre.2.1, hPre.2.2.1])⟩
            | true =>
              simp only [↓reduceIte] at run
              obtain ⟨⟨added, s5⟩, howe, run⟩ := Library.bind_ok_inv run
              cases Library.ok_inj run
              unfold Link.owe_up at howe
              have hku := queue_up_keeps_parts StackEffect.Tx.linkMem howe
              have hRing := queue_up_ring_prefix (by change s4.owed_up_start.val < 32; rw [hPre.2.1]; exact hs)
                (by change s4.upward_notices.val ≤ 32; rw [hPre.2.2.2]; exact hcap) howe
              have hRepEq : linkPendingReports s4 = linkPendingReports s := by
                simp [linkPendingReports, hPre.1, hPre.2.1, hPre.2.2.1]
              have hUp5 : s'.upward_notices = s4.upward_notices := hku .upwardNotices (by decide)
              have hUpEq : s'.upward_notices = s.upward_notices := hUp5.trans hPre.2.2.2
              refine ⟨hUpEq, ?_⟩
              rcases hRing with hSame | hApp
              · exact Or.inl (by simpa [linkPendingReports, hPre.1, hPre.2.1, hPre.2.2.1] using hSame)
              · exact Or.inr ⟨_, by simpa [linkPendingReports, hPre.1, hPre.2.1, hPre.2.2.1] using hApp⟩
  exact ⟨hk, harp.1, harp.2.1, harp.2.2, hrep.1, hrep.2, hcall⟩

private theorem owe_parameters_same_reports
    {a a' b : StackDriven.LinkState}
    (hNd : a'.nd = a.nd) (hOu : a'.owed_up = a.owed_up)
    (hOs : a'.owed_up_start = a.owed_up_start) (hOl : a'.owed_up_len = a.owed_up_len)
    (hUn : a'.upward_notices = a.upward_notices)
    (h : discovery.Link.owe_parameters StackEffect.Tx.linkMem a = ok b) :
    ∃ b', discovery.Link.owe_parameters StackEffect.Tx.linkMem a' = ok b' ∧
      b'.owed_up = b.owed_up ∧ b'.owed_up_start = b.owed_up_start ∧ b'.owed_up_len = b.owed_up_len := by
  unfold discovery.Link.owe_parameters at h ⊢
  obtain ⟨pr, hpr, h⟩ := Library.bind_ok_inv h
  have hpr' : discovery.Link.parameters StackEffect.Tx.linkMem a' = ok pr := by
    unfold discovery.Link.parameters at hpr ⊢; rw [hNd]; exact hpr
  rw [hpr', Std.bind_ok]
  obtain ⟨⟨b0, t5⟩, hq, h⟩ := Library.bind_ok_inv h
  have hqSame : ∃ t5', Link.owe_up StackEffect.Tx.linkMem a' (.Parameters pr) = ok (b0, t5') ∧
      t5'.owed_up = t5.owed_up ∧ t5'.owed_up_start = t5.owed_up_start ∧ t5'.owed_up_len = t5.owed_up_len := by
    unfold Link.owe_up Link.queue_up at hq ⊢
    rw [hOl, hUn]
    by_cases hlt : a.owed_up_len < a.upward_notices
    · simp only [hlt, ↓reduceIte] at hq ⊢
      obtain ⟨cap2, hcap2, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨i4, hi4, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨i5, hi5, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨⟨pl, bk⟩, hpl, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨pl1, hpl1, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨len1, hlen1, hq⟩ := Library.bind_ok_inv hq
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hq
      have hcap2' : Link.up_capacity StackEffect.Tx.linkMem a' = ok cap2 := by
        unfold Link.up_capacity at hcap2 ⊢; rw [hOu]; exact hcap2
      have hpl' :
          Array.Insts.CoreConvertAsMutSlice.as_mut a'.owed_up =
          ok (pl, bk) := by rw [hOu]; exact hpl
      rw [hcap2', Std.bind_ok, hOs, hi4, Std.bind_ok, hi5, Std.bind_ok, hpl', Std.bind_ok,
          Std.uncurry_apply_pair, hpl1, Std.bind_ok, hlen1, Std.bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · simp only [hlt, ↓reduceIte] at hq ⊢
      obtain ⟨hb0, ht5⟩ := Library.ok_pair_inj hq
      subst hb0; subst ht5
      exact ⟨a', rfl, hOu, hOs, hOl⟩
  obtain ⟨t5', hq', ho1, ho2, ho3⟩ := hqSame
  rw [hq', Std.bind_ok, Std.uncurry_apply_pair]
  simp only [Std.uncurry_apply_pair] at h
  cases b0 with
  | true =>
    simp only [↓reduceIte, ok.injEq] at h ⊢
    subst h; exact ⟨_, rfl, ho1, ho2, ho3⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢
    subst h; exact ⟨_, rfl, ho1, ho2, ho3⟩

private def pullItemBody (item : OwedUp) (t4 : StackDriven.LinkState) :
    Result (layer.Pulled (fictionet_interface_packets.ToIp (Slice U8)) × StackDriven.LinkState) :=
  match item with
  | OwedUp.Address report =>
    ok (layer.Pulled.Up (fictionet_interface_packets.ToIp.Address report), t4)
  | OwedUp.Parameters params =>
    ok (layer.Pulled.Up (fictionet_interface_packets.ToIp.Parameters params), t4)
  | OwedUp.Unreachable hop resolution => do
    let a ← lift (core.num.U128.to_be_bytes hop)
    let s1 ← core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
    ok (layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable
      { next_hop := addresses.Address.V6 a, resolution := resolution, packet := s1 }), t4)
  | OwedUp.Unreachable4 hop => do
    let a ← lift (core.num.U32.to_be_bytes hop)
    let s1 ← core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
    ok (layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable
      { next_hop := addresses.Address.V4 a, resolution := 0#u64, packet := s1 }), t4)

private theorem finish_pull_item
    {t4 t4' t : StackDriven.LinkState} {item : OwedUp}
    {p : layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hmatch : pullItemBody item t4 = ok (p, t))
    (ho1 : t4'.owed_up = t4.owed_up) (ho2 : t4'.owed_up_start = t4.owed_up_start)
    (ho3 : t4'.owed_up_len = t4.owed_up_len) :
    pullItemBody item t4' = ok (p, t4') ∧
      linkPendingReports t4' = linkPendingReports t := by
  unfold pullItemBody at hmatch ⊢
  cases item with
  | Address r =>
    dsimp only at hmatch ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmatch
    exact ⟨rfl, by simp [linkPendingReports, ho1, ho2, ho3]⟩
  | Parameters pr =>
    dsimp only at hmatch ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmatch
    exact ⟨rfl, by simp [linkPendingReports, ho1, ho2, ho3]⟩
  | Unreachable hop res =>
    dsimp only at hmatch ⊢
    obtain ⟨a, ha, hmatch⟩ := Library.bind_ok_inv hmatch
    obtain ⟨s1, hs1, hmatch⟩ := Library.bind_ok_inv hmatch
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmatch
    rw [ha, Std.bind_ok, hs1, Std.bind_ok]
    exact ⟨rfl, by simp [linkPendingReports, ho1, ho2, ho3]⟩
  | Unreachable4 hop =>
    dsimp only at hmatch ⊢
    obtain ⟨a, ha, hmatch⟩ := Library.bind_ok_inv hmatch
    obtain ⟨s1, hs1, hmatch⟩ := Library.bind_ok_inv hmatch
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmatch
    rw [ha, Std.bind_ok, hs1, Std.bind_ok]
    exact ⟨rfl, by simp [linkPendingReports, ho1, ho2, ho3]⟩

/-- Whenever `s` and `s'` share the report-pull fields (`medium`, `nd`,
`owed_up`, `owed_up_start`, `owed_up_len`, `upward_notices`, `now`, `due`) and
no timer is due (`s.now < s.due`, `s.now < s.arp_due`, `s'.now < s'.arp_due`),
a pending report pull (`s.owed_up_len > 0`) returns the exact same Link-to-IP
answer `p` and identical remaining pending report order. -/
theorem link_pull_preserves_head_report
    {s s' t : StackDriven.LinkState} {p : layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hMed : s'.medium = s.medium) (hNd : s'.nd = s.nd)
    (hOu : s'.owed_up = s.owed_up) (hOs : s'.owed_up_start = s.owed_up_start)
    (hOl : s'.owed_up_len = s.owed_up_len) (hUn : s'.upward_notices = s.upward_notices)
    (hNow : s'.now = s.now) (hDue : s'.due = s.due)
    (hPos : s.owed_up_len ≠ 0#usize)
    (hNoDue : ¬ (s.now ≥ s.due)) (hNoArp : ¬ (s.now ≥ s.arp_due)) (hNoArp' : ¬ (s'.now ≥ s'.arp_due))
    (hpull : StackDriven.Prepare.linkTakes.pull s s.now = ok (p, t)) :
    ∃ t', StackDriven.Prepare.linkTakes.pull s' s'.now = ok (p, t') ∧
      linkPendingReports t' = linkPendingReports t := by
  have hAdv1 := link_advance_self_eq s
  have hAdv2 := link_advance_self_eq s'
  have hPos' : s'.owed_up_len ≠ 0#usize := by rw [hOl]; exact hPos
  have hNoDue' : ¬ (s'.now ≥ s'.due) := by rw [hNow, hDue]; exact hNoDue
  dsimp only [StackDriven.Prepare.linkTakes,
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple] at hpull ⊢
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull ⊢
  simp only [hPos, hPos', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpull ⊢
  unfold Link.pull_owed at hpull ⊢
  rw [hAdv1, Std.bind_ok, ite_eq_right hNoDue, Std.bind_ok, ite_eq_right hNoArp, Std.bind_ok,
      ite_eq_right hPos] at hpull
  rw [hAdv2, Std.bind_ok, ite_eq_right hNoDue', Std.bind_ok, ite_eq_right hNoArp', Std.bind_ok,
      ite_eq_right hPos']
  have hCapEq : Link.up_capacity StackEffect.Tx.linkMem s' = Link.up_capacity StackEffect.Tx.linkMem s := by
    unfold Link.up_capacity; rw [hOu]
  obtain ⟨sl, hsl, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨item, hitem, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨cap, hcap, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨i1, hi1, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨i2, hi2, hpull⟩ := Library.bind_ok_inv hpull
  have hsl' : StackEffect.Tx.linkMem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref s'.owed_up = ok sl := by
    rw [hOu]; exact hsl
  rw [hsl', Std.bind_ok, hOs, hitem, Std.bind_ok, hCapEq, hcap, Std.bind_ok, hi1, Std.bind_ok, hOl, hi2, Std.bind_ok]
  obtain ⟨t4, ht4, hmatch⟩ := Library.bind_ok_inv hpull
  rw [hUn]
  by_cases hEqCap : s.owed_up_len = s.upward_notices
  · simp only [hEqCap, ↓reduceIte] at ht4 ⊢
    rw [hMed]
    cases hm : s.medium with
    | Ip =>
      simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht4 ⊢
      subst ht4
      let t4' : StackDriven.LinkState :=
        { s' with medium := Medium.Ip, owed_up_start := i1, owed_up_len := i2, upward_notices := s.upward_notices }
      exact ⟨t4', finish_pull_item (t4' := t4') hmatch hOu rfl rfl⟩
    | Ethernet =>
      simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at ht4 ⊢
      rw [hNd]
      obtain ⟨i3, hi3, ht4⟩ := Library.bind_ok_inv ht4
      rw [hi3, Std.bind_ok]
      cases hrt : (i3 != s.nd.router_told) with
      | true =>
        rw [hrt] at ht4
        simp only [↓reduceIte] at ht4 ⊢
        let a : StackDriven.LinkState :=
          { s with medium := Medium.Ethernet, owed_up_start := i1, owed_up_len := i2 }
        let a' : StackDriven.LinkState :=
          { s' with medium := Medium.Ethernet, nd := s.nd, owed_up_start := i1, owed_up_len := i2, upward_notices := s.upward_notices }
        obtain ⟨t4', ht4', ho1, ho2, ho3⟩ := owe_parameters_same_reports (a := a) (a' := a') rfl hOu rfl rfl rfl ht4
        rw [ht4', Std.bind_ok]
        exact ⟨t4', finish_pull_item (t4' := t4') hmatch ho1 ho2 ho3⟩
      | false =>
        rw [hrt] at ht4
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht4 ⊢
        subst ht4
        rw [Std.bind_ok]
        let t4' : StackDriven.LinkState :=
          { s' with medium := Medium.Ethernet, nd := s.nd, owed_up_start := i1, owed_up_len := i2, upward_notices := s.upward_notices }
        exact ⟨t4', finish_pull_item (t4' := t4') hmatch hOu rfl rfl⟩
  · simp only [hEqCap, ↓reduceIte, ok.injEq] at ht4 ⊢
    subst ht4
    rw [Std.bind_ok]
    let t4' : StackDriven.LinkState :=
      { s' with owed_up_start := i1, owed_up_len := i2, upward_notices := s.upward_notices }
    exact ⟨t4', finish_pull_item (t4' := t4') hmatch hOu rfl rfl⟩

/-- Uniform native summary over all three constructors of `LinkRoutesCall`:
keeps the Link clock `now` unchanged and preserves pending Link-to-IP report
FIFO order (identical on `address4` and `setIpv4Broadcasts`, tail-append-only
on `request6`). -/
theorem applyLinkRoutesCall_keeps_clock_and_reports
    {s s' : StackDriven.LinkState} {lc : LinkRoutesCall}
    (hs : s.owed_up_start.val < 32) (hcap : s.upward_notices.val ≤ 32)
    (run : applyLinkRoutesCall s lc = ok s') :
    s'.now = s.now ∧
    (linkPendingReports s' = linkPendingReports s ∨
      ∃ item, linkPendingReports s' = linkPendingReports s ++ [item]) := by
  cases lc with
  | address4 rq =>
    obtain ⟨_, hnow, _, hrep, _⟩ := link_address4_native_frame run
    exact ⟨hnow, Or.inl hrep⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨_, hnow, hrep⟩ := link_set_ipv4_broadcasts_keeps_parts run
    exact ⟨hnow, Or.inl hrep⟩
  | request6 now rq =>
    obtain ⟨hk, _, _, _, _, hrep, _⟩ := link_request6_native_frame hs hcap run
    exact ⟨hk.1.2.1, hrep⟩

#print axioms link_request6_native_frame
#print axioms link_pull_preserves_head_report
#print axioms applyLinkRoutesCall_keeps_clock_and_reports

end StackGlue.Poll
