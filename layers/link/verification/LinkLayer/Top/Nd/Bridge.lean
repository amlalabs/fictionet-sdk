import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.MeetsRfc
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Nd.PrepareQuiet
import LinkLayer.Lemmas.WakeProgress.HeldQuiet
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.WakeProgress.WakeStep
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Step.Nd.Bridge.Ops.RequestTop
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Top
import LinkLayer.Step.Nd.Bridge.Arrive
import RfcFormLinkReading

/-! # The link layer's top theorem, unconditional

`LinkLayerTop` proves `MeetsRfc` for `Link<Arrays>` from a `TopDeps` bundle.
This module builds that bundle for every configuration from the proved
modules (`LinkLayerWakeProgress` for the wake rank and progress,
`LinkLayerNdBridgeOps` for request, confirm6, timers, prune_owed and
resolve6, `LinkLayerNdBridgeArrive` for `arrive`), and states the top theorem
with no `TopDeps` hypothesis: `link_meets_rfc`.

`LinkLayerNdBridge.CleanAt` (in `LinkLayerNdBridgeBase`) has the same body as
`LinkLayerTop.CleanAt`; the two unfold to the same term. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace LinkLayerWakeProgress

open LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

/-- What `prepare` leaves when it answers none: a deferral at the link's time, with the timers that have
no frame quiet; or no frame owed, and no row's deadline reached. -/
theorem prepare_none_cases {c c' : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink} {q' : _root_.Link.Calls.State}
    (inv : StateInv c s q) (cap : ResolutionCapacity s) (inv' : StateInv c' s' q')
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s')) :
    (s'.deferred = .At s'.now ∧ SettledQuiet s') ∨
      (LinkEffect.deferredAt s'.deferred s'.now = false ∧ s'.owed_len.val = 0 ∧
        RowsQuiet s') := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  have run := (LinkEffect.prepare_effect Mem s now none s').mp hprep
  -- Step 1: `timers` on `s1`
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hs2_lt, hs2_quiet, inv2, capacity2, s3, q3, hs3_exec, hs3_now, hs3_up, hs3_quiet, inv3⟩ :=
    prepare_prefix_quiet inv cap now
  replace hs3_now : s3.now = s1.now := hs3_now
  replace hs2_now : s2.now = s1.now := hs2_now
  -- Step 3: `s3.owed_len = 0`
  have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := hs2_exec, prune := hs3_exec }
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · -- The layer below deferred a frame at the link's time, so `prepare`
    -- answered none with frames still owed: each is moved to the next time.
    obtain ⟨-, held⟩ := run.held_of settle hheld
    have hfields : s'.nd = s3.nd ∧ s'.now = s3.now ∧ s'.deferred = s3.deferred := by
      rcases held.eq_or_due with rfl | ⟨_, _, -, -, -, -, -, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hnd', hnow', hdf'⟩ := hfields
    have hat : s'.deferred = .At s'.now := by
      rw [hdf', hnow']
      cases hd3 : s3.deferred with
      | Never => rw [hd3] at hheld; cases hheld
      | At u =>
        rw [hd3] at hheld
        simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hheld
        rw [hheld]
    obtain ⟨qo, qc, qr⟩ := hs3_quiet
    refine .inl ⟨hat, ?_, ?_, ?_⟩
    · intro i hi o ho hst
      rw [hnd'] at hi ho ⊢; rw [hnow']
      exact qo i hi o ho hst
    · intro n hn hnz live
      rw [hnd'] at hn ⊢; rw [hnow']
      obtain ⟨c2, c3, -⟩ := qc n hn hnz live
      exact ⟨c2, c3⟩
    · intro r hr hnz
      rw [hnd'] at hr; rw [hnow']
      exact qr r hr hnz
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  by_cases hreq_len : s3.owed_len = 0#usize
  · -- The ARP scan keeps the ND state and the already classified replies.
    have hfin : s' = { s3 with
        neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len,
        due := s'.due, arp_due := s'.arp_due } ∧
        (s3.now.val < s3.due.val → s'.due = s3.due) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize) := by
      have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
          t = { s3 with due := t.due } →
          LinkEffect.PrepareArp Mem s1.now t none s' →
          s' = { s3 with
            neighbours := s'.neighbours, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len,
            due := t.due, arp_due := s'.arp_due } := by
        intro t invt ht tail
        cases tail with
        | quiet _ => rw [ht]
        | request _ hrequest =>
          have h1 := (request_header_none_exact invt hrequest).fields
          rw [h1, ht]
      by_cases hge3 : s1.now >= s3.due
      · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        have hlen_ok := nd_ready_len_post.len_run
        by_cases hpos_l : len > 0#usize
        · cases (run.nd_of settle hdef hreq_len hge3 hlen_ok hpos_l).1
        · have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
          have inv3d : StateInv c { s3 with due := d } q3 := inv3.with_due hdb_d
          have hs'_d := hreq_branch { s3 with due := d } inv3d rfl
            (run.due_of settle hdef hreq_len hge3 hlen_ok hpos_l hd)
          have hdue_eq : s'.due = d := by rw [hs'_d]
          exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d,
            fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
            fun _ => hlen0 ▸ hlen_ok⟩
      · have hs'_d := hreq_branch s3 inv3 rfl (run.idle_of settle hdef hreq_len hge3)
        have hdue_eq : s'.due = s3.due := by rw [hs'_d]
        exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d, fun _ => hdue_eq,
          fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
    obtain ⟨hs'_eq3, hs'_due_lt, hndl0⟩ := hfin
    have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
    have hs'_nd : s'.nd = s3.nd := by rw [hs'_eq3]
    have hs'_ow : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len := by
      rw [hs'_eq3]; exact ⟨rfl, rfl, rfl⟩
    have howed' : s'.owed_len.val = 0 := by rw [hs'_ow.2.2, hreq_len]; rfl
    refine .inr ⟨by rw [hs'_now, ← hs3_now, show s'.deferred = s3.deferred by rw [hs'_eq3]]; exact hdef, howed', ?_⟩
    by_cases hlt_d : s3.now.val < s3.due.val
    · have hlt_d' : s'.now.val < s'.due.val := by rw [hs'_due_lt hlt_d, hs'_now, ← hs3_now]; exact hlt_d
      exact RowsQuiet.of_due inv' hlt_d'
    · have hge_d : s3.due.val ≤ s3.now.val := by omega
      have hnd0 := hndl0 hge_d
      obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hdad := nd_ready_len_post.dad_run
      have hns := nd_ready_len_post.ns_run
      have hsrc := nd_ready_len_post.assigned
      have hrs := nd_ready_len_post.rs_run
      have hlen_ok := nd_ready_len_post.len_run
      have hiff0 := nd_ready_len_post.len_zero_iff
      rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
      obtain ⟨hdad_eq, hns_eq, -⟩ := hiff0.mp rfl
      obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s1.now inv3.own_len_le
      have hdad' := ready_dad_post.run
      have hdad_prev := ready_dad_post.before
      rw [hdad, ok.injEq] at hdad'; subst hdad'
      obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s1.now inv3.own_len_le
      have hsrc' := ready_ns_post.assigned
      have hns' := ready_ns_post.run
      have hns_none := ready_ns_post.none
      rw [hns, ok.injEq] at hns'; subst hns'
      rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
      obtain ⟨qo, qc, qr⟩ := hs3_quiet
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi o ho hst
        rw [hs'_nd] at hi ho ⊢; rw [hs'_now]
        have hdad_not := hdad_prev i (by omega) o ho
        have htr1 : s3.nd.dad_transmits.val = 1 := by rw [inv3.dad_one]; rfl
        have hsent_le : o.dad.sent.val ≤ 1 := (inv3.own_dad_inv i hi o ho hst).sent_le
        by_cases h0 : o.dad.sent.val = 0
        · right
          refine ⟨h0, ?_⟩
          have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s3.nd.retrans_ms s1.now o :=
            fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
          unfold LinkLayerNdWire.dadRefusedPassed at hnp
          push Not at hnp
          obtain ⟨t, ht, hlt⟩ := hnp
          have hn : s3.now.val = s1.now.val := by rw [hs3_now]
          simp only [ownRetryAt, ht]; omega
        · left
          have hs1 : o.dad.sent.val = 1 := by omega
          rcases qo i hi o ho hst with h0' | hlt
          · exact absurd h0' h0
          · exact ⟨hs1, by rw [← hs3_now]; exact hlt⟩
      · intro n hn hnz live
        rw [hs'_nd] at hn ⊢; rw [hs'_now, ← hs3_now]
        obtain ⟨c2, c3, -⟩ := qc n hn hnz live
        exact ⟨c2, c3⟩
      · intro n hn hnz hwn
        rw [hs'_nd] at hn ⊢; rw [hs'_now]
        obtain ⟨-, -, c4⟩ := qc n hn hnz (live_of_want inv3 hn hnz hwn)
        rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
        · rw [hsrc, ok.injEq] at hasrc; subst hasrc
          rcases hns_none hns_eq with h0 | hnone_ns
          · exact absurd h0 hasrc_ne
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
            unfold LinkLayerNdWire.nsReadyPred at hnotp
            cases hwm : (s3.nd.cache.val[j]'hj).ns_spaced_from with
            | Never => exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
            | At t =>
              by_contra hle_t
              exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
        · rw [← hs3_now]
          cases hwm : n.ns_spaced_from with
          | Never => rw [hwm] at hlt_ns; simp [whenReady] at hlt_ns
          | At t => rw [hwm] at hlt_ns; simp only [whenReady] at hlt_ns; omega
      · intro r hr hnz
        rw [hs'_nd] at hr; rw [hs'_now, ← hs3_now]
        exact qr r hr hnz
  · -- `s3.owed_len ≠ 0`: `prepare` returns `some _`, contradicting `none`!
    exfalso
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
        (by simp [Slice.length, Array.val_to_slice]; exact inv3.owed_start_lt))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    cases (run.owed_of settle hdef hreq_len (mem_owed_ref s3.owed) ho holen).1

/-- When `prepare Mem s now = ok (none, s')`, `q'.nd` is not overdue at `s'.now.val + 1`. -/
theorem prepare_none_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink} {q' : _root_.Link.Calls.State}
    (inv : StateInv c s q) (cap : ResolutionCapacity s) (inv' : StateInv c s' q')
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (late : NsLate s' q')
    (hnm : q'.nd.missedDeadline = false)
    (hno : ¬ q'.nd.Overdue c s'.now.val) :
    ¬ q'.nd.Overdue c (s'.now.val + 1) := by
  rcases prepare_none_cases inv cap inv' hprep with ⟨held, quiet⟩ | ⟨-, empty, rows⟩
  · have deferred : (q'.nd.deferrals s'.now.val).isSome := by
      rw [inv'.deferrals_rel s'.now.val (by omega), inv'.deferred_last _ held]
      simp [LinkEffect.whenAt]
    exact not_overdue_next_of_held inv' late deferred quiet
  · obtain ⟨live, hperm, hlive⟩ := clean_owedNa_of_not_overdue inv' hnm hno
    exact fun overdue => (passed_of_overdue overdue).elim (timers_ahead_of_raw_quiet inv' rows) (no_answer_of_empty hperm hlive empty _)

end LinkLayerWakeProgress

namespace LinkLayerNdBridge

/-! The `#rfc_acceptance`-clean macros of `LinkLayerTop` (local there), so the
statements below name only translation and spec constants. -/

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

/-- Every `TopDeps` field, from the proved modules. -/
def topDeps (c : _root_.Link.Calls.Config) : LinkLayerTop.TopDeps c where
  rank := LinkLayerWakeProgress.wakeRank
  rank_advance_le := LinkLayerWakeProgress.wakeRank_advance_le
  rank_next_due_le := fun hown hd => LinkLayerWakeProgress.wakeRank_next_due_le hown hd
  rank_request_header_none_le := fun inv hreq =>
    LinkLayerWakeProgress.wakeRank_request_header_none_le inv hreq
  prepare_none_not_overdue := fun now inv cap inv' hprep late hclean =>
    ⟨hclean.1,
      LinkLayerWakeProgress.prepare_none_not_overdue inv cap inv' hprep late hclean.1 hclean.2.1,
      hclean.2.2⟩
  prepare_ns_ready := fun inv cap settle => LinkLayerWakeProgress.prepare_ns_ready inv cap settle
  prepare_settled := fun inv cap settle => LinkLayerWakeProgress.prepare_settled inv cap settle
  wake_step_progress := fun now s' _ w inv hsol hprep hpull hwake hw_ne hhalf => by
    obtain ⟨⟨_, inv'⟩, clock, -⟩ := LinkNoHangs.prepare_none_read inv hsol hprep
    have up := LinkLayerNdCore.owed_up_zero_of_pull_nothing inv' (by rw [clock, LinkEffect.advancedNow_val]; omega) hpull
    exact LinkLayerWakeProgress.wake_step_progress now s' w inv hsol hprep up hwake hw_ne hhalf
  request_spec := fun inv rq => request_top_spec inv rq
  confirm6_spec := fun inv cf => confirm6_top_spec inv cf
  timers_spec := fun {s q} inv hdue => by
    obtain ⟨s', es, q', timers_top_post⟩ :=
      timers_top_spec inv hdue
    have htm := timers_top_post.run
    have h1 := timers_top_post.runs
    have h2 := timers_top_post.below_nil
    have h3 := timers_top_post.above_nil
    have h4 := timers_top_post.up_nil
    have h5 := timers_top_post.down_nil
    have h6 := timers_top_post.time_ok
    have h7 := timers_top_post.inv
    have h8 := timers_top_post.clean
    have h9 := timers_top_post.now_eq
    have h10 := timers_top_post.addresses_len_eq
    have h11 := timers_top_post.neighbours_eq
    have h13 := timers_top_post.keep_ms_eq
    have h14 := timers_top_post.arp_due_eq
    have h15 := timers_top_post.owed_up_len_le
    exact ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h14, h15,
      LinkLayerWakeProgress.timers_rank_le inv hdue htm⟩
  prune_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', prune_owed_top_post⟩ := prune_owed_top_spec inv
    have hpr := prune_owed_top_post.run
    have h1 := prune_owed_top_post.runs
    have h2 := prune_owed_top_post.below_nil
    have h3 := prune_owed_top_post.above_nil
    have h4 := prune_owed_top_post.up_nil
    have h5 := prune_owed_top_post.down_nil
    have h6 := prune_owed_top_post.time_ok
    have h7 := prune_owed_top_post.inv
    have h8 := prune_owed_top_post.clean
    have h9 := prune_owed_top_post.now_eq
    have h10 := prune_owed_top_post.addresses_len_eq
    have h11 := prune_owed_top_post.neighbours_eq
    have h13 := prune_owed_top_post.keep_ms_eq
    have h14 := prune_owed_top_post.arp_due_eq
    have h15 := prune_owed_top_post.owed_up_len_le
    have hpost := prune_owed_top_post.owed_post
    exact ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h14, h15,
      LinkLayerWakeProgress.prune_owed_rank_le inv hpr, hpost⟩
  resolve6_spec := fun inv addr => resolve6_top_spec inv addr
  arrive_dispatch_spec := fun inv now below fits => arrive_dispatch_top_spec inv now below fits

/-- The link layer meets its RFC specification (`Link.Calls.rfc`) from
`Link.new`, for every medium (`Medium.Ethernet` and `Medium.Ip`) and every
configuration that `Link.new` constructs. -/
theorem link_meets_rfc
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              (memInst!).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) :=
  LinkLayerTop.link_meets_rfc_of_deps config arenas medium address sources deviceMtu s₀ start (fun _ => topDeps _)

/-- `link_meets_rfc`, naming the relation the constructor established: a
`TopRel`, a `DisabledV6EthRel` or a `BareIpRel` (`LinkLayerTop.link_rel_of_deps`), with no receive limit.
A join that reads Link's resolution (`LinkLayerTop.link_rel_resolving`) needs
that shape. -/
theorem link_meets_rfc_shaped
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              (memInst!).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      ((∃ c, Rel = Unlimited (LinkLayerTop.TopRel c)) ∨ (∃ c, Rel = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
        (∃ c, Rel = Unlimited (LinkLayerBareIp.BareIpRel c))) :=
  LinkLayerTop.link_rel_of_deps config arenas medium address sources deviceMtu s₀ start (fun _ => topDeps _)

/-- Bounded finite progress through the exhausted DAD nonce path: when the
separate DAD entropy stream `s.nd.nonces` is exhausted,
1. `new_own` succeeds in one bounded step with absent nonce (`0`) and leaves
   `nonces` unchanged,
2. `emit_dad` on an absent-nonce tentative entry succeeds on a 78-octet buffer
   with empty option list `[]`, preserving `StateInv`, and
3. once sent (`sent = 1`), `dad_done` reaches `.Unique` after `retrans_ms` while
   any unspecified-source NS conservatively yields `.Duplicate`. -/
theorem exhausted_dad_source_progress
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hexh : ¬ LinkEffect.Nd.CanDraw s.nd.nonces)
    (address : U128) :
    (∃ own s1,
      discovery.Link.new_own Mem s s.now address false = ok (own, s1) ∧
      own.state = .Tentative ∧
      own.nonce = 0#u64 ∧
      s1.nd.nonces = s.nd.nonces) ∧
    (∀ (idx : Usize) (out : Slice U8), idx.val < s.nd.own_len.val →
        ∀ (o : nd.Own), s.nd.own.val[idx.val]? = some o →
        o.state = .Tentative → o.dad.sent.val < s.nd.dad_transmits.val →
        LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o →
        o.nonce = 0#u64 → out.val.length = 78 →
      ∃ s' out' ip icmp r q',
        discovery.Link.emit_dad Mem s s.now idx out = ok (s', out') ∧
        out'.val.length = 78 ∧
        _root_.Link.Calls.Step c q
          (.dadNs s.now.val (ip6Of o.address) [] ip icmp r (out'.val.map _root_.Link.ofWire)) q' ∧
        StateInv c s' q') ∧
    (∀ (retrans last now : U64) (d : nd.Dad),
      d.sent = 1#u32 → last.val + retrans.val ≤ now.val →
      nd.dad_done 1#u32 retrans last now d = ok .Unique) ∧
    (∀ (peerNonce : U64) (d : nd.Dad),
      nd.dad_on_ns 0#u128 peerNonce 0#u64 d = ok .Duplicate) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨own, s1, hnew, hspec⟩ :=
      LinkLayerNdCore.new_own_spec s inv.medium inv.nonces address false
    have hnd : _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val false = true := by
      rw [inv.dad_one]; decide
    simp only [hnd, ↓reduceIte] at hspec
    obtain ⟨dl, nonce, nonces', -, hrun, hown, hs1⟩ := hspec
    obtain ⟨h0, hnc⟩ := hrun.exhausted hexh
    exact ⟨own, s1, hnew, by rw [hown], by rw [hown, h0], by rw [hs1, hnc]⟩
  · intro idx out hidx o ho hst hsent href hzero hlen
    obtain ⟨s', out', opts, ip, icmp, r, q', post⟩ :=
      LinkLayerNdWire.emit_dad_spec inv idx out hidx o ho hst hsent href (by simpa [hzero] using hlen)
    have hopts : opts = [] := by
      obtain ⟨_, _, hstep⟩ := LinkStep.dadNs_iff.mp post.step
      have he := hstep.enhanced_opts inv.enhancedDad_c
      have hdn := (inv.own_nonce_inv idx.val hidx o ho hst).2
      rw [hzero] at hdn; simp only [↓reduceIte] at hdn
      rw [hdn] at he; exact he
    subst hopts
    exact ⟨s', out', ip, icmp, r, q', post.run, by simpa [hzero] using post.out_len, post.step, post.inv⟩
  · intro retrans last now d hsent hle
    obtain ⟨v, hv, ready⟩ := LinkNdHostRfc.dad_done_once retrans last now d
    have hs1 : d.sent.val = 1 := by rw [hsent]; rfl
    rwa [ready.mpr ⟨hs1, hle⟩] at hv
  · intro peerNonce d
    obtain ⟨v, hv, hrfc⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.dad_on_ns_rfc 0#u128 peerNonce 0#u64 d)
    have hsrc : _root_.Link.Nd.ip6At (List.map _root_.Link.ofWire (Wire.beBytes 16 (0#u128).val)) 0 =
        _root_.Link.Nd.unspecified := by
      rw [show (0#u128).val = 0 from rfl]; decide
    unfold _root_.Link.Nd.Host.dadOnNsNonce at hrfc
    simp only [hsrc, ne_eq, not_true_eq_false, ↓reduceIte] at hrfc
    by_cases absent : peerNonce = 0#u64 <;> simp only [absent, ↓reduceIte] at hrfc <;>
      cases v <;> simp at hrfc <;> exact hv

end LinkLayerNdBridge
