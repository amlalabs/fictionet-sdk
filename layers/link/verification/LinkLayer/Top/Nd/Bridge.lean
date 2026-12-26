import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.MeetsRfc
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Lemmas.WakeProgress.SettlePost
import LinkLayer.Lemmas.WakeProgress.HeldQuiet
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
    (s'.deferred = .At s'.now ∧ LinkLayerNdBridge.Settled s') ∨
      (LinkEffect.deferredAt s'.deferred s'.now = false ∧ s'.owed_len.val = 0 ∧
        RowsQuiet s') := by
  have ring {s1 s2 s3 : ArrayLink} (settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3) :
      ∃ q3, SettlePost c s1 s3 q3 ∧ ResolutionCapacity s3 := by
    obtain ⟨q3, post⟩ := settle_post inv settle
    refine ⟨q3, post, post.capacity ?_⟩
    obtain rfl := Library.ok_inj ((advance_spec s now).symm.trans settle.advance)
    exact cap.frame rfl rfl le_rfl
  have arp {s3 t : ArrayLink} {q3 : _root_.Link.Calls.State} (inv3 : StateInv c t q3) {clock : U64}
      (due : t = { s3 with due := t.due }) (tail : LinkEffect.PrepareArp Mem clock t none s') :
      s'.now = s3.now ∧ s'.nd = s3.nd ∧ s'.owed_len = s3.owed_len ∧ s'.deferred = s3.deferred := by
    cases tail with
    | quiet _ => rw [due]; exact ⟨rfl, rfl, rfl, rfl⟩
    | request _ request =>
      rw [(request_header_none_exact inv3 request).fields, due]
      exact ⟨rfl, rfl, rfl, rfl⟩
  cases (LinkEffect.prepare_effect Mem s now none s').mp hprep with
  | held settle held tail =>
    obtain ⟨_, post, -⟩ := ring settle
    rw [tail.with_due]
    exact .inl ⟨LinkEffect.deferredAt_true.mp held, post.settled.of_nd rfl rfl le_rfl⟩
  | @due _ _ _ _ len _ _ settle free owed _ idle none_ next tail =>
    obtain ⟨_, post, cap3⟩ := ring settle
    obtain ⟨_, next', bound, -⟩ := next_due_spec _ post.inv.own_len_le
    obtain rfl := Library.ok_inj (next.symm.trans next')
    obtain ⟨now3, nd3, owed3, deferred3⟩ := arp (post.inv.with_due bound) rfl tail
    obtain rfl : len = 0#usize := UScalar.eq_of_val_eq (by simpa using none_)
    refine .inr ⟨by rw [deferred3, now3]; exact free, by rw [owed3, owed]; rfl, ?_⟩
    exact (post.settled.rowsQuiet post.inv (fun _ => cap3.room_for_nd) (post.now_eq ▸ idle)).unread
      (by simp [quietParts, now3, nd3])
  | idle settle free owed early tail =>
    obtain ⟨_, post, -⟩ := ring settle
    obtain ⟨now3, nd3, owed3, deferred3⟩ := arp post.inv rfl tail
    refine .inr ⟨by rw [deferred3, now3]; exact free, by rw [owed3, owed]; rfl, ?_⟩
    exact (RowsQuiet.of_due post.inv (by rw [post.now_eq]; exact Nat.lt_of_not_ge early)).unread
      (by simp [quietParts, now3, nd3])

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
      fun _ => (prepare_preserves_resolution_capacity inv cap hprep).room_for_nd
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
noncomputable def topDeps (c : _root_.Link.Calls.Config) : LinkLayerTop.TopDeps c where
  rank := LinkLayerWakeProgress.wakeRank
  rank_advance_le := LinkLayerWakeProgress.wakeRank_advance_le
  rank_next_due_le := fun hown hd => LinkLayerWakeProgress.wakeRank_next_due_le hown hd
  rank_request_header_none_le := fun inv hreq =>
    LinkLayerWakeProgress.wakeRank_request_header_none_le inv hreq
  prepare_none_not_overdue := fun now inv cap inv' hprep late hclean =>
    ⟨hclean.1,
      LinkLayerWakeProgress.prepare_none_not_overdue inv cap inv' hprep late hclean.1 hclean.2.1,
      hclean.2.2⟩
  prepare_settled := fun inv settle => let ⟨_, post⟩ := LinkLayerWakeProgress.settle_post inv settle; post.settled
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
      LinkLayerWakeProgress.timers_rank_le inv htm⟩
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
