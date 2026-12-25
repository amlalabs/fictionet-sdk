import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import IpLayer.Top.Join.RoomMade

/-! Unaged native owed-queue settling (`settle_owed_native_unaged`) across all
native MTU values (`68..65535`) on `IpNativeEvolvedInv`. -/


open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Owes

variable {R MB : Usize}

/-! ## Section 1: Unaged native `Host.settle_owed` across `68..65535` -/

/-- Result of settling the owed queue on `IpNativeEvolvedInv` without an `aged`
side condition, preserving all legacy IPv4 and static-route IPv6 owed frames
behind any dropped oversized IPv6 prefix. -/
structure NativeSettleOwedUnagedPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)  where
  ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
  clock : U64
  state : Whole.State
  drops : List StackBoundary.Frame
  run : Host.settle_owed (ipMem R MB) s.host now =
    ok { s.host with icmp := ring, now := clock }
  owedEq : q.owed = drops ++ state.owed
  stateEq : state = { q with owed := state.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) state
  ring_eq : ∃ (entries active : Slice Pmtu6)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
    (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
    icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2
      (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, ring)
  none_dropped : drops = [] → clock = s.host.now ∧ ring = s.host.icmp
  now_eq : drops ≠ [] → clock.val = max (min now.val (U64.max - 1)) s.host.now.val
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
    { s with host := { s.host with icmp := ring, now := clock } } state

private theorem native_front_fitting_loop_unaged
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (t : Nat) (active : Slice Pmtu6) (nowArg expiryArg : U64) :
    ∀ (fs : List StackBoundary.Frame) (s : StackDriven.IpState R MB) (q : Whole.State),
      q.owed = fs → IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) →
      ∃ (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)))
        (ring : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
          (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
          (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
          (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
        (q' : Whole.State) (drops : List StackBoundary.Frame),
        icmp.Icmp.front_fitting_loop (ipMem R MB) s.host.icmp active
          s.host.payload_max.2 nowArg expiryArg =
          ok (o, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len) ∧
        q.owed = drops ++ q'.owed ∧ q' = { q with owed := q'.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig t)) q' ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } q' ∧
        ring.len.val + drops.length = s.host.icmp.len.val ∧
        (drops = [] → ring = s.host.icmp) := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv _
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.frames_len; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    exact ⟨none, s.host.icmp, q, [], by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte],
      rfl, rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
  | cons f rest ih =>
    intro s q hq hinv reads
    have howes : Owes (ipMem R MB) s.host.icmp (f :: rest) := hq ▸ hinv.owed
    have hpos : s.host.icmp.len > 0#usize := by
      have := howes.frames_len; simp only [List.length_cons] at this
      show 0 < s.host.icmp.len.val; omega
    have hfmem : f ∈ q.owed := by rw [hq]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedWire f hfmem).1
    obtain ⟨first, hfirst, hfw⟩ := first_bytes_spec (ipMem R MB) s.host.icmp f rest howes
    have hfl : first.length = f.bytes.length := by rw [← hfw, wire_length]
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    obtain ⟨o, hfront, _, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed
    cases ofix with
    | none =>
      exact ⟨o, s.host.icmp, q, [], by
        rw [icmp.Icmp.front_fitting_loop]; simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront],
        rfl, rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
    | some f6 =>
      obtain ⟨h40, hv6, _, _, _, _, hdst⟩ := hfix
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true := by
        simp only [decide_eq_true_eq]; exact ⟨h40, hv6⟩
      obtain ⟨r, hr', hrv⟩ := reads f6.destination (source6 f.bytes) (trafficClass6 f.bytes)
      have hkey : (⟨true, source6 f.bytes, natBytes 16 f6.destination.val, trafficClass6 f.bytes⟩ : PathKey) =
          Whole.key6 f.bytes := by
        show _ = (⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩ : PathKey)
        rw [IpLayerV6.destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hrv
      have frameWithin : f.bytes.length ≤ 65535 := hflen.trans hinv.cfgOk.mtu_le
      have hr_le : r.val ≤ s.host.payload_max.2.val := by
        obtain ⟨r', hr'', v⟩ := path_payload6_spec active s.host.payload_max.2 f6.destination nowArg expiryArg
        rw [hr', Result.ok.injEq] at hr''; rw [hr'', v]; split_ifs <;> omega
      have hlink := hinv.pmax.payload6
      have hcast : (UScalar.cast .Usize r : Usize).val = r.val := U32.cast_Usize_val_eq r
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize) (by
        rw [hcast, show (40#usize : Usize).val = 40 from rfl]
        have bounded : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
        change 65575 ≤ Usize.max at bounded; omega))
      have hi3_val : i3.val = r.val + 40 := by rw [hi3v, hcast]; rfl
      have hbody : icmp.Icmp.front_fitting_loop (ipMem R MB) s.host.icmp active
            s.host.payload_max.2 nowArg expiryArg =
          (if Slice.len first <= i3 then do
             let o1 ← icmp.Icmp.front (ipMem R MB) s.host.icmp
             ok (o1, s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count, s.host.icmp.size,
               s.host.icmp.start, s.host.icmp.len)
           else do
             let self1 ← icmp.Icmp.pop (ipMem R MB) s.host.icmp
             icmp.Icmp.front_fitting_loop (ipMem R MB) self1 active
               s.host.payload_max.2 nowArg expiryArg) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hr', lift, hi3, decide_eq_true_eq]
      have hfits_iff : Slice.len first <= i3 ↔ f.bytes.length ≤ r.val + 40 := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor <;> (intro h; first | (have : (Slice.len first).val ≤ i3.val := h; omega) | (show (Slice.len first).val ≤ i3.val; omega))
      by_cases hfit : Slice.len first <= i3
      · exact ⟨o, s.host.icmp, q, [], by rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok],
          rfl, rfl, .nil rfl, hinv, by simp, fun _ => rfl⟩
      · have hgt : min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        obtain ⟨q_icmp, hpopPost⟩ := pop_spec (ipMem R MB) s.host.icmp f rest howes
        let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          StepOutTooBigFacts.step (rest := rest) { owed_head := hq, is_ipv6 := his6, too_big := hgt, state_eq := rfl }
        have hinv1 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q1 := {
          hinv with
          pmax := hinv.pmax.frame rfl rfl rfl
          routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
          owed := hpopPost.owes
          icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hpopPost.count_eq]; exact hinv.icmpCountHalf
          icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hpopPost.size_eq]; exact hinv.icmpSizeMtu
          icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hpopPost.size_eq]; exact hinv.icmpSizeMax
          owedWire := fun x hx => hinv.owedWire x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
          ringFrozen := by show q1.ring = q_icmp.count.val; rw [hpopPost.count_eq]; exact hinv.ringFrozen }
        obtain ⟨o', ring', q', drops', hloop, howed', hst', hruns', hinv', hlen', _⟩ := ih s1 q1 rfl hinv1 reads
        have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
          have h1 := hpopPost.owes.frames_len; have h2 := howes.frames_len
          simp only [List.length_cons] at h2; omega
        exact ⟨o', ring', q', f :: drops',
          by rw [hbody]; simp only [hfit, ↓reduceIte, hpopPost.run, bind_ok]; exact hloop,
          by rw [hq, List.cons_append, ← howed'], by rw [hst'], runs_cons hstep hruns', hinv',
          by dsimp only [s1] at hlen'; simp only [List.length_cons]; omega, fun h => nomatch h⟩

/-- Unaged native `Host.settle_owed` across the full `68..65535` device MTU
range directly on `IpNativeEvolvedInv`. -/
theorem settle_owed_native_unaged
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) (t : Nat) :
    Nonempty (NativeSettleOwedUnagedPost c e4 e6 r4 r6 g4 g6 s q now t) := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨active, read, _, _⟩ := IpLayerPmtu.owed_cache6_spec (ipMem R MB) s.host entries view
  let nowArg := core.cmp.impls.OrdU64.max now s.host.now
  let expiryArg := s.host.config.path_mtu_expiry_ms.2
  have reads : ∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
      path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
      min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40 := by
    intro d src tos
    have bound : q.aged < 2 ^ UScalarTy.U64.numBits := Nat.lt_of_le_of_lt hinv.agedLe s.host.now.hBounds
    let early : U64 := U64.ofNatCore q.aged bound
    have early_val : early.val = q.aged := U64.ofNatCore_val_eq bound
    obtain ⟨r1, h1, v1⟩ := hinv.owed_limit_at entries view active read early (fun _ => early_val.symm) d src tos
    obtain ⟨r2, h2, _⟩ := IpLayerPmtu.path_payload6_spec active s.host.payload_max.2 d nowArg expiryArg
    have hle : early.val ≤ nowArg.val := by
      rw [early_val]; change q.aged ≤ (core.cmp.impls.OrdU64.max now s.host.now).val
      rw [core.cmp.impls.OrdU64.max_val]; exact Nat.le_trans hinv.agedLe (Nat.le_max_right _ _)
    have mono := IpLayerPmtu.path_payload6_mono active s.host.payload_max.2 d hle h1 h2
    exact ⟨r2, h2, by omega⟩
  obtain ⟨o, i', q', drops, hloop, howed, hst, hruns, hinv', hlen, hsame⟩ :=
    native_front_fitting_loop_unaged (R := R) (MB := MB) t active nowArg expiryArg q.owed s q rfl hinv reads
  have hff : icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2 (nowArg, expiryArg) = ok (o, i') := by
    unfold icmp.Icmp.front_fitting; simp only [Std.uncurry_apply_pair]; rw [hloop, bind_ok]; rfl
  have hring : ∃ (entries active : Slice Pmtu6)
      (o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))),
      (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := IpLayerPmtu.owedCount s.host } = ok active ∧
      icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2
        (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, i') :=
    ⟨entries, active, o, view.read, read, hff⟩
  have hbody : Host.settle_owed (ipMem R MB) s.host now =
      (if i'.len != s.host.icmp.len then do
         let (_, self1) ← Host.tick (ipMem R MB) { s.host with icmp := i' } now
         ok self1
       else ok { s.host with icmp := i' }) := by
    rcases cap : s.host.path_mtu_entries with ⟨count4, count6⟩
    rcases sizes : s.host.payload_max with ⟨v4, v6⟩
    rcases exp : s.host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    have hexp : expiryArg = exp6 := by simp [expiryArg, exp]
    simp only [sizes, hexp] at hff
    have read' := read
    have hentries : s.host.pmtu6.to_slice = entries := Result.ok_injective view.read
    cases learned : s.host.has_pmtu6 <;>
      simp only [learned, Bool.false_eq_true, ↓reduceIte, cap, Slice.index_SliceIndexRangeToUsizeSliceInst] at read' <;>
      simp [Host.settle_owed, cap, sizes, exp, learned, hentries, read', lift,
        show core.cmp.impls.OrdU64.max now s.host.now = nowArg from rfl, hff]
  by_cases hd : drops = []
  · have hlenEq : i'.len = s.host.icmp.len := congrArg icmp.Icmp.len (hsame hd)
    exact ⟨⟨i', s.host.now, q', drops, by rw [hbody, hlenEq]; simp, howed, hst, hruns, hring,
      fun _ => ⟨rfl, hsame hd⟩, fun h => absurd hd h, hinv'⟩⟩
  · have hne : (i'.len != s.host.icmp.len) = true := by
      have hl : drops.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
      simp only [bne_iff_ne, ne_eq]; intro he; rw [he] at hlen; omega
    obtain ⟨eff, h1, htickPost⟩ := host_tick_val (ipMem R MB) { s.host with icmp := i' } now
    have hh1 := htickPost.host_eq; subst hh1
    have heff' : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [htickPost.eff_val]; exact Nat.max_comm _ _
    have hge : s.host.now.val ≤ eff.val := by rw [heff']; exact Nat.le_max_right _ _
    exact ⟨⟨i', eff, q', drops, by rw [hbody, hne]; simp only [↓reduceIte]; rw [htickPost.run, bind_ok]; rfl,
      howed, hst, hruns, hring, fun h => absurd h hd, fun _ => heff',
      hinv'.with_now hge (by have := hinv.nowBelowMax; omega)⟩⟩


/-- On a link of fewer than 1280 octets no message owed is longer than its path allows: a path estimate
is never below the link's size there (RFC 8201 4), and nothing owed is longer than the link. -/
theorem owed_fits_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (small : c.mtu.val < 1280) :
    ∀ f ∈ q.owed, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = false := by
  intro f owed
  have long := (inv.owedWire f owed).1
  have fits := inv.paths.fitsCurrentLink6 (q := q) (k := Whole.key6 f.bytes) rfl (n := c.mtu.val) (by omega)
    inv.pmax.mtu6_floor inv.pmax.mtu6_le
  unfold outgrown
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not (p := _ < _)]
  exact Or.inr (by omega)

/-- So settling the messages owed changes nothing in the host there, at any time. -/
theorem settle_owed_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (small : c.mtu.val < 1280) (now : U64) :
    Host.settle_owed (ipMem R MB) s.host now = ok s.host := by
  obtain ⟨post⟩ := settle_owed_native_unaged inv now now.val
  have none_ : post.drops = [] := List.eq_nil_iff_forall_not_mem.mpr fun f gone => by
    have fits := owed_fits_of_lt_1280 inv small f (post.owedEq ▸ List.mem_append_left _ gone)
    exact absurd ((outTooBig_runs post.runs post.drops rfl).2.1 f gone) (by rw [fits]; decide)
  obtain ⟨clock, ring⟩ := post.none_dropped none_
  rw [post.run, clock, ring]

end NativeArrivalLowMtuV6Owes

end StackGlue.Poll
