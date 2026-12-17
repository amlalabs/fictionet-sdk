import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollEntryIpConfiguredOwed

/-! Native IP invariant helpers, `Host.settle_owed`, head-fit witness, and `Ip.wake`
over the full `68..65535` device MTU range (`IpNativeEvolvedInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareOwed

variable {R MB : Usize}

private def nativeV6Cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- Lift any `NativeConfigOk c` to a `ConfigOk` witness at MTU `1280` while keeping
every address, prefix, multicast group, hop limit, loopback, and timeout field equal. -/
theorem NativeConfigOk.toConfigOkWithMtu1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (h : NativeConfigOk c e4 e6 g4 g6) :
    ConfigOk { c with mtu := 1280#usize } e4 e6 g4 g6 where
  hop_limit_pos := h.hop_limit_pos
  reassembly_timeout_pos := h.reassembly_timeout_pos
  mtu_ge := by show (if e6 = [] then 576 else 1280) ≤ (1280#usize : Usize).val; split <;> decide
  mtu_le := by show (1280#usize : Usize).val ≤ 65535; decide
  addrs4_ok := h.addrs4_ok
  addrs6_ok := h.addrs6_ok
  groups4_ok := h.groups4_ok
  groups6_ok := h.groups6_ok

/-- Updating only `want_wake` preserves `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.with_want_wake
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (ww : U64) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with want_wake := ww } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl
    routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

/-- Bitwise-or test `(routes4_len ||| routes6_len) = 0` iff both static route tables are empty. -/
theorem IpNativeEvolvedInv.routes_or_eq_zero_iff {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    (s.host.routes4_len ||| s.host.routes6_len) = 0#usize ↔ r4 = [] ∧ r6 = [] := by
  constructor
  · intro hor
    have hv : (s.host.routes4_len.val ||| s.host.routes6_len.val) = 0 := by
      have := congrArg UScalar.val hor
      simpa [UScalar.val_or] using this
    exact ⟨h.routes4_empty_iff.mp (UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hv).1),
           h.routes6_empty_iff.mp (UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hv).2)⟩
  · rintro ⟨hr4, hr6⟩
    rw [h.routes4_empty_iff.mpr hr4, h.routes6_empty_iff.mpr hr6]; decide

/-- Exact PMTU6 limit read by `Host.settle_owed` at a clock `T` matching `q.aged`
on `IpNativeEvolvedInv` across the full `68..65535` MTU range. -/
theorem IpNativeEvolvedInv.owed_limit_at {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (entries : Slice Pmtu6) (view : Pmtu6View (ipMem R MB) s.host entries)
    (active : Slice Pmtu6)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := owedCount s.host } = ok active)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, path_payload6 active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2 = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨active', read', atNow, _⟩ := owed_cache6_spec (ipMem R MB) { s.host with now := T } entries view
  have same : active' = active := Result.ok_injective (read'.symm.trans read)
  subst same
  obtain ⟨r, hr, hrv⟩ :=
    ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos
  exact ⟨r, (atNow d).trans hr, hrv⟩

/-- Postcondition of dropping outgrown head IPv6 owed frames on `IpNativeEvolvedInv`. -/
structure NativeSettled
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat)
    (i' : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (q' : Whole.State) (drops : List StackBoundary.Frame)
    (times : IpTimes := .steady c) : Prop where
  owedEq : q.owed = drops ++ q'.owed
  stateEq : q' = { q with owed := q'.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) q'
  inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := i' } } q'
  count : i'.count = s.host.icmp.count
  len : i'.len.val + drops.length = s.host.icmp.len.val
  same : drops = [] → i' = s.host.icmp

private structure NativeFrontFittingLoopPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (t : Nat)
    (s : StackDriven.IpState R MB) (q : Whole.State) (active : Slice Pmtu6)
    (nowArg expiryArg : U64)
    (times : IpTimes := .steady c)  where
  head : Option (layer.Header (Frame U32))
  ring : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)
  state : Whole.State
  drops : List StackBoundary.Frame
  run : icmp.Icmp.front_fitting_loop (ipMem R MB) s.host.icmp active s.host.payload_max.2 nowArg expiryArg =
    ok (head, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len)
  settled : NativeSettled (times := times) c e4 e6 r4 r6 g4 g6 s q t ring state drops
  headFits : IpHeadFitsAt (ipMem R MB) ring active s.host.payload_max.2 nowArg expiryArg

private theorem native_front_fitting_loop {times : IpTimes}
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (t : Nat)
    (active : Slice Pmtu6) (nowArg expiryArg : U64) :
    ∀ (fs : List StackBoundary.Frame) (s : StackDriven.IpState R MB) (q : Whole.State),
      q.owed = fs → IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩))) →
      Nonempty (NativeFrontFittingLoopPost (times := times) c e4 e6 r4 r6 g4 g6 t s q active nowArg expiryArg) := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv _
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.frames_len; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    exact ⟨{
      head := none, ring := s.host.icmp, state := q, drops := []
      run := by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte]
      settled := { owedEq := rfl, stateEq := rfl, runs := .nil rfl, inv := hinv,
                   count := rfl, len := rfl, same := fun _ => rfl }
      headFits := Or.inl (UScalar.eq_of_val_eq hlen0) }⟩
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
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read nativeV6Cfg first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    obtain ⟨o, hfront, _, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed
    cases ofix with
    | none =>
      refine ⟨{
        head := o, ring := s.host.icmp, state := q, drops := []
        run := by
          rw [icmp.Icmp.front_fitting_loop]
          simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront]
        settled := { owedEq := rfl, stateEq := rfl, runs := .nil rfl, inv := hinv,
                     count := rfl, len := rfl, same := fun _ => rfl }
        headFits := Or.inr ⟨first, o, hfirst, by simp only [hfix_ok, bind_ok], hfront⟩ }⟩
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
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize r) (y := 40#usize)
        (by
          rw [hcast, show (40#usize : Usize).val = 40 from rfl]
          have bounded : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
          change 65575 ≤ Usize.max at bounded; omega))
      have hi3_val : i3.val = r.val + 40 := by rw [hi3v, hcast]; rfl
      have hbody : icmp.Icmp.front_fitting_loop (ipMem R MB) s.host.icmp active s.host.payload_max.2 nowArg expiryArg =
          (if Slice.len first <= i3 then do
             let o1 ← icmp.Icmp.front (ipMem R MB) s.host.icmp
             ok (o1, s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count, s.host.icmp.size,
               s.host.icmp.start, s.host.icmp.len)
           else do
             let self1 ← icmp.Icmp.pop (ipMem R MB) s.host.icmp
             icmp.Icmp.front_fitting_loop (ipMem R MB) self1 active s.host.payload_max.2 nowArg expiryArg) := by
        rw [icmp.Icmp.front_fitting_loop]
        simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hr', lift, hi3, decide_eq_true_eq]
      have hfits_iff : Slice.len first <= i3 ↔ f.bytes.length ≤ r.val + 40 := by
        have hsl : (Slice.len first).val = f.bytes.length := by rw [Slice.len_val]; exact hfl
        constructor
        · intro h; have : (Slice.len first).val ≤ i3.val := h; omega
        · intro h; show (Slice.len first).val ≤ i3.val; omega
      by_cases hfit : Slice.len first <= i3
      · refine ⟨{
          head := o, ring := s.host.icmp, state := q, drops := []
          run := by rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
          settled := { owedEq := rfl, stateEq := rfl, runs := .nil rfl, inv := hinv,
                       count := rfl, len := rfl, same := fun _ => rfl }
          headFits := Or.inr ⟨first, o, hfirst, by
            simp only [hfix_ok, bind_ok, hr', lift, hi3, hfit, decide_true], hfront⟩ }⟩
      · have hgt : min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        obtain ⟨q_icmp, hpopPost⟩ := pop_spec (ipMem R MB) s.host.icmp f rest howes
        have hpop := hpopPost.run; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
        have hsz := hpopPost.size_eq
        let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          StepOutTooBigFacts.step (rest := rest)
            { owed_head := hq, is_ipv6 := his6, too_big := hgt, state_eq := rfl }
        have hinv1 : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 q1 := {
          hinv with
          pmax := hinv.pmax.frame rfl rfl rfl
          routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
          owed := howes'
          icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
          icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hsz]; exact hinv.icmpSizeMtu
          icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
          owedWire := fun x hx => hinv.owedWire x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
          ringFrozen := by show q1.ring = q_icmp.count.val; rw [hcnt]; exact hinv.ringFrozen }
        obtain ⟨hloopPost⟩ := ih s1 q1 rfl hinv1 reads
        have hft := hloopPost.settled
        have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
          have h1 := howes'.frames_len; have h2 := howes.frames_len; simp only [List.length_cons] at h2; omega
        refine ⟨{
          head := hloopPost.head, ring := hloopPost.ring, state := hloopPost.state
          drops := f :: hloopPost.drops
          run := by rw [hbody]; simp only [hfit, ↓reduceIte, hpop, bind_ok]; exact hloopPost.run
          settled := {
            owedEq := by rw [hq, List.cons_append, ← hft.owedEq]
            stateEq := by rw [hft.stateEq]
            runs := runs_cons hstep hft.runs
            inv := hft.inv
            count := hft.count.trans hcnt
            len := by
              have := hft.len
              have h1' : s1.host.icmp.len.val = q_icmp.len.val := rfl
              simp only [List.length_cons]; omega
            same := fun h => nomatch h }
          headFits := hloopPost.headFits }⟩

/-- The host updates its clock only when settlement changes the queue length. -/
theorem native_settle_owed_eq_of_front
    {host : StackHost R MB} {now : U64} {entries active : Slice Pmtu6}
    {head : Option (layer.Header (Frame U32))}
    {ring : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    (readEntries : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref host.pmtu6 = ok entries)
    (readActive : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := owedCount host } = ok active)
    (front : icmp.Icmp.front_fitting (ipMem R MB) host.icmp active host.payload_max.2
      (core.cmp.impls.OrdU64.max now host.now, host.config.path_mtu_expiry_ms.2) = ok (head, ring)) :
    Host.settle_owed (ipMem R MB) host now =
      (if ring.len != host.icmp.len then do
        let (_, updated) ← Host.tick (ipMem R MB) { host with icmp := ring } now
        ok updated
      else ok { host with icmp := ring }) := by
  rcases cap : host.path_mtu_entries with ⟨count4, count6⟩
  rcases sizes : host.payload_max with ⟨v4, v6⟩
  rcases exp : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
  simp only [sizes, exp] at front
  have entriesEq : entries = host.pmtu6.to_slice := Result.ok_injective readEntries.symm
  rw [entriesEq] at readActive
  cases learned : host.has_pmtu6 <;>
    simp only [owedCount, learned, Bool.false_eq_true, ↓reduceIte, cap,
      Slice.index_SliceIndexRangeToUsizeSliceInst] at readActive <;>
    simp [Host.settle_owed, cap, sizes, exp, learned, readActive, lift, front]

/-- Exact `Host.settle_owed` postcondition on `IpNativeEvolvedInv` across all `68..65535` MTUs. -/
structure NativeSettleOwedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (times : IpTimes := .steady c)  where
  ring : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)
  clock : U64
  state : Whole.State
  drops : List StackBoundary.Frame
  entries : Slice Pmtu6
  active : Slice Pmtu6
  run : Host.settle_owed (ipMem R MB) s.host now = ok { s.host with icmp := ring, now := clock }
  entries_read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries
  active_read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
    entries { «end» := owedCount s.host } = ok active
  frontRun : ∃ head, icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2
    (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (head, ring)
  headFits : IpHeadFitsAt (ipMem R MB) ring active s.host.payload_max.2
    (core.cmp.impls.OrdU64.max now s.host.now) s.host.config.path_mtu_expiry_ms.2
  settled : NativeSettled (times := times) c e4 e6 r4 r6 g4 g6 s q t ring state drops
  none_dropped : drops = [] → clock = s.host.now
  now_eq : drops ≠ [] → clock.val = max (min now.val (U64.max - 1)) s.host.now.val
  inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, now := clock } } state

/-- Exact `Host.settle_owed` specification on `IpNativeEvolvedInv` across all `68..65535` MTUs. -/
theorem ipNativeEvolvedInv_settle_owed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64) (t : Nat)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = max now.val s.host.now.val) :
    Nonempty (NativeSettleOwedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now t) := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨active, read, _, _⟩ := owed_cache6_spec (ipMem R MB) s.host entries view
  let nowArg := core.cmp.impls.OrdU64.max now s.host.now
  let expiryArg := s.host.config.path_mtu_expiry_ms.2
  have aged' : s.host.has_pmtu6 = true → q.aged = nowArg.val := by
    intro h6; rw [core.cmp.impls.OrdU64.max_val]; exact aged h6
  obtain ⟨hloopPost⟩ := native_front_fitting_loop c e4 e6 r4 r6 g4 g6 t active nowArg expiryArg
    q.owed s q rfl hinv (fun d src tos => hinv.owed_limit_at entries view active read nowArg aged' d src tos)
  let o := hloopPost.head; let i' := hloopPost.ring; let q' := hloopPost.state
  let drops := hloopPost.drops; have hloop := hloopPost.run; have hft := hloopPost.settled
  have hff : icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2 (nowArg, expiryArg) = ok (o, i') := by
    unfold icmp.Icmp.front_fitting; simp only [Std.uncurry_apply_pair]; rw [hloop, bind_ok]; rfl
  have hbody := native_settle_owed_eq_of_front view.read read hff
  by_cases hd : drops = []
  · have hsame : i'.len = s.host.icmp.len := congrArg icmp.Icmp.len (hft.same hd)
    exact ⟨{
      ring := i', clock := s.host.now, state := q', drops := drops
      entries := entries, active := active
      run := by rw [hbody, hsame]; simp
      entries_read := view.read, active_read := read, frontRun := ⟨o, hff⟩, headFits := hloopPost.headFits
      settled := hft, none_dropped := fun _ => rfl, now_eq := fun h => absurd hd h
      inv := hft.inv }⟩
  · have hne : (i'.len != s.host.icmp.len) = true := by
      have len := hft.len; change i'.len.val + drops.length = s.host.icmp.len.val at len
      have hl : drops.length ≠ 0 := fun h => hd (List.eq_nil_of_length_eq_zero h)
      simp only [bne_iff_ne, ne_eq]; intro he; rw [he] at len; omega
    obtain ⟨eff, h1, htickPost⟩ := host_tick_val (ipMem R MB) { s.host with icmp := i' } now
    have htick := htickPost.run; have heff := htickPost.eff_val; have hh1 := htickPost.host_eq
    subst hh1
    have heff' : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heff]; exact Nat.max_comm _ _
    have hge : s.host.now.val ≤ eff.val := by rw [heff']; exact Nat.le_max_right _ _
    exact ⟨{
      ring := i', clock := eff, state := q', drops := drops
      entries := entries, active := active
      run := by rw [hbody, hne]; simp only [↓reduceIte]; rw [htick, bind_ok]; rfl
      entries_read := view.read, active_read := read, frontRun := ⟨o, hff⟩, headFits := hloopPost.headFits
      settled := hft, none_dropped := fun h => absurd h hd, now_eq := fun _ => heff'
      inv := hft.inv.with_now hge (by have := hinv.nowBelowMax; omega) }⟩

/-- Exact native `Ip.wake` specification on `IpNativeEvolvedInv` across all `68..65535` MTUs. -/
theorem ipNativeEvolvedInv_wake_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ w : U64, WakePost (ipMem R MB) s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨rcfg, life, _, hreasm⟩ := hinv.slots
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec (ipMem R MB) rcfg s.reasm q.reasm hreasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (ipMem R MB) s
    (let ⟨o, read, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed; ⟨o, read⟩)
  have hnil_iff : q.owed = [] ↔ s.host.icmp.len.val = 0 := by
    rw [← hlen]; exact List.length_eq_zero_iff.symm
  have hmin : q.owed = [] →
      w.val = min (IpEffect.identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) :=
    fun h => hrun.quiet (hnil_iff.mp h)
  refine ⟨w, {
    wake_eq := hw_ok, effect := hrun
    owed_zero := fun h none hl => hrun.owed (fun hz => h (hnil_iff.mpr hz)) none hl
    owed_deferred := fun h none hl => hrun.deferred_le (fun hz => h (hnil_iff.mpr hz)) none hl
    want_zero := fun h0 => by
      have hw0 : s.host.want_wake.val = 0 := by rw [h0]; rfl
      have := hrun.bounded; rw [hw0] at this; omega
    le_earliest := hrun.le_earliest, min_eq := hmin
    earliest_eq := fun hnil hmax hidmax => by
      have hw := hmin hnil
      have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
      have hid : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [hidmax]; rfl
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hwe : w = s.reasm.earliest := UScalar.eq_of_val_eq (by rw [hw, h1, hid]; omega)
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    max_idle := fun hnil hwmax => by
      have hw := hmin hnil; rw [hw] at hwmax
      have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hww_max : s.host.want_wake.val = U64.max := by omega
      have hea_max : s.reasm.earliest.val = U64.max := by omega
      exact ⟨hiff.mpr hea_max, UScalar.eq_of_val_eq (by rw [hww_max, hmax64])⟩ }⟩

end NativePrepareOwed

#print axioms NativeConfigOk.toConfigOkWithMtu1280
#print axioms IpNativeEvolvedInv.with_want_wake
#print axioms IpNativeEvolvedInv.routes_or_eq_zero_iff
#print axioms IpNativeEvolvedInv.owed_limit_at
#print axioms ipNativeEvolvedInv_settle_owed
#print axioms ipNativeEvolvedInv_wake_native

end StackGlue.Poll
