import StackProofs.Top.Glue.PollEntryIpConfiguredHeader
import IpLayer.Lemmas.FrontFitting
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.Ip.Wake

/-! Exact configured IP owed-queue operations on `IpConfiguredSendInv` with
nonempty live static routes `r4`/`r6`:
- `Host.settle_owed` (`ipConfiguredSendInv_settle_owed`, drops outgrown IPv6
  prefix via `Whole.Step.outTooBig` while retaining legacy IPv4 owed frames);
- `Ip.emit` (`ipConfiguredSendInv_emit_native`, pops head IPv6 or legacy IPv4
  owed frame and strictly decreases `icmp.len`);
- `Ip.unsent` (`ipConfiguredSendInv_unsent_native`, drops head owed frame and
  strictly decreases `icmp.len`);
- `Ip.deferred`, `Ip.unblocked`, `Ip.lower_progress`, `Ip.take_failed_v6`,
  `Ip.pull`, and `Ip.wake`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredOwed

variable {R MB : Usize}

private def configuredV6Cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

/-- Exact PMTU6 limit read by `Host.settle_owed` at a clock `T` matching `q.aged`
on `IpConfiguredSendInv` (zero empty-route assumption). -/
theorem ipConfiguredSendInv_owed_limit_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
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
  obtain ⟨r, hr, hrv⟩ := ipConfiguredSendInv_payload_max6_at hinv T aged d src tos
  exact ⟨r, (atNow d).trans hr, hrv⟩

/-- Monotonic PMTU6 lower bound read by `Host.settle_owed` at any `T ≥ s.host.now`
on `IpConfiguredSendInv`. -/
theorem ipConfiguredSendInv_owed_limit_after
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (entries : Slice Pmtu6) (view : Pmtu6View (ipMem R MB) s.host entries)
    (active : Slice Pmtu6)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      entries { «end» := owedCount s.host } = ok active)
    (T : U64) (after : s.host.now.val ≤ T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, path_payload6 active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2 = ok r ∧
      min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40 := by
  have bound : q.aged < 2 ^ UScalarTy.U64.numBits :=
    Nat.lt_of_le_of_lt hinv.agedLe s.host.now.hBounds
  let early : U64 := U64.ofNatCore q.aged bound
  have early_val : early.val = q.aged := U64.ofNatCore_val_eq bound
  obtain ⟨r1, h1, v1⟩ :=
    ipConfiguredSendInv_owed_limit_at hinv entries view active read early (fun _ => early_val.symm) d src tos
  obtain ⟨r2, h2, _⟩ := path_payload6_spec active s.host.payload_max.2 d T s.host.config.path_mtu_expiry_ms.2
  have mono := path_payload6_mono active s.host.payload_max.2 d
    (by rw [early_val]; exact Nat.le_trans hinv.agedLe after) h1 h2
  exact ⟨r2, h2, by omega⟩

/-- Postcondition of dropping outgrown head IPv6 owed frames on `IpConfiguredSendInv`. -/
structure ConfiguredSettled
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat)
    (i' : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (q' : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  owedEq : q.owed = drops ++ q'.owed
  dropsOutgrown : ∀ f ∈ drops, outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true
  stateEq : q' = { q with owed := q'.owed }
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) q'
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := i' } } q'
  count : i'.count = s.host.icmp.count
  len : i'.len.val + drops.length = s.host.icmp.len.val
  same : drops = [] → i' = s.host.icmp

private structure ConfiguredFrontFittingLoopPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (t : Nat)
    (s : StackDriven.IpState R MB) (q : Whole.State) (active : Slice Pmtu6)
    (nowArg expiryArg : U64) (exact : Prop) where
  head : Option (layer.Header (Frame U32))
  ring : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)
  state : Whole.State
  drops : List StackBoundary.Frame
  run : icmp.Icmp.front_fitting_loop (ipMem R MB) s.host.icmp active s.host.payload_max.2 nowArg expiryArg =
    ok (head, ring.queue, ring.bytes, ring.count, ring.size, ring.start, ring.len)
  settled : ConfiguredSettled c e4 e6 r4 r6 g4 g6 s q t ring state drops
  fitted : exact → FitRest (hostOf c e4 e6 g4 g6) q state

private theorem configured_settled_none
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {t : Nat}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    ConfiguredSettled c e4 e6 r4 r6 g4 g6 s q t s.host.icmp q [] :=
  { owedEq := rfl, dropsOutgrown := fun _ h => (nomatch h), stateEq := rfl,
    runs := .nil rfl, inv := hinv, count := rfl, len := rfl, same := fun _ => rfl }

private theorem configured_fitRest_none (hc : HostConfig) (q : Whole.State)
    (hfit : ∀ f rest, q.owed = f :: rest → outgrown (q.cfg6 hc) q.paths f = false) :
    FitRest hc q q := by
  refine { rest := ?_, fits := fun f rest hf => fits_of_not_outgrown (hfit f rest hf) }
  cases hq : q.owed with
  | nil => rfl
  | cons f rest => rw [List.dropWhile_cons_of_neg (by simp [hfit f rest hq])]

private theorem configured_front_fitting_loop
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (t : Nat)
    (active : Slice Pmtu6) (nowArg expiryArg : U64) (exact : Prop) :
    ∀ (fs : List StackBoundary.Frame) (s : StackDriven.IpState R MB) (q : Whole.State),
      q.owed = fs → IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) →
      (exact → ∀ (d : U128) (src : List UInt8) (tos : Nat) (r : U32),
        path_payload6 active s.host.payload_max.2 d nowArg expiryArg = ok r →
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩))) →
      Nonempty (ConfiguredFrontFittingLoopPost c e4 e6 r4 r6 g4 g6 t s q active nowArg expiryArg exact) := by
  intro fs
  induction fs with
  | nil =>
    intro s q hq hinv _ _
    have hlen0 : s.host.icmp.len.val = 0 := by
      have := hinv.owed.frames_len; rw [hq] at this; simpa using this.symm
    have hng : ¬ (s.host.icmp.len > 0#usize) := by scalar_tac
    exact ⟨{
      head := none, ring := s.host.icmp, state := q, drops := []
      run := by rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte]
      settled := configured_settled_none hinv
      fitted := fun _ => configured_fitRest_none _ q (fun f rest h => by rw [hq] at h; cases h) }⟩
  | cons f rest ih =>
    intro s q hq hinv reads exactly
    have howes : Owes (ipMem R MB) s.host.icmp (f :: rest) := hq ▸ hinv.owed
    have hpos : s.host.icmp.len > 0#usize := by
      have := howes.frames_len; simp only [List.length_cons] at this
      show 0 < s.host.icmp.len.val; omega
    have hfmem : f ∈ q.owed := by rw [hq]; exact List.mem_cons_self
    have hflen : f.bytes.length ≤ c.mtu.val := (hinv.owedWire f hfmem).1
    obtain ⟨first, hfirst, hfw⟩ := first_bytes_spec (ipMem R MB) s.host.icmp f rest howes
    have hfl : first.length = f.bytes.length := by rw [← hfw, wire_length]
    obtain ⟨ofix, hfix_ok, hfix⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read configuredV6Cfg first)
    have hfw' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) first.val = f.bytes := hfw
    rw [hfw'] at hfix
    obtain ⟨o, hfront, _, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed
    cases ofix with
    | none =>
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by
        rcases hfix with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp; omega
        · simp only [decide_eq_false_iff_not, not_and]; intro _ h6
          exact absurd (show v6Version f.bytes = 6 from h6) h2.2
      refine ⟨{
        head := o, ring := s.host.icmp, state := q, drops := [], run := ?_
        settled := configured_settled_none hinv
        fitted := fun _ => configured_fitRest_none _ q (fun f' rest' h => by
          rw [hq] at h; injection h with h1 _; subst h1; unfold outgrown; rw [his6, Bool.false_and]) }⟩
      rw [icmp.Icmp.front_fitting_loop]
      simp only [hpos, ↓reduceIte, hfirst, bind_ok, hfix_ok, hfront]
    | some f6 =>
      obtain ⟨h40, hv6, _, _, _, _, hdst⟩ := hfix
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true := by
        simp only [decide_eq_true_eq]; exact ⟨h40, hv6⟩
      obtain ⟨r, hr', hlow⟩ := reads f6.destination (source6 f.bytes) (trafficClass6 f.bytes)
      have hkey : (⟨true, source6 f.bytes, natBytes 16 f6.destination.val, trafficClass6 f.bytes⟩ : PathKey) =
          Whole.key6 f.bytes := by
        show _ = (⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩ : PathKey)
        rw [IpLayerV6.destination6_eq f.bytes h40, ← hdst]
      rw [hkey] at hlow
      have hexact : exact → r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) := fun hx => by
        have := exactly hx f6.destination (source6 f.bytes) (trafficClass6 f.bytes) r hr'
        rw [hkey] at this; exact this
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
          head := o, ring := s.host.icmp, state := q, drops := [], run := ?_
          settled := configured_settled_none hinv
          fitted := fun hx => configured_fitRest_none _ q (fun f' rest' h => by
            rw [hq] at h; injection h with h1 _; subst h1
            unfold outgrown; rw [his6, Bool.true_and, decide_eq_false_iff_not]
            have := hfits_iff.mp hfit; have := hexact hx; omega) }⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hfront, bind_ok]
      · have hgt : (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) < f.bytes.length := by
          have := mt hfits_iff.mpr hfit; omega
        have hout : outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths f = true := by
          unfold outgrown; rw [his6, Bool.true_and, decide_eq_true_eq]; exact hgt
        obtain ⟨q_icmp, hpopPost⟩ := pop_spec (ipMem R MB) s.host.icmp f rest howes
        have hpop := hpopPost.run; have howes' := hpopPost.owes; have hcnt := hpopPost.count_eq
        have hsz := hpopPost.size_eq
        let s1 : StackDriven.IpState R MB := { s with host := { s.host with icmp := q_icmp } }
        let q1 : Whole.State := { q with owed := rest }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outTooBig t f) q1 :=
          StepOutTooBigFacts.step (rest := rest)
            { owed_head := hq, is_ipv6 := his6, too_big := hgt, state_eq := rfl }
        have hinv1 : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s1 q1 := {
          hinv with
          pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
            hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
          cache := { last4Cache := hinv.cache.last4Cache, last6Cache := hinv.cache.last6Cache }
          owed := howes'
          icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
          icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hsz]; exact hinv.icmpSizeMtu
          icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
          owedWire := fun x hx => hinv.owedWire x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
          owedOk6 := fun hr6 x hx hne => hinv.owedOk6 hr6 x (by rw [hq]; exact List.mem_cons_of_mem _ hx) hne
          ringFrozen := by show q1.ring = q_icmp.count.val; rw [hcnt]; exact hinv.ringFrozen }
        obtain ⟨hloopPost⟩ := ih s1 q1 rfl hinv1 reads exactly
        have hloop := hloopPost.run; have hft := hloopPost.settled
        have hlen1 : q_icmp.len.val + 1 = s.host.icmp.len.val := by
          have h1 := howes'.frames_len; have h2 := howes.frames_len; simp only [List.length_cons] at h2; omega
        refine ⟨{
          head := hloopPost.head, ring := hloopPost.ring, state := hloopPost.state
          drops := f :: hloopPost.drops, run := ?_
          settled := {
            owedEq := by rw [hq, List.cons_append, ← hft.owedEq]
            dropsOutgrown := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hout
              · exact hft.dropsOutgrown x hx
            stateEq := by rw [hft.stateEq]
            runs := runs_cons hstep hft.runs
            inv := hft.inv
            count := hft.count.trans hcnt
            len := by
              have := hft.len
              have h1' : s1.host.icmp.len.val = q_icmp.len.val := rfl
              simp only [List.length_cons]; omega
            same := fun h => nomatch h }
          fitted := fun hx => {
            rest := by rw [(hloopPost.fitted hx).rest, hq, List.dropWhile_cons_of_pos hout]; rfl
            fits := (hloopPost.fitted hx).fits } }⟩
        rw [hbody]; simp only [hfit, ↓reduceIte, hpop, bind_ok]; exact hloop

/-- Exact `Host.settle_owed` postcondition on `IpConfiguredSendInv` (arbitrary
live static routes `r4`/`r6`, retaining legacy IPv4 owed frames). -/
structure ConfiguredSettleOwedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat) (exact : Prop) where
  ring : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)
  clock : U64
  state : Whole.State
  drops : List StackBoundary.Frame
  run : Host.settle_owed (ipMem R MB) s.host now = ok { s.host with icmp := ring, now := clock }
  ring_eq : ∃ (entries active : Slice Pmtu6) (o : Option (layer.Header (Frame U32))),
    (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
      { «end» := owedCount s.host } = ok active ∧
    icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2
      (core.cmp.impls.OrdU64.max now s.host.now, s.host.config.path_mtu_expiry_ms.2) = ok (o, ring)
  settled : ConfiguredSettled c e4 e6 r4 r6 g4 g6 s q t ring state drops
  fitted : exact → FitRest (hostOf c e4 e6 g4 g6) q state
  none_dropped : drops = [] → clock = s.host.now
  now_eq : drops ≠ [] → clock.val = max (min now.val (U64.max - 1)) s.host.now.val
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring, now := clock } } state

theorem ConfiguredSettleOwedPost.ring_pos
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {now : U64} {t : Nat} {exact : Prop}
    (P : ConfiguredSettleOwedPost c e4 e6 r4 r6 g4 g6 s q now t exact)
    (left : LeftOwed (ipMem R MB) s.host now) :
    0 < P.ring.len.val := by
  obtain ⟨entries, active, o, i, h1, h2, h3, h4⟩ := left
  obtain ⟨entries', active', o', g1, g2, g3⟩ := P.ring_eq
  rw [h1, Result.ok.injEq] at g1; subst g1
  rw [h2, Result.ok.injEq] at g2; subst g2
  rw [h3, Result.ok.injEq, Prod.mk.injEq] at g3
  rw [← g3.2]; exact h4

private theorem configured_settle_owed_core
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64) (t : Nat)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) (exact : Prop)
    (limits : ∀ (entries : Slice Pmtu6), Pmtu6View (ipMem R MB) s.host entries →
      ∀ (active : Slice Pmtu6),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := owedCount s.host } = ok active →
      (∀ (d : U128) (src : List UInt8) (tos : Nat), ∃ r : U32,
        path_payload6 active s.host.payload_max.2 d (core.cmp.impls.OrdU64.max now s.host.now)
          s.host.config.path_mtu_expiry_ms.2 = ok r ∧
        min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) ≤ r.val + 40) ∧
      (exact → ∀ (d : U128) (src : List UInt8) (tos : Nat) (r : U32),
        path_payload6 active s.host.payload_max.2 d (core.cmp.impls.OrdU64.max now s.host.now)
          s.host.config.path_mtu_expiry_ms.2 = ok r →
        r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)))) :
    Nonempty (ConfiguredSettleOwedPost c e4 e6 r4 r6 g4 g6 s q now t exact) := by
  obtain ⟨entries, view, _, _, _⟩ := hinv.pmtu
  obtain ⟨active, read, _, _⟩ := owed_cache6_spec (ipMem R MB) s.host entries view
  let nowArg := core.cmp.impls.OrdU64.max now s.host.now
  let expiryArg := s.host.config.path_mtu_expiry_ms.2
  obtain ⟨reads, exactly⟩ := limits entries view active read
  obtain ⟨hloopPost⟩ := configured_front_fitting_loop c e4 e6 r4 r6 g4 g6 t active nowArg expiryArg exact
    q.owed s q rfl hinv reads exactly
  let o := hloopPost.head; let i' := hloopPost.ring; let q' := hloopPost.state
  let drops := hloopPost.drops; have hloop := hloopPost.run; have hft := hloopPost.settled
  have hff : icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp active s.host.payload_max.2 (nowArg, expiryArg) = ok (o, i') := by
    unfold icmp.Icmp.front_fitting; simp only [Std.uncurry_apply_pair]; rw [hloop, bind_ok]; rfl
  have hring : ∃ (entries active : Slice Pmtu6) (o : Option (layer.Header (Frame U32))),
      (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) entries
        { «end» := owedCount s.host } = ok active ∧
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
    have hentries : entries = s.host.pmtu6.to_slice := Result.ok_injective view.read.symm
    have read' := read
    rw [hentries] at read'
    cases learned : s.host.has_pmtu6 <;>
      simp only [learned, Bool.false_eq_true, ↓reduceIte, cap,
        Slice.index_SliceIndexRangeToUsizeSliceInst] at read' <;>
      simp [Host.settle_owed, cap, sizes, exp, learned, read', lift,
        show core.cmp.impls.OrdU64.max now s.host.now = nowArg from rfl, hff]
  by_cases hd : drops = []
  · have hsame : i'.len = s.host.icmp.len := congrArg icmp.Icmp.len (hft.same hd)
    exact ⟨{
      ring := i', clock := s.host.now, state := q', drops := drops
      run := by rw [hbody, hsame]; simp
      ring_eq := hring, settled := hft, fitted := hloopPost.fitted
      none_dropped := fun _ => rfl, now_eq := fun h => absurd hd h, inv := hft.inv }⟩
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
      run := by rw [hbody, hne]; simp only [↓reduceIte]; rw [htick, bind_ok]; rfl
      ring_eq := hring, settled := hft, fitted := hloopPost.fitted
      none_dropped := fun h => absurd h hd, now_eq := fun _ => heff'
      inv := hft.inv.with_now eff hge (by have := hinv.nowBelowMax; omega) }⟩

/-- Exact `Host.settle_owed` specification on `IpConfiguredSendInv` when
`q.aged` matches `max now.val s.host.now.val`. -/
theorem ipConfiguredSendInv_settle_owed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64) (t : Nat)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : s.host.has_pmtu6 = true → q.aged = max now.val s.host.now.val) :
    Nonempty (ConfiguredSettleOwedPost c e4 e6 r4 r6 g4 g6 s q now t True) := by
  refine configured_settle_owed_core now t hinv True ?_
  intro entries view active read
  have aged' : s.host.has_pmtu6 = true → q.aged = (core.cmp.impls.OrdU64.max now s.host.now).val := by
    intro h; rw [core.cmp.impls.OrdU64.max_val]; exact aged h
  refine ⟨fun d src tos => ?_, fun _ d src tos r hr => ?_⟩
  · obtain ⟨r, hr, hrv⟩ := ipConfiguredSendInv_owed_limit_at hinv entries view active read _ aged' d src tos
    exact ⟨r, hr, by omega⟩
  · obtain ⟨r', hr', hrv⟩ := ipConfiguredSendInv_owed_limit_at hinv entries view active read _ aged' d src tos
    rw [hr, Result.ok.injEq] at hr'; subst hr'; exact hrv

/-- Postcondition of native `Ip.emit` on `IpConfiguredSendInv` (covers both live
IPv6 owed frames and legacy IPv4 owed frames without any frozen `FirstHop` assumption). -/
structure ConfiguredEmitPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (s' : StackDriven.IpState R MB) (out' : Slice U8) (q' : Whole.State) : Prop where
  emit_eq : (ipLayer R MB).emit s now out = ok (s', out')
  length_eq : out'.length = f.bytes.length
  wire_eq : wire out'.val = f.bytes
  now_val : s'.host.now.val = max (Machines.callTime now) s.host.now.val
  len_dec : s'.host.icmp.len.val + 1 = s.host.icmp.len.val
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  q_reasm_eq : q'.reasm = q.reasm
  owed_eq : q'.owed = rest
  sent6_eq : q'.sent6 =
    if decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) then
      q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)]
    else q.sent6
  q_eq : q' = { q with
    owed := rest
    sent6 := if decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) then
        q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)]
      else q.sent6 }
  last6_fresh : IpSendLast6Fresh r6 s → Machines.callTime now ≤ s.host.now.val → IpSendLast6Fresh r6 s'
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q'

/-- Exact native `Ip.emit` writeback on `IpConfiguredSendInv` with arbitrary
live static routes `r4`/`r6`, preserving `IpConfiguredSendInv` unconditionally
for both live IPv6 and legacy IPv4 owed frames. -/
theorem ipConfiguredSendInv_emit_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64)
    {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} (out : Slice U8)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (howed : q.owed = f :: rest) (hlen : out.length = f.bytes.length) :
    ∃ s' out' q', ConfiguredEmitPost c e4 e6 r4 r6 g4 g6 s q now f rest out s' out' q' := by
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have htick : Host.tick (ipMem R MB) s.host now = ok (eff, { s.host with now := eff }) :=
    host_tick_spec (ipMem R MB) s.host now
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_lt : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  obtain ⟨q_icmp, out', hpopPost⟩ :=
    pop_into_spec (ipMem R MB) s.host.icmp f rest out (howed ▸ hinv.owed) hlen
  have hpop := hpopPost.run; have hout_len := hpopPost.out_length
  have hout_wire := hpopPost.out_wire; have howes' := hpopPost.owes
  have hcnt := hpopPost.count_eq; have hsz := hpopPost.size_eq
  let s' : StackDriven.IpState R MB := { s with host := { s.host with now := eff, icmp := q_icmp } }
  have hemit : (ipLayer R MB).emit s now out = ok (s', out') := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    rw [htick, bind_ok]
    change (icmp.Icmp.pop_into (ipMem R MB) s.host.icmp out >>= fun (i, out1) =>
      ok ({ s with host := { s.host with now := eff, icmp := i } }, out1)) = ok (s', out')
    rw [hpop, bind_tc_ok]
  let q' : Whole.State := { q with
    owed := rest
    sent6 := if decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) then
        q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)]
      else q.sent6 }
  have hinv_now := hinv.with_now eff heff_ge heff_lt
  have hlen_dec : q_icmp.len.val + 1 = s.host.icmp.len.val := by
    have h1 := howes'.frames_len; have h2 := hinv.owed.frames_len
    rw [howed, List.length_cons] at h2; omega
  have hinv' : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q' := {
    hinv_now with
    pmax := ⟨hinv_now.pmax.payload4, hinv_now.pmax.payload6, hinv_now.pmax.mtu6_eq,
      hinv_now.pmax.mtu6_floor, hinv_now.pmax.mtu6_le⟩
    cache := { last4Cache := hinv_now.cache.last4Cache, last6Cache := hinv_now.cache.last6Cache }
    owed := howes'
    icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun x hx => hinv.owedWire x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
    owedOk6 := fun hr6 x hx hne => hinv.owedOk6 hr6 x (by rw [howed]; exact List.mem_cons_of_mem _ hx) hne
    ringFrozen := by show q'.ring = q_icmp.count.val; rw [hcnt]; exact hinv.ringFrozen }
  refine ⟨s', out', q', {
    emit_eq := hemit, length_eq := hout_len, wire_eq := hout_wire, now_val := heff_val
    len_dec := hlen_dec, count_eq := hcnt, reasm_eq := rfl, q_reasm_eq := rfl
    owed_eq := rfl, sent6_eq := rfl, q_eq := rfl, last6_fresh := ?_, inv := hinv' }⟩
  intro hF hle hr6
  have heff_same : eff.val = s.host.now.val := by rw [heff_val]; omega
  rcases hF hr6 with hnone | hlt
  · exact Or.inl hnone
  · exact Or.inr (by show eff.val < s.host.last6_until.val; omega)

/-- Postcondition of native `Ip.unsent` on `IpConfiguredSendInv`. -/
structure ConfiguredUnsentPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (why : SendRefusal) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (s' : StackDriven.IpState R MB) (q' : Whole.State) : Prop where
  unsent_eq : (ipLayer R MB).unsent s now why = ok s'
  now_eq : s'.host.now = s.host.now
  deferred_eq : s'.deferred_at = s.deferred_at
  len_dec : s'.host.icmp.len.val + 1 = s.host.icmp.len.val
  count_eq : s'.host.icmp.count = s.host.icmp.count
  reasm_eq : s'.reasm = s.reasm
  q_eq : q' = { q with owed := rest }
  last6_fresh : IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 s'
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q'

/-- Exact native `Ip.unsent` writeback on `IpConfiguredSendInv` with arbitrary
live static routes `r4`/`r6`. -/
theorem ipConfiguredSendInv_unsent_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64) (why : SendRefusal)
    {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) (howed : q.owed = f :: rest) :
    ∃ s' q', ConfiguredUnsentPost c e4 e6 r4 r6 g4 g6 s q now why f rest s' q' := by
  obtain ⟨q_icmp, hpopPost⟩ := pop_spec (ipMem R MB) s.host.icmp f rest (howed ▸ hinv.owed)
  have hpop := hpopPost.run; have howes' := hpopPost.owes
  have hcnt := hpopPost.count_eq; have hsz := hpopPost.size_eq
  let s' : StackDriven.IpState R MB := { s with host := { s.host with icmp := q_icmp } }
  let q' : Whole.State := { q with owed := rest }
  have hunsent : (ipLayer R MB).unsent s now why = ok s' := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    rw [hpop]; simp [s']
  have hlen_dec : q_icmp.len.val + 1 = s.host.icmp.len.val := by
    have h1 := howes'.frames_len; have h2 := hinv.owed.frames_len
    rw [howed, List.length_cons] at h2; omega
  have hinv' : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q' := {
    hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    cache := { last4Cache := hinv.cache.last4Cache, last6Cache := hinv.cache.last6Cache }
    owed := howes'
    icmpCountHalf := by show q_icmp.count.val + q_icmp.count.val ≤ Usize.max; rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ q_icmp.size.val; rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show q_icmp.size.val ≤ 65535; rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun x hx => hinv.owedWire x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
    owedOk6 := fun hr6 x hx hne => hinv.owedOk6 hr6 x (by rw [howed]; exact List.mem_cons_of_mem _ hx) hne
    ringFrozen := by show q'.ring = q_icmp.count.val; rw [hcnt]; exact hinv.ringFrozen }
  exact ⟨s', q', {
    unsent_eq := hunsent, now_eq := rfl, deferred_eq := rfl, len_dec := hlen_dec
    count_eq := hcnt, reasm_eq := rfl, q_eq := rfl, last6_fresh := fun hF => hF, inv := hinv' }⟩

/-- Exact native `Ip.deferred` writeback on `IpConfiguredSendInv`. -/
theorem ipConfiguredSendInv_deferred_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ d, (ipLayer R MB).deferred s now = ok { s with deferred_at := d, retry := none } ∧
      d.val = max (Machines.callTime now) s.host.now.val ∧
      (IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 { s with deferred_at := d, retry := none }) ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := none } q := by
  obtain ⟨d, hd_ok, hd_val⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s now
  exact ⟨d, hd_ok, by simpa [Machines.callTime] using hd_val, fun hF => hF, hinv.with_retry d none⟩

/-- Exact native `Ip.unblocked` writeback on `IpConfiguredSendInv`. -/
theorem ipConfiguredSendInv_unblocked_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    (ipLayer R MB).unblocked s = ok { s with deferred_at := core.num.U64.MAX, retry := none } ∧
      (IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 { s with deferred_at := core.num.U64.MAX, retry := none }) ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := core.num.U64.MAX, retry := none } q :=
  ⟨IpEffect.ip_unblocked_effect (ipMem R MB) s, fun hF => hF, hinv.with_retry core.num.U64.MAX none⟩

/-- Exact native `Ip.lower_progress` writeback on `IpConfiguredSendInv`. -/
theorem ipConfiguredSendInv_lower_progress_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', (ipLayer R MB).lower_progress s = ok s' ∧ s'.host = s.host ∧
      (IpSendLast6Fresh r6 s → IpSendLast6Fresh r6 s') ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, fun hF => hF, hinv⟩
  · exact ⟨_, cleared, rfl, fun hF => hF, hinv.with_retry _ _⟩

/-- Exact native `Ip.wake` specification on `IpConfiguredSendInv` (zero
empty-route precondition). -/
theorem ipConfiguredSendInv_wake_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ w : U64, WakePost (ipMem R MB) s q w := by
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
  obtain ⟨rcfg, _, hreasm⟩ := hinv.reasm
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

end ConfiguredOwed

#print axioms ipConfiguredSendInv_owed_limit_at
#print axioms ipConfiguredSendInv_owed_limit_after
#print axioms ipConfiguredSendInv_settle_owed
#print axioms ipConfiguredSendInv_emit_native
#print axioms ipConfiguredSendInv_unsent_native
#print axioms ipConfiguredSendInv_deferred_native
#print axioms ipConfiguredSendInv_unblocked_native
#print axioms ipConfiguredSendInv_lower_progress_native
#print axioms ipConfiguredSendInv_wake_native

end StackGlue.Poll
