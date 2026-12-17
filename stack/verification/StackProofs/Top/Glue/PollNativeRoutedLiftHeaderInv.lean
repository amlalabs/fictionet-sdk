import StackProofs.Top.Glue.PollNativeRoutedLiftWrap6
import StackProofs.Top.Glue.PollEntryIpNativeHeader

/-! State-level IPv4 and IPv6 `header` specification on `IpNativeRoutedInv`
across the full `68..65535` device MTU range and arbitrary live static routes
`r4`/`r6` (including `c.gateway4 = 0#u32` and broadcast defaults):
1. `IpNativeRoutedInv.toEvolvedV6Only` + `IpNativeRoutedHeaderPost` &
   `IpNativeRoutedHeaderRfcPost`;
2. `ipNativeRoutedInv_header_v4`, `ipNativeRoutedInv_header_v4_rfc`,
   `ipNativeRoutedInv_header_v6`, `ipNativeRoutedInv_header_v6_rfc`, and
   unconditional `ipNativeRoutedInv_header_totality`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftHeaderInv

variable {R MB : Usize}

/-- Project `IpNativeRoutedInv` to `IpNativeEvolvedInv` by clearing the IPv4
Redirect slot and dropping IPv4 route cache entries while keeping ALL IPv6
route entries intact. -/
theorem IpNativeRoutedInv.toEvolvedV6Only {times : IpTimes} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun _ _ h => by simp at h
    last4Redir := fun _ => rfl
    redirGateway := fun h => by simp at h
    routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩
    paths := {
      failed := hinv.paths.failed, learned := hinv.paths.learned
      entries6 := fun e hm => hinv.paths.entries6 e (List.mem_filter.mp hm).1
      entries4 := fun e hm hv4 => by rw [(List.mem_filter.mp hm).2] at hv4; cases hv4
      inForce := fun _ _ _ _ hr => by simp [redirOf] at hr } }

theorem header_for_v6_eq_cleared (s : StackDriven.IpState R MB)
    (rq : IpSend U32 Unit) (da : Array U8 16#usize) (hdst : rq.destination = .V6 da) :
    Host.header_for (ipMem R MB) { s.host with redirect4_set := false, last4 := (0#u32, none) } rq =
      Host.header_for (ipMem R MB) s.host rq := by
  unfold Host.header_for; rw [hdst]; rfl

theorem filter_v6_route_eq {st : HostPaths} {k : PathKey} (hv6 : k.ipv6 = true) :
    ({ st with routes := st.routes.filter (fun e => e.key.ipv6) } : HostPaths).route k = st.route k := by
  unfold HostPaths.route; dsimp only
  induction st.routes with
  | nil => rfl
  | cons e rest ih =>
    by_cases h6 : e.key.ipv6 = true
    · simp only [List.filter_cons, h6, ↓reduceIte, List.find?_cons]
      by_cases hk : e.key = k
      · simp [hk]
      · rw [decide_eq_false hk]; exact ih
    · have hne : e.key ≠ k := fun h => h6 (by rw [h, hv6])
      simp only [List.filter_cons, Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte]
      rw [List.find?_cons, decide_eq_false hne]; exact ih

theorem firstHop_v6_filter_iff {cfg : HostConfig} {st : HostPaths} {k : PathKey}
    {hop : List UInt8} (hv6 : k.ipv6 = true) :
    FirstHop cfg { st with routes := st.routes.filter (fun e => e.key.ipv6) } k hop ↔
      FirstHop cfg st k hop := by
  have hrep : ∀ g, Replaceable cfg { st with routes := st.routes.filter (fun e => e.key.ipv6) } k.ipv6 g ↔
      Replaceable cfg st k.ipv6 g := fun _ => Iff.rfl
  constructor
  · intro h; cases h with
    | onLink h1 => exact .onLink h1
    | cached e h1 h2 h3 h4 =>
      exact .cached e h1 ((filter_v6_route_eq hv6).symm.trans h2) (fun hr => h3 ((hrep _).mpr hr)) h4
    | byDefault _ h1 h2 h3 h4 h5 =>
      exact .byDefault hop h1 (fun e he => (hrep _).mp (h2 e ((filter_v6_route_eq hv6).trans he)))
        h3 (fun hr => h4 ((hrep _).mpr hr)) h5
  · intro h; cases h with
    | onLink h1 => exact .onLink h1
    | cached e h1 h2 h3 h4 =>
      exact .cached e h1 ((filter_v6_route_eq hv6).trans h2) (fun hr => h3 ((hrep _).mp hr)) h4
    | byDefault _ h1 h2 h3 h4 h5 =>
      exact .byDefault hop h1 (fun e he => (hrep _).mpr (h2 e ((filter_v6_route_eq hv6).symm.trans he)))
        h3 (fun hr => h4 ((hrep _).mp hr)) h5

/-- Routed counterpart of `IpNativeHeaderPost` on `IpNativeRoutedInv`, also
recording `IpNativeStaticRoutes6Clean` preservation across `wrap`. -/
structure IpNativeRoutedHeaderPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal)
    (times : IpTimes := .steady c) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  layer_header_eq : (ipLayer R MB).header s rq = ok (o, s)
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
    hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    hd.requested.tos = rq.tos ∧
    (match rq.destination with
     | .V4 da =>
       ∃ sa nh, rq.source = .V4 sa ∧ hd.len = 20#usize ∧
         hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes nh) ∧
         SenderHop4 c e4 r4 (redirOf s.host) s.host.now
           (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos (some nh)
     | .V6 da =>
       ∃ sa nh, rq.source = .V6 sa ∧ hd.len = 40#usize ∧
         hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes nh) ∧
         ConfiguredHop6 c e6 r6 s.host.now (core.num.U128.from_be_bytes da) (some nh)) ∧
    (∀ (now : U64) (out : Slice U8),
      (match rq.destination with
       | .V4 _ => True
       | .V6 _ => r6 ≠ [] → s.host.now.val ≤ Machines.callTime now) →
      out.length = hd.len.val + rq.payload.val →
      ∃ s' out' q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        s'.host.now.val = max (Machines.callTime now) s.host.now.val ∧
        s'.host.icmp.count = s.host.icmp.count ∧
        s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = q.owed ∧
        (IpNativeStaticRoutes6Clean r6 q.paths → IpNativeStaticRoutes6Clean r6 q'.paths) ∧
        (match rq.destination with
         | .V4 _ =>
           ∃ dg, ∃ floorHeld : Bool,
             Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
             Ipv4Encodes dg (wire out'.val) ∧ dg.header.totalLength.toNat = out'.length ∧
             Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q'.sent4 ∧
             q'.sent4 = q.sent4 ++ [(s'.host.now.val, dg)]
         | .V6 da =>
           ∃ sa, rq.source = .V6 sa ∧
             Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) (sendOf rq (wire (out.val.drop 40)))
               ⟨addrOf hd.requested.next_hop, wire out'.val, rq.tos.val⟩ ∧
             out'.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
               (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                 ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩) ∧
             Last6Fresh r6 s' ∧
             q'.sent6 = q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))]) ∧
        IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
      ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s hd.len selected f = ok g ∧
        sendRefusalOf g = sendRefusalOf f)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → NativeHeaderRefusal c e4 e6 r4 r6 g4 g6 s q rq f

/-- Routed counterpart of `IpNativeHeaderRfcPost` on `IpNativeRoutedInv`
(with `IpNativeStaticRoutes6Clean` preservation across `wrap`). -/
structure IpNativeRoutedHeaderRfcPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal)
    (times : IpTimes := .steady c) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    (∀ (now : U64) (t : Nat) (out : Slice U8),
      t = max (Machines.callTime now) s.host.now.val →
      out.length = hd.requested.bytes.val →
      ∃ s' out' e q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧ ¬ e.Reconfig ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
        s'.host.now.val = t ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
        (IpNativeStaticRoutes6Clean r6 q.paths → IpNativeStaticRoutes6Clean r6 q'.paths) ∧
        IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧ ¬ e.Reconfig ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → ∀ (_t : Nat),
    ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧ ¬ e.Reconfig ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
        [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

/-- Full native `68..65535` IPv4 `header` specification on `IpNativeRoutedInv`
for arbitrary live static routes `r4`/`r6` and arbitrary `c.gateway4`. -/
theorem ipNativeRoutedInv_header_v4 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, IpNativeRoutedHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.stored
  let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
  have mkArg : ∀ (hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never .Arguments))
      (hbad : ∀ pay : List UInt8, pay.length = rq.payload.val →
        ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)),
      ∃ o, IpNativeRoutedHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o := fun hhf hbad =>
    ⟨.Never .Arguments,
      { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
        now := fun _ h => (nomatch h), later := fun h => nomatch h
        never := fun f hf => by
          injection hf with hf; subst hf; simp only [NativeHeaderRefusal, hdst_eq]; exact Or.inl ⟨trivial, hbad⟩ }⟩
  cases hsrc_eq : rq.source with
  | V6 sa =>
    exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.mixed hdst_eq hsrc_eq))
      (fun _ _ ⟨_, hb⟩ => by
        have hlen : (addrOf rq.source).length = 4 := hb.2.1
        rw [hsrc_eq] at hlen; change (wire sa.val).length = 4 at hlen
        rw [wire_length] at hlen
        have : sa.val.length = 16 := by simp
        omega)
  | V4 sa =>
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    let ttl : U8 := rq.hop_limit.getD c.hop_limit
    obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, _⟩ := hinv.pmtu4
    obtain ⟨most4, cap, most4Value⟩ := IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView dst32
    set e4slot := IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst32 with he4slot
    have hslotFloor : e4slot.mtu ≠ 0#u16 → 68 ≤ e4slot.mtu.val :=
      IpLayerPmtu.pathSlot4_floor entries _ dst32 (fun row hmem hne => (pmtuFloor row hmem hne).1)
    have hmost4_link : most4.val ≤ c.mtu.val - 20 := by rw [most4Value, hinv.pmax.payload4]; split <;> omega
    have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 := by
      rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N,
        IpLayerPmtu.ipv4CacheAt_limit, most4Value, hinv.pmax.payload4]
      by_cases holds : IpLayerPmtu.holds4 e4slot dst32 s.host.now s.host.config.path_mtu_expiry_ms.1
      · have h68 := hslotFloor holds.1; simp only [← he4slot, holds, ↓reduceIte]; omega
      · simp only [← he4slot, holds, ↓reduceIte]; omega
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    have httl4 : IpEffect.ttl4 s.host rq = ttl := by unfold IpEffect.ttl4; rw [hcfg]
    by_cases httl0 : ttl = 0#u8
    · exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.zeroTtl hdst_eq hsrc_eq (httl4.trans httl0)))
        (fun _ _ ⟨dg, hb⟩ => by
          have httl_v : dg.header.ttl.toNat = 0 := by
            have h1 : dg.header.ttl.toNat = (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
              simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.fields.ttl_eq
            have h2 : (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl = ttl.val := by
              cases hhl : rq.hop_limit <;> simp [ttl, hhl, hostOf, RfcFormIpReading.ipHostOf]
            rw [h1, h2, httl0]; rfl
          exact hb.may_send.1 httl_v)
    · have httl_nz : ttl.val ≠ 0 := fun e => httl0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have httl4ne : IpEffect.ttl4 s.host rq ≠ 0#u8 := fun e => httl0 (httl4.symm.trans e)
      obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      have hholds4 : Host.holds4 (ipMem R MB) s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec (ipMem R MB) s.host s4 hs4 hs4le src32)
        rw [hs4eq] at hrv; rw [hr, hrv]
        congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
      have configured (no : takenSender4 c e4 r4 s.host.now src32 = false)
          (own : OwnSource4 (ipMem R MB) s.host src32) : ∃ hopOpt,
          SenderHop4 c e4 r4 (redirOf s.host) s.host.now src32 dst32 rq.tos hopOpt ∧
            Host.next_hop4_for_at (ipMem R MB) s.host src32 dst32 rq.tos s.host.now = ok hopOpt :=
        (hinv.next_hop4_lookup src32 dst32 rq.tos s.host.now own).imp fun _ h =>
          ⟨(senderHop4_configured no).mpr h.1, h.2⟩
      have hbody4 (hopOpt : Option U32) :
          (SendSource4 c e4 r4 s.host.now rq src32 dst32) →
          SenderHop4 c e4 r4 (redirOf s.host) s.host.now src32 dst32 rq.tos hopOpt →
          IpEffect.Hop4 (ipMem R MB) s.host s24 src32 dst32 rq.tos hopOpt →
          (∀ r, IpEffect.Route4 (ipMem R MB) s.host rq s24 src32 dst32 r →
            Host.header_for (ipMem R MB) s.host rq = ok r) →
          ∃ o, IpNativeRoutedHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o := by
        intro hsrc_ok hConfHop hhop hrun
        by_cases hdst0 : dst32.val / 2 ^ 24 = 0
        · have heq0 : d24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst0]; rfl)
          exact mkArg (hrun _ (.badDestination hd24 (Or.inl heq0))) (fun _ _ ⟨dg, hb⟩ => by
            have hdg_dst : dg.header.dst.toNat = dst32.val := by
              have h1 : dg.header.dst = addr4 (wire da.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.dst_eq
              rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
            have hntn := hb.destination_not_this_network; unfold v4IsThisNetwork at hntn
            rw [hdg_dst] at hntn; exact hntn (by omega))
        · have hne0 : d24 ≠ 0#u32 := fun h => hdst0 (by rw [← hd24v, h]; rfl)
          by_cases hdst_lb : dst32.val / 2 ^ 24 = 127
          · have heq127 : d24 = 127#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst_lb]; rfl)
            exact mkArg (hrun _ (.badDestination hd24 (Or.inr heq127))) (fun _ _ ⟨dg, hb⟩ => by
              have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.dst_eq
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
              have hnlb := hb.destination_not_loopback; unfold v4IsLoopback at hnlb
              rw [hdg_dst] at hnlb; exact hnlb (by omega))
          have hdst_nlb : dst32.val / 2 ^ 24 ≠ 127 := hdst_lb
          have hne127 : d24 ≠ 127#u32 := fun h => hdst_nlb (by rw [← hd24v, h]; rfl)
          cases hopOpt with
          | none =>
            have hhf := hrun _ (.routed hd24 hne0 hne127 hhop .none
              (IpEffect.header4_refused (ipMem R MB) cap ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute)))
            exact ⟨.Never .NoRoute,
              { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                now := fun _ h => (nomatch h), later := fun h => nomatch h
                never := fun f hf => by
                  injection hf with hf; subst hf; simp only [NativeHeaderRefusal, hdst_eq]
                  exact Or.inr (Or.inl ⟨trivial, sa, hsrc_eq, hConfHop⟩) }⟩
          | some nh =>
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                (IpEffect.header4_refused (ipMem R MB) cap ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge hbig))))
              exact ⟨.Never (.TooLarge most4),
                { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := fun _ h => (nomatch h), later := fun h => nomatch h
                  never := fun f hf => by
                    injection hf with hf; subst hf; simp only [NativeHeaderRefusal, hdst_eq]
                    exact Or.inr (Or.inr ⟨most4, rfl, hgt, cacheLimit, sa, nh, hsrc_eq, hConfHop⟩) }⟩
            · have hle_pay : rq.payload.val ≤ c.mtu.val - 20 := by
                have : rq.payload.val ≤ most4.val := by scalar_tac
                omega
              have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
              obtain ⟨hlu, hluv⟩ := length_u32_ok 20#usize (by scalar_tac)
              let bytes4 : U32 := UScalar.ofNat (20 + rq.payload.val) (by change 20 + rq.payload.val ≤ 4294967295; omega)
              have hadd : (UScalar.cast .U32 20#usize : U32) + rq.payload = ok bytes4 := by
                have h : (UScalar.cast .U32 20#usize : U32) + rq.payload ⦃ x => x.val = 20 + rq.payload.val ⦄ := by
                  step as ⟨x, hx⟩; rw [hx, hluv]; rfl
                obtain ⟨x, hx, hxv⟩ := ok_of_spec h; rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
              let hd : layer.Header (Frame U32) := ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes nh), bytes4, rq.tos⟩, 0#usize⟩
              have hheader : header_to rq v4.HEADER most4 (some (.V4 (core.num.U32.to_be_bytes nh))) = ok (.Now hd) := by
                rw [hhdr4]; exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig hlu hadd)
              rcases native_admit4 s rq src32 dst32 hinv.nowBelowMax cap hheader
                  (select_df4 (ipMem R MB) s.host rq entries pmtuView dst32) with
                  ⟨_, postponed, _, _⟩ | ready
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1) postponed)
                exact ⟨.Later,
                  { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                    now := fun _ h => nomatch h
                    later := fun _ => ipNativeRoutedInv_header_later_clause hinv hhf
                    never := fun _ h => nomatch h }⟩
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                    (IpEffect.header4_now (ipMem R MB) cap hheader ready))
                have hWrapCore := ipNativeEvolvedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq
                  httl_nz hsrc_ok hdst0 hdst_nlb hle_pay ready
                refine ⟨.Now hd, {
                  header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := fun hd' heq => by
                    injection heq with heq; subst heq
                    refine ⟨by simp [hd]; omega, by simp [hd, RfcFormIpReading.ipMaxPacketLen],
                      rfl, by simp [hd, bytes4], rfl,
                      by simpa only [hdst_eq] using ⟨sa, nh, hsrc_eq, rfl, rfl, hConfHop⟩, ?_,
                      configured_headerRefusal_ok s hd.len⟩
                    intro now out _ hout_len
                    obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, _, hicmp_n, hbuilt,
                      henc, htot, _, huniq', hredir_n, hmkInv⟩ := hWrapCore now out (by simpa [hd] using hout_len)
                    obtain ⟨_, hinv', _⟩ := ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch hinv.paths hredir_n hmkInv
                    exact ⟨{ s with host := host_new }, out',
                      { q with paths := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new),
                               sent4 := q.sent4 ++ [(host_new.now.val, dg)] },
                      hwrap, hlen, hdrop, hnow_new, by simp [hicmp_n], rfl, rfl, rfl,
                      persistentPathsAfterWrap4_clean6,
                      by simpa only [hdst_eq] using ⟨dg, _, hbuilt, henc, htot, huniq', rfl⟩, hinv'⟩
                  later := fun h => (nomatch h), never := fun _ h => nomatch h }⟩
      by_cases hs0 : src32.val / 2 ^ 24 = 0
      · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
        by_cases hinit : boot4 = true
        · have hboot : rq.initializing = true ∧ rq.protocol.val = 17 ∧ src32.val = 0 ∧ dst32.val = 4294967295 := by
            simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit
            exact ⟨hi, by rw [hp]; unfold UDP; rfl, by rw [hs]; rfl, by rw [hd]; rfl⟩
          have hinit4 : initialization4 rq src32 dst32 = ok true := by
            unfold initialization4; simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit; simp [hi, hp, hs, hd]
          obtain ⟨hopOpt, hConfHop, hnh4at⟩ := configured (takenSender4_of_zero hs0) (own_source4_of_zero hs0)
          exact hbody4 hopOpt (Or.inl ⟨hs0, hboot⟩) hConfHop (.lookup (Or.inl heq0) hnh4at) fun r hr =>
            (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.unspecified hdst_eq hsrc_eq httl4ne hs24 heq0 hinit4 hr)
        · have hinitf : initialization4 rq src32 dst32 = ok false := by
            unfold initialization4; simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            by_cases hi : rq.initializing = true
            · by_cases hp : rq.protocol = UDP
              · by_cases hs : src32 = 0#u32
                · by_cases hd : dst32 = core.num.U32.MAX
                  · exact absurd ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ hinit
                  · simp [hi, hp, hs, hd]
                · simp [hi, hp, hs]
              · simp [hi, hp]
            · simp [hi]
          exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.unspecifiedRefused hdst_eq hsrc_eq httl4ne hs24 heq0 hinitf))
            (fun _ _ ⟨dg, hb⟩ => by
              have hsrc_v : dg.header.src.toNat = src32.val := by
                have h1 : dg.header.src = addr4 (wire sa.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.src_eq
                rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
              have hdst_v : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.dst_eq
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
              have hmb := hb.may_send.2.1
              rcases hmb with ⟨_, hhold⟩ | ⟨hinit', hsz', hdb', hpr'⟩
              · have hntn := hhold.1; unfold v4IsThisNetwork at hntn; rw [hsrc_v] at hntn; exact hntn (by omega)
              · apply hinit; simp only [boot4, Bool.and_eq_true, decide_eq_true_eq]
                have hpr_eq : dg.header.protocol.toNat = rq.protocol.val := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.fields.protocol_eq
                refine ⟨⟨⟨by simpa [sendOf, RfcFormIpReading.ipSendOf] using hinit',
                  UScalar.eq_of_val_eq (by unfold UDP; rw [← hpr_eq]; exact hpr')⟩,
                  UScalar.eq_of_val_eq (by rw [← hsrc_v]; exact hsz')⟩,
                  UScalar.eq_of_val_eq (by unfold v4IsLimitedBroadcast at hdb'; rw [← hdst_v]; simpa [core.num.U32.MAX, U32.rMax] using hdb')⟩)
      · have hne0 : s24 ≠ 0#u32 := fun h => hs0 (by rw [← hs24v, h]; rfl)
        by_cases hheld : e4.any (fun e => e.address == src32) = true
        · obtain ⟨hopOpt, hConfHop, hnh4at⟩ := configured (takenSender4_of_held hheld) (own_source4_of_any hinv.addr4 hheld)
          have hhop4 : IpEffect.Hop4 (ipMem R MB) s.host s24 src32 dst32 rq.tos hopOpt := by
            rcases hl4 : s.host.last4 with ⟨lastDst, lastHop⟩
            cases lastHop with
            | none => exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4])) hnh4at
            | some nh0 =>
              by_cases hhit : lastDst = dst32
              · subst hhit
                have hr4_nil : r4 = [] := by
                  by_contra hr4_ne
                  have hnone := hinv.routeCache.last4_empty hr4_ne
                  rw [hl4] at hnone; cases hnone
                obtain ⟨hred_f, hhop_eq⟩ := hinv.last4 dst32 nh0 hl4
                have hheld_dec : e4.any (fun e => decide (e.address = src32)) = true := by
                  simpa [beq_iff_eq] using hheld
                have hred_none : redirOf s.host = none := by simp [redirOf, hred_f]
                have hhop_eq' : hopOpt = some nh0 := by
                  rw [hr4_nil, senderHop4_empty, hred_none] at hConfHop
                  exact hConfHop.trans (hhop_eq src32 rq.tos hs0 hheld_dec)
                rw [hhop_eq']
                exact .cached hne0 (by simp only [IpEffect.cachedHop4, hl4, ↓reduceIte])
              · exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4, hhit, ↓reduceIte])) hnh4at
          exact hbody4 hopOpt (Or.inr ⟨hs0, .inl hheld⟩) hConfHop hhop4 (fun _ route =>
            (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.held hdst_eq hsrc_eq httl4ne hs24 hne0 (by rw [hholds4, hheld]) route))
        · have hheld_f : e4.any (fun e => e.address == src32) = false := Bool.eq_false_iff.mpr hheld
          cases is : takenSender4 c e4 r4 s.host.now src32 with
          | true =>
            obtain ⟨_, hConfHop, hnh4at⟩ := hinv.sender_lookup4 src32 dst32 rq.tos (.inl is)
            have rows : r4 ≠ [] := by rintro rfl; rw [takenSender4_nil] at is; cases is
            have noCache : IpEffect.cachedHop4 s.host.last4 dst32 = none := by
              have empty := hinv.routeCache.last4_empty rows
              rcases h : s.host.last4 with ⟨_, hop⟩
              rw [h] at empty
              simp [IpEffect.cachedHop4, show hop = none from empty]
            exact hbody4 _ (Or.inr ⟨hs0, .inr is⟩) hConfHop (.lookup (.inr noCache) hnh4at) fun _ route =>
              hinv.header_taken4 hsrc_eq hdst_eq httl4ne hs24 hne0 is route
          | false =>
          exact mkArg (hinv.header_unsent4 hsrc_eq hdst_eq httl4ne hs24 hne0 (by rw [hholds4, hheld_f]) is)
            (fun _ _ ⟨dg, hb⟩ => by
              have hdg_src : dg.header.src.toNat = src32.val := by
                have h1 : dg.header.src = addr4 (wire sa.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.src_eq
                rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
              rcases hb.may_send.2.1 with ⟨hown, _⟩ | ⟨_, hs00, _⟩
              · simp only [hostAddresses, hostOf_local4, hdg_src, List.any_eq_true, beq_iff_eq] at hown
                obtain ⟨e, he, heq⟩ := hown
                have hval_eq := natBytes4_inj src32.val e.address.val (u32_lt _) (u32_lt _) heq
                apply hheld; simp only [List.any_eq_true, beq_iff_eq]
                exact ⟨e, he, UScalar.eq_of_val_eq hval_eq.symm⟩
              · rw [hdg_src] at hs00; omega)

/-- Full `68..65535` IPv4 `Whole.Step` header specification on `IpNativeRoutedInv` when `r4 = []`. -/
theorem ipNativeRoutedInv_header_v4_rfc {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 [] r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, IpNativeRoutedHeaderRfcPost (times := times) c e4 e6 [] r6 g4 g6 s q rq o := by
  obtain ⟨o, hr⟩ := ipNativeEvolvedInv_header_v4_rfc hinv aged hdst_eq
  refine ⟨o, {
    header_eq := hr.header_eq
    now := fun hd ho => by
      obtain ⟨h1, h2, h3, hwrap, hunsent⟩ := hr.now hd ho
      refine ⟨h1, h2, h3, fun now t out hclk hout => ?_, hunsent⟩
      obtain ⟨s', out', e, q', hw, hl, hd', hst, hnr, hb, ha, hu, hdw, ht, hnow', hre, hag, hinv'⟩ :=
        hwrap now t out hclk hout
      have hclean6 : IpNativeStaticRoutes6Clean r6 q.paths → IpNativeStaticRoutes6Clean r6 q'.paths := by
        intro hc
        cases e with
        | send4 t0 cl req res frs u =>
          have hreq : req = sendOf rq (wire (out.val.drop hd.len.val)) := by
            simp only [Whole.whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Whole.FromTransport.send.injEq] at ha
            simpa only [wire_drop] using ha
          subst hreq
          obtain ⟨paths', hsf⟩ := Whole.step_send4_facts hst
          have hpeq : q'.paths = paths' := congrArg Whole.State.paths hsf.state_eq
          rw [hpeq]
          cases res with
          | sent hop wire4 =>
            obtain ⟨_, _, dg, hsendable, _⟩ := hsf.send
            have hcache := hsendable.2.2.1
            have hfv4 : (sendKey (sendOf rq (wire (out.val.drop hd.len.val)))).ipv6 = false := by
              simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
            exact hc.of_subset_routes fun e0 he0 => by
              rcases hcache.2.2.2.1 e0 he0 with hwas | hsame
              · left; exact hwas
              · right; rw [hsame]; exact hfv4
          | refused =>
            rw [hsf.hands_link] at hdw; simp [Whole.whole, Machines.Rfc.ofSteps] at hdw
          | localError =>
            exact absurd rfl hsf.not_local_error
        | send6 t0 req frs u =>
          exfalso
          have hreq : req = sendOf rq (wire (out.val.drop hd.len.val)) := by
            simp only [Whole.whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Whole.FromTransport.send.injEq] at ha
            simpa only [wire_drop] using ha
          subst hreq
          obtain ⟨_, _, hsf6⟩ := Whole.step_send6_facts hst
          have h16 := hsf6.ipv6
          simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] at h16
        | _ => simp [Whole.whole, Machines.Rfc.ofSteps] at ha
      exact ⟨s', out', e, q', hw, hl, hd', hst, hnr, hb, ha, hu, hdw, ht, hnow', hre, hag, hclean6, hinv'⟩
    later := hr.later
    never := hr.never }⟩

/-- Full `68..65535` IPv6 `header` specification on `IpNativeRoutedInv` for
arbitrary live static routes `r4`/`r6` under `Last6Fresh r6 s`. -/
theorem ipNativeRoutedInv_header_v6 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hFresh : Last6Fresh r6 s) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V6 da) :
    ∃ o, IpNativeRoutedHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o := by
  let sV6 : StackDriven.IpState R MB := { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
  let qV6 : Whole.State := { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
  have hFreshV6 : Last6Fresh r6 sV6 := hFresh
  obtain ⟨o, hp⟩ := ipNativeEvolvedInv_header_v6 hinv.toEvolvedV6Only hFreshV6 aged hdst_eq
  have hhf : Host.header_for (ipMem R MB) s.host rq = ok o := by
    rw [← header_for_v6_eq_cleared s rq da hdst_eq]; exact hp.header_eq
  refine ⟨o, {
    header_eq := hhf, layer_header_eq := layer_header_of_host hhf
    now := fun hd ho => by
      obtain ⟨h1, h2, h3, h4, h5, h6, hwrapV6, _⟩ := hp.now hd ho
      refine ⟨h1, h2, h3, h4, h5, by simpa only [hdst_eq] using h6, ?_, configured_headerRefusal_ok s hd.len⟩
      intro now out hMono hout
      obtain ⟨sV6', out', qV6', hwrap0, hlen, hdrop, hnow0, _, _, _, _, hbuilt6, _⟩ :=
        hwrapV6 now out (by simpa only [hdst_eq] using hMono) hout
      simp only [hdst_eq] at h6 hbuilt6
      obtain ⟨sa, nh, hsrc_eq, hlen40, hnh, hConf⟩ := h6
      obtain ⟨sa', hsrc', hbuilt, hfit, _, _⟩ := hbuilt6
      have hsrc_same : sa' = sa := addresses.Address.V6.inj (hsrc'.symm.trans hsrc_eq); subst sa'
      have hw : fictionet_proto_ip.ipv6.write out
          { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
            hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
            destination := core.num.U128.from_be_bytes da } = ok (true, out') := by
        change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
          (ipMem R MB) sV6 now rq out = _ at hwrap0
        unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at hwrap0
        rw [call_time_eq, bind_ok] at hwrap0
        obtain ⟨eff', _, hwrap0⟩ := Library.bind_ok_inv hwrap0
        simp only [hsrc_eq, hdst_eq] at hwrap0
        obtain ⟨⟨host1, hl⟩, hstep1, hwrap0⟩ := Library.bind_ok_inv hwrap0
        have hhl : hl = rq.hop_limit.getD c.hop_limit := by
          cases hrl : rq.hop_limit with
          | none => simp only [hrl, ok.injEq, Prod.mk.injEq] at hstep1; rw [← hstep1.2, hinv.stored]; rfl
          | some x => simp only [hrl, ok.injEq, Prod.mk.injEq] at hstep1; rw [← hstep1.2]; rfl
        obtain ⟨host2, _, hwrap0⟩ := Library.bind_ok_inv hwrap0
        obtain ⟨⟨h3, out1⟩, hw6, hok⟩ := Library.bind_ok_inv hwrap0
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hok)
        rw [hhl] at hw6
        unfold wrap6 at hw6
        simp only [lift, bind_ok] at hw6
        obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
        obtain ⟨⟨b, out2⟩, hwr, hok2⟩ := Library.bind_ok_inv hw6
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hok2)
        have hout40 : 40 ≤ out.length := by rw [hout, hlen40]; change 40 ≤ 40 + rq.payload.val; omega
        have hout_le : out.length - 40 ≤ 65535 := by
          have hmtu_hi : c.mtu.val ≤ 65535 := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).2
          have hle65 : out.length ≤ 65575 := by
            rw [← hlen]
            exact Nat.le_trans hfit (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hinv.pmax.mtu6_le (by omega)))
          omega
        let og6 : fictionet_proto_ip.ipv6.Outgoing :=
          { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
            hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
            destination := core.num.U128.from_be_bytes da }
        obtain ⟨⟨b3, out3⟩, hwr3, hb3, _⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok out og6 hout40 hout_le (by show 0 < 2 ^ 20; decide))
        have hbt : b = true := (Prod.mk.inj (Library.ok_inj (hwr.symm.trans hwr3))).1.trans hb3
        rw [hbt] at hwr; exact hwr
      obtain ⟨host_new, hwrap, hnow_new, hicmp_n, hfresh_new, hinv_new⟩ :=
        ipNativeEvolvedInv_wrap6_exact hinv (by simpa only [hdst_eq] using hMono) hsrc_eq hdst_eq hw
      let q' : Whole.State := { q with sent6 := q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] }
      have hinv' : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new } q' :=
        { hinv_new with pmax := hinv_new.pmax.frame rfl rfl rfl }
      exact ⟨{ s with host := host_new }, out', q', hwrap, hlen, hdrop, hnow_new, by simp [hicmp_n],
        rfl, rfl, rfl, id, by simpa only [hdst_eq] using ⟨sa, hsrc_eq, hbuilt, hfit, hfresh_new, rfl⟩, hinv'⟩
    later := fun hl => ipNativeRoutedInv_header_later_clause hinv (hl ▸ hhf)
    never := fun f hf => by
      have hnev := hp.never f hf
      simp only [NativeHeaderRefusal, hdst_eq] at hnev ⊢
      exact hnev }⟩

/-- Unconditional totality of `Host.header_for` on `IpNativeRoutedInv` across
the full `68..65535` device MTU range and arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeRoutedInv_header_totality {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (rq : IpSend U32 Unit) :
    ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o := by
  obtain ⟨_, _, qa, _, hinvA, hqaEq⟩ := hinv.age_step s.host.now.val hinv.agedLe le_rfl
  have hqa : qa.aged = s.host.now.val := by rw [hqaEq]
  cases hdst : rq.destination with
  | V4 da => obtain ⟨o, hp⟩ := ipNativeRoutedInv_header_v4 hinvA hqa hdst; exact ⟨o, hp.header_eq⟩
  | V6 da =>
    obtain ⟨o, hrun⟩ := ipNativeEvolvedInv_header_totality hinvA.toEvolvedV6Only rq
    exact ⟨o, by rw [← header_for_v6_eq_cleared s rq da hdst]; exact hrun⟩

end RoutedLiftHeaderInv

#print axioms IpNativeRoutedInv.toEvolvedV6Only
#print axioms header_for_v6_eq_cleared
#print axioms filter_v6_route_eq
#print axioms firstHop_v6_filter_iff
#print axioms ipNativeRoutedInv_header_v4
#print axioms ipNativeRoutedInv_header_v4_rfc
#print axioms ipNativeRoutedInv_header_v6
#print axioms ipNativeRoutedInv_header_totality

end StackGlue.Poll
