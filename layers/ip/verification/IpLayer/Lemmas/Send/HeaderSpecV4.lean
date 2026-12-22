import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Routes.AnyIp
import IpLayer.Lemmas.PmtuHeld
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.Send.Wrap4NoRoutes
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Initialization4
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Effect.Constants

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `header_any_ip4_oversize`, `header_ipv4_path_oversize`, `header_spec_v4`, `ipv6_built_bytes_ge`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem header4_oversize
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (src dst probe : U32)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (hop : Option fictionet_core.addresses.Address)
    (route : Host.header4 mem h { rq with payload := probe } src dst hop = ok (.Now hd))
    (most : U32) (cap : Host.payload_max4 mem h dst = ok most)
    (oversize : rq.payload > most) :
    Host.header4 mem h rq src dst hop = ok (.Never (.TooLarge most)) := by
  cases hop with
  | none =>
    have refused := IpEffect.header4_refused mem (send := { rq with payload := probe })
      (source := src) cap ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute)
    rw [route] at refused
    simp at refused
  | some _ =>
    exact IpEffect.header4_refused mem cap
      ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge oversize))

/-- A header `Host.header_any_ip4` gives for a probe of `probe` octets
refuses a payload over the destination's path limit. -/
theorem header_any_ip4_oversize
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (src dst probe : U32)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Host.header_any_ip4 mem h { rq with payload := probe } src dst = ok (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem h dst = ok most4)
    (oversize : rq.payload > most4) :
    Host.header_any_ip4 mem h rq src dst = ok (.Never (.TooLarge most4)) := by
  cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp route with
  | routed destinationTop notZero notLoopback found address header notBroadcast =>
    exact (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mpr
      (.routed destinationTop notZero notLoopback found address
        (header4_oversize mem h rq src dst probe hd _ header most4 cap oversize) notBroadcast)

/-- The IPv4 tail that gives a header for a probe of `probe` octets refuses a
payload over the destination's path limit. -/
private theorem route4_oversize
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (top src dst probe : U32)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : IpEffect.Route4 mem h { rq with payload := probe } top src dst (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem h dst = ok most4)
    (oversize : rq.payload > most4) :
    IpEffect.Route4 mem h rq top src dst (.Never (.TooLarge most4)) := by
  cases route with
  | routed destinationTop notZero notLoopback found address header =>
    exact .routed destinationTop notZero notLoopback found address
      (header4_oversize mem h rq src dst probe hd _ header most4 cap oversize)

/-- Two IPv4 addresses of the same field are the same. -/
private theorem v4_same {a : fictionet_core.addresses.Address} {x y : Std.Array U8 4#usize}
    (first : a = .V4 x) (second : a = .V4 y) : x = y := by
  rw [first, fictionet_core.addresses.Address.V4.injEq] at second
  exact second

/-- Once the native IPv4 header accepts the source and route, a payload
over the learned path limit is refused before packet construction. -/
theorem header_ipv4_path_oversize
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (probe : U32) (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Host.header_for mem s.host { rq with payload := probe } = ok (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem s.host (core.num.U32.from_be_bytes da) = ok most4)
    (oversize : rq.payload > most4) :
    Host.header_for mem s.host rq = ok (.Never (.TooLarge most4)) := by
  refine (IpEffect.header_for_effect mem _ _ _).mpr ?_
  cases (IpEffect.header_for_effect mem _ _ _).mp route with
  | unspecified destination source ttl sourceTop zero initialization route =>
    obtain rfl := v4_same destination hdst
    obtain rfl := v4_same source hsrc
    rw [IpEffect.initialization4_eq] at initialization
    exact .unspecified hdst hsrc ttl sourceTop zero
      (by rw [IpEffect.initialization4_eq]; exact initialization)
      (route4_oversize mem s.host rq _ _ _ probe hd route most4 cap oversize)
  | held destination source ttl sourceTop assigned holds route =>
    obtain rfl := v4_same destination hdst
    obtain rfl := v4_same source hsrc
    exact .held hdst hsrc ttl sourceTop assigned holds
      (route4_oversize mem s.host rq _ _ _ probe hd route most4 cap oversize)
  | anyIp destination source ttl sourceTop assigned holds ours header =>
    obtain rfl := v4_same destination hdst
    obtain rfl := v4_same source hsrc
    exact .anyIp hdst hsrc ttl sourceTop assigned holds ours
      (header_any_ip4_oversize mem s.host rq _ _ probe hd header most4 cap oversize)
  | v6 destination _ _ => cases destination.symm.trans hdst
  | v6Refused destination _ => cases destination.symm.trans hdst

theorem header_ipv4_ready
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (accepted : Host.header_for mem s.host rq = ok (.Now hd)) :
    IpEffect.Ready4 mem s.host rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) := by
  cases (IpEffect.header_for_effect mem _ _ _).mp accepted with
  | unspecified destination source _ _ _ _ route | held destination source _ _ _ _ route =>
    obtain rfl := v4_same destination hdst
    obtain rfl := v4_same source hsrc
    cases route with
    | routed _ _ _ _ _ header => exact IpEffect.header4_ready mem header
  | anyIp destination source _ _ _ _ _ run =>
    obtain rfl := v4_same destination hdst
    obtain rfl := v4_same source hsrc
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp run with
    | routed _ _ _ _ _ header => exact IpEffect.header4_ready mem header
  | v6 destination _ _ => cases destination.symm.trans hdst
  | v6Refused destination _ => cases destination.symm.trans hdst

/-- The tuple and Identification read back from the emitted header agree
with the generation that advanced, or the output was atomic. -/
private theorem wrapped4_history
    {before after : id4.Identifications} {clock : U64} {t previous mdl : Nat}
    {history : List (Nat × Nat × Ipv4Datagram)} {d : Ipv4Datagram} {id : U16}
    {tuple : id4.Tuple} {df : Bool}
    (valid : IpLayerId4.Valid before)
    (saved : Ipv4IdHistory U64.max previous (IpLayerId4.windows before) history)
    (time : t = clock.val) (later : previous ≤ t) (early : clock.val < U64.max) (alive : 0 < mdl)
    (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = IpLayerId4.key tuple)
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ after = before) ∨
      ∃ (lifetime : U64) (issued : Nat), lifetime.val = mdl ∧
        IpLayerId4.Issue before after tuple clock lifetime id issued) :
    IpLayerId4.Valid after ∧ Ipv4IdHistory U64.max clock.val (IpLayerId4.windows after)
      (history ++ [(t, mdl, d)]) := by
  subst t
  have current := saved.advance later
  rcases selected with ⟨set, rfl⟩ | ⟨lifetime, issued, rfl, issue⟩
  · exact ⟨valid, current.append_atomic _ alive (atomic set)⟩
  · have equality : d.header.identification = id.bv := BitVec.eq_of_toNat_eq read
    obtain ⟨held, written, lasts, keeps⟩ := issue.written
    refine ⟨issue.valid, current.issue early issue.positive issue.bounded alive
      (equality.trans issue.identification) (by rw [key]; exact written)
      (le_trans (min_le_left _ _) lasts) ?_ ?_ ?_⟩
    · rw [key]; exact keeps
    · rw [key]; exact issue.increment
    · rw [key]; exact issue.other

/-- When the size and route permit a send, only an unavailable
identification can postpone it. -/
private theorem admit4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (src dst : U32)
    {address : Option fictionet_core.addresses.Address} {most : U32}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (safe : h.now.val < U64.max) (limit : Host.payload_max4 mem h dst = ok most)
    (header : header_to rq v4.HEADER most address = ok (.Now hd))
    {df : Bool} (selected : Host.send_df4 mem h rq.df_mode dst = ok (if df then Df.Set else Df.Clear)) :
    (∃ deadline, Host.header4 mem h rq src dst address = ok .Later ∧
      Host.send_df4 mem h rq.df_mode dst = ok .Clear ∧
      id4.Identifications.wait h.ident4 ⟨src, dst, rq.protocol⟩ h.now = ok (some deadline)) ∨
    IpEffect.Ready4 mem h rq src dst := by
  cases df with
  | true => exact Or.inr (Or.inl selected)
  | false =>
    change Host.send_df4 mem h rq.df_mode dst = ok .Clear at selected
    obtain ⟨result, wait⟩ := IpLayerId4.wait_total h.ident4 ⟨src, dst, rq.protocol⟩ h.now
      (by simpa [U64.max_eq] using safe)
    cases result with
    | none => exact Or.inr (Or.inr ⟨selected, wait⟩)
    | some deadline =>
      refine Or.inl ⟨deadline, ?_, selected, wait⟩
      unfold fictionet_layer_ip.Host.header4
      rw [limit, bind_ok, header, bind_ok]
      simp [bind_ok, selected, wait, core.option.Option.is_some]

/-- The clock can advance between admission and wrap. An expired floor lock
then removes the need for an identification. -/
private theorem allocation4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (src dst : U32)
    (ready : IpEffect.Ready4 mem h rq src dst)
    (valid : IpLayerId4.Valid h.ident4) (oldSafe : h.now.val < U64.max)
    (eff : U64) (safe : eff.val < U64.max) (later : h.now.val ≤ eff.val)
    {df : Bool} (selected : Host.send_df4 mem { h with now := eff } rq.df_mode dst =
      ok (if df then Df.Set else Df.Clear))
    {life : U64} (duration : Host.identification_lifetime mem h = ok life)
    (bounded : life.val = max 120000 (max 1 h.config.reassembly_timeout_ms.val))
    (half : life.val ≤ U64.max / 2) (timed : IpLayerId4.TableAt h.ident4 h.now.val) :
    ∃ (id : U16) (after : id4.Identifications),
      let tuple : id4.Tuple := ⟨src, dst, rq.protocol⟩
      if df then id = 0#u16 ∧ after = h.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime mem h = ok lifetime ∧
        lifetime.val = max 120000 (max 1 h.config.reassembly_timeout_ms.val) ∧
        id4.Identifications.take h.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue h.ident4 after tuple eff lifetime id issued := by
  cases df with
  | true => exact ⟨0#u16, h.ident4, rfl, rfl⟩
  | false =>
    rcases ready with set | ⟨_, wait⟩
    · exact False.elim (IpEffect.send_df4_not_cleared mem later set selected)
    obtain ⟨id, after, issued, take, issue⟩ :=
      IpLayerId4.take_issued h.ident4 ⟨src, dst, rq.protocol⟩ h.now eff life
        (by simpa [U64.max_eq] using oldSafe) (by simpa [U64.max_eq] using safe)
        later wait valid half timed
    exact ⟨id, after, life, issued, duration, bounded, take, issue⟩

theorem header_spec_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (da : Std.Array U8 4#usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax.frame rfl rfl rfl
  have huniq_cur : Ipv4IdentificationUniqueEach q.sent4 := hinv.sent4Ids.unique
  let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
  have mkNever4Arg : ∀ (hbad : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor))
      (t : Nat),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none := by
    intro hbad t
    refine ⟨.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .arguments,
      ⟨fun pay hpay => ⟨⟨rfl, fun ⟨_, dg, _, hs, _⟩ => hbad pay hpay ⟨dg, hs.1⟩⟩,
          Or.inl ⟨rfl, hbad pay hpay⟩⟩, huniq_cur, rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  cases hsrc_eq : rq.source with
  | V6 sa =>
    have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
      (IpEffect.header_for_effect mem _ _ _).mpr (.mixed hdst_eq hsrc_eq)
    refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
    intro f hf; injection hf with hf; subst hf
    exact mkNever4Arg (fun _ _ ⟨_, hb⟩ => by
      have hlen := hb.2.1
      change (addrOf rq.source).length = 4 at hlen
      rw [hsrc_eq] at hlen
      change (wire sa.val).length = 4 at hlen
      rw [wire_length] at hlen
      have hsl : sa.val.length = 16 := by simp
      omega)
  | V4 sa =>
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    let ttl : U8 := rq.hop_limit.getD c.hop_limit
    have httl_cases : (rq.hop_limit = none ∧ ttl = c.hop_limit) ∨ rq.hop_limit = some ttl := by
      cases hhl : rq.hop_limit with
      | none => left; exact ⟨rfl, by simp [ttl, hhl]⟩
      | some h => right; simp [ttl, hhl]
    obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
    obtain ⟨most4, cap, most4Value⟩ := IpLayerPmtu.payload_max4_native mem s.host entries pmtuView dst32
    set e4slot := IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val dst32 with he4slot
    have hslotFloor : e4slot.mtu ≠ 0#u16 → 68 ≤ e4slot.mtu.val :=
      IpLayerPmtu.pathSlot4_floor entries _ dst32 (fun row hmem hne => (pmtuFloor row hmem hne).1)
    have hmost4_link : most4.val ≤ c.mtu.val - 20 := by
      rw [most4Value, hpmax.payload4]
      split <;> omega
    have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 := by
      rw [← IpLayerPmtu.limit_estimates4, pmtuRead, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_limit, most4Value,
        hpmax.payload4]
      have hlo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      by_cases holds : IpLayerPmtu.holds4 e4slot dst32 s.host.now s.host.config.path_mtu_expiry_ms.1
      · have h68 := hslotFloor holds.1
        simp only [← he4slot, holds, ↓reduceIte]
        omega
      · simp only [← he4slot, holds, ↓reduceIte]
        omega
    have currentLimit (pay : List UInt8) :
        Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
      unfold Whole.sendLimit4
      simp only [hostOf, RfcFormIpReading.ipHostOf, Bool.false_eq_true, ↓reduceIte,
        HostPaths.sendLimit, discovers, sendKey, sendOf, RfcFormIpReading.ipSendOf,
        hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
      exact cacheLimit
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    have httl4 : IpEffect.ttl4 s.host rq = ttl := by unfold IpEffect.ttl4; rw [hcfg]
    by_cases httl0 : ttl = 0#u8
    · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
        (IpEffect.header_for_effect mem _ _ _).mpr (.zeroTtl hdst_eq hsrc_eq (httl4.trans httl0))
      refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever4Arg (fun _ _ ⟨dg, hb⟩ => by
        have httl_v : dg.header.ttl.toNat = 0 := by
          have h1 : dg.header.ttl.toNat =
              (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
            simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.fields.ttl_eq
          have h2 : (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl = ttl.val := by
            rcases httl_cases with ⟨hnone, hteq⟩ | hsome
            · rw [hnone, hteq]; rfl
            · rw [hsome]; rfl
          rw [h1, h2, httl0]; rfl
        exact hb.may_send.1 httl_v)
    · have httl_nz : ttl.val ≠ 0 := fun e => httl0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have httl4ne : IpEffect.ttl4 s.host rq ≠ 0#u8 := fun e => httl0 (httl4.symm.trans e)
      obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      have hholds4 : Host.holds4 mem s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec mem s.host s4 hs4 hs4le src32)
        rw [hs4eq] at hrv; rw [hr, hrv]
        congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
      -- Helper for the common post-source-check IPv4 body (given `hop_eval` matching `hop4For`)
      have hbody4 :
          ((src32.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295) ∨
           (src32.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src32) = true)) →
          IpEffect.Hop4 mem s.host s24 src32 dst32 rq.tos (hop4For c e4 (redirOf s.host) src32 dst32 rq.tos) →
          (∀ r, IpEffect.Route4 mem s.host rq s24 src32 dst32 r → Host.header_for mem s.host rq = ok r) →
          HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
        intro hsrc_ok hhop hrun
        by_cases hdst0 : dst32.val / 2 ^ 24 = 0
        · have heq0 : d24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst0]; rfl)
          refine ⟨.Never .Arguments, {
            header_eq := hrun _ (.badDestination hd24 (Or.inl heq0)),
            now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun _ _ ⟨dg, hb⟩ => by
            have hdg_dst : dg.header.dst.toNat = dst32.val := by
              have h1 : dg.header.dst = addr4 (wire da.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.fields.dst_eq
              rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have hntn := hb.destination_not_this_network
            unfold v4IsThisNetwork at hntn
            rw [hdg_dst] at hntn; exact hntn (by omega))
        · have hne0 : d24 ≠ 0#u32 := by intro h; exact hdst0 (by rw [← hd24v, h]; rfl)
          -- RFC 1122 3.2.1.3(g): unconditional `127/8` destination refusal
          by_cases hdst_lb : dst32.val / 2 ^ 24 = 127
          · have heq127 : d24 = 127#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst_lb]; rfl)
            refine ⟨.Never .Arguments, {
                header_eq := hrun _ (.badDestination hd24 (Or.inr heq127)),
                now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun _ _ ⟨dg, hb⟩ => by
              have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.fields.dst_eq
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hnlb := hb.destination_not_loopback
              unfold v4IsLoopback at hnlb
              rw [hdg_dst] at hnlb; exact hnlb (by omega))
          have hdst_nlb : dst32.val / 2 ^ 24 ≠ 127 := hdst_lb
          have hne127 : d24 ≠ 127#u32 := by intro h; exact hdst_nlb (by rw [← hd24v, h]; rfl)
          have hfh4 := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
            src32 dst32 rq.tos
          cases hhop_case : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos with
          | none =>
            rw [hhop_case] at hhop hfh4
            refine ⟨.Never .NoRoute, {
              header_eq := hrun _ (.routed hd24 hne0 hne127 hhop .none
                (IpEffect.header4_refused mem cap ((IpEffect.header_to_effect _ _ _ _ _).mpr .noRoute))),
              now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
            intro f hf t; injection hf with hf; subst hf
            have hno (pay : List UInt8) : ¬ ∃ nh, FirstHop (hostOf c e4 e6 g4 g6) q.paths
                (sendKey (sendOf rq pay)) nh := by
              simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh4
            refine ⟨.send4Refused t t (RfcFormIpReading.ipRequestOf rq) .noRoute,
              ⟨fun pay _ => ⟨⟨rfl, fun ⟨nh, _, _, hs, _⟩ => hno pay ⟨nh, hs.2.1⟩⟩,
                  Or.inr (Or.inl ⟨rfl, hno pay⟩)⟩, huniq_cur, rfl⟩,
              rfl, rfl, rfl, rfl, rfl⟩
          | some nh =>
            rw [hhop_case] at hhop hfh4
            obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh4
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              refine ⟨.Never (.TooLarge most4), {
                header_eq := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                  (IpEffect.header4_refused mem cap ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge hbig)))),
                now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
              intro f hf t; injection hf with hf; subst hf
              have hfh_key (pay : List UInt8) : FirstHop (hostOf c e4 e6 g4 g6) q.paths
                  (sendKey (sendOf rq pay)) (natBytes 4 nh.val) := by
                simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                  RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh_nh
              have hno_fit (pay : List UInt8) (hpay : pay.length = rq.payload.val) : ¬ ∃ nh' dg' st'',
                  Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0 (sendOf rq pay)
                    nh' dg' st'' ∧
                  dg'.header.totalLength.toNat ≤ Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4
                    (sendOf rq pay) := by
                rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
                rw [currentLimit] at hfit
                obtain ⟨b, henc'⟩ := hbd'.fields.encodes
                have hpay' := hbd'.fields.payload_eq
                have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
                  have hmd := henc'.fields.meaning
                  unfold ipv4Meaning at hmd
                  dsimp only at hmd
                  split at hmd
                  · rename_i hcond
                    split at hmd
                    · cases hmd
                      have hbl : v4TotalLength b < 65536 := by
                        unfold v4TotalLength be16
                        have := IpLayerWire.beNat_lt b 2 2; omega
                      have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
                          v4TotalLength b - v4HeaderLen b := by simp [slice]
                      have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
                      omega
                    · cases hmd
                  · cases hmd
                have hpay_len : dg'.payload.length = rq.payload.val := by
                  dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'; rw [hpay', hpay]
                omega
              have hbuilt_disj (pay : List UInt8) (hpay : pay.length = rq.payload.val) :
                  (∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)) ∨
                  (20 + (sendOf rq pay).payload.length > 65535 ∧
                    ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0
                      { sendOf rq pay with payload := [] } dg (floorHeld := refusalFloor)) := by
                by_cases h65 : rq.payload.val ≤ 65515
                · left
                  have hbuf_max : 20 + pay.length ≤ Usize.max := by
                    rw [hpay]
                    have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 65535 ≤ Usize.max at h65u
                    omega
                  let buf := mkBuf 20 pay hbuf_max
                  obtain ⟨_, dg, hwb⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length, hpay]; omega)
                      (by rw [mkBuf_length, hpay]; omega)
                      httl_nz hsrc_ok hdst0 hdst_nlb refusalFloor
                  have hbuilt_buf := hwb.built
                  have hdrop_buf : wire (buf.val.drop 20) = pay := by
                    rw [wire_drop]; exact mkBuf_drop 20 _ _
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
                · right
                  have hgt65 : 20 + (sendOf rq pay).payload.length > 65535 := by
                    change 20 + pay.length > 65535
                    rw [hpay]; omega
                  refine ⟨hgt65, ?_⟩
                  have hbuf_max : 20 + ([] : List UInt8).length ≤ Usize.max := by
                    have h20u : (20#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 20 ≤ Usize.max at h20u
                    simpa using h20u
                  let buf := mkBuf 20 [] hbuf_max
                  obtain ⟨_, dg, hwb⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length]; simp)
                      (by rw [mkBuf_length]; simp)
                      httl_nz hsrc_ok hdst0 hdst_nlb refusalFloor
                  have hbuilt_buf := hwb.built
                  have hdrop_buf : wire (buf.val.drop 20) = [] := by
                    rw [wire_drop]; exact mkBuf_drop 20 [] hbuf_max
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
              refine ⟨.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .tooLarge,
                ⟨fun pay hpay => ⟨⟨rfl, hno_fit pay hpay⟩,
                    Or.inr (Or.inr ⟨rfl, hbuilt_disj pay hpay, ⟨natBytes 4 nh.val, hfh_key pay⟩⟩)⟩,
                  huniq_cur, rfl⟩,
                rfl, rfl, rfl, rfl, rfl⟩
            · have hle_pay : rq.payload.val ≤ c.mtu.val - 20 := by
                have : rq.payload.val ≤ most4.val := by scalar_tac
                omega
              have hhdr4 : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq
              obtain ⟨hlu, hluv⟩ := length_u32_ok 20#usize (by scalar_tac)
              let bytes4 : U32 := UScalar.ofNat (20 + rq.payload.val) (by change 20 + rq.payload.val ≤ 4294967295; omega)
              have hadd : (UScalar.cast .U32 20#usize : U32) + rq.payload = ok bytes4 := by
                have h : (UScalar.cast .U32 20#usize : U32) + rq.payload ⦃ x => x.val = 20 + rq.payload.val ⦄ := by
                  step as ⟨x, hx⟩; rw [hx, hluv]; rfl
                obtain ⟨x, hx, hxv⟩ := ok_of_spec h
                rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
              let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
                ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes nh), bytes4, rq.tos⟩, 0#usize⟩
              have hheader : header_to rq v4.HEADER most4 (some (.V4 (core.num.U32.to_be_bytes nh))) =
                  ok (.Now hd) := by
                rw [hhdr4]
                exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig hlu hadd)
              obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec mem s.host
              rcases admit4 mem s.host rq src32 dst32 hinv.nowBelowMax cap hheader
                  (select_df4 mem s.host rq entries pmtuView dst32) with
                  ⟨deadline, postponed, clear, wait⟩ | ready
              · have hhf : Host.header_for mem s.host rq = ok .Later :=
                  hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1) postponed)
                exact ⟨.Later, {
                  header_eq := hhf, now := (fun _ h => by cases h),
                  later := fun _ => header_spec_later mem s rq hhf hinv.owed, never := fun _ h => by cases h }⟩
              refine ⟨.Now hd, {
                header_eq := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                  (IpEffect.header4_now mem cap hheader ready)),
                now := ?_, later := (fun h => by cases h),
                never := fun _ h => by cases h }⟩
              intro hd' heq; injection heq with heq; subst heq
              refine ⟨by simp [hd]; omega, rfl, by simp [hd, bytes4], ?_, ?_⟩
              · intro now t out clock hout_len
                have hout_val : out.length = 20 + rq.payload.val := by simpa [hd] using hout_len
                have h20 : 20 ≤ out.length := by omega
                have hle_mtu : out.length ≤ c.mtu.val := by omega
                let eff := if callNow now > s.host.now then callNow now else s.host.now
                have effTime : eff.val = t := (ipEff_val now s.host.now).trans clock.symm
                have later : s.host.now.val ≤ t := by rw [clock]; exact Nat.le_max_right _ _
                have safe : eff.val < U64.max := by
                  have old := hinv.nowBelowMax
                  omega
                let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
                  dst32 eff s.host.config.path_mtu_expiry_ms.1
                obtain ⟨identification, after, allocation⟩ := allocation4 mem s.host rq src32 dst32
                  ready hinv.ident4Valid hinv.nowBelowMax eff safe (by omega)
                  (select_df4 mem { s.host with now := eff } rq entries pmtuView dst32)
                  duration bounded
                  (by
                    rw [bounded, hcfg]
                    have := hinv.timeoutHalf
                    have : 120000 ≤ U64.max / 2 := by simp [U64.max_eq]
                    omega)
                  hinv.ident4Clock
                rw [show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms by rw [hcfg]] at allocation
                obtain ⟨out', dg, hwb⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da out 0
                    hsrc_eq hdst_eq h20 (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
                obtain ⟨host_new, hw4⟩ :=
                  wrap4_no_routes mem c e4 e6 g4 g6 s q rq sa da now out out' hinv
                    entries pmtuView floorHeld rfl hsrc_eq hdst_eq hsrc_ok identification after
                    allocation hdst0 hwb.write_eq
                -- Choose `paths_fin` matching `redirOf host_new` (keeping or evicting redirect)!
                obtain ⟨paths_fin, hcache_fin, hpaths_fin, howedOk_fin⟩ :
                    ∃ paths_fin,
                      CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
                        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩
                        (natBytes 4 nh.val) paths_fin ∧
                      PathsInv c (redirOf host_new) paths_fin ∧
                      ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf host_new) f := by
                  rcases hw4.redir with hsame | ⟨rs, rd, rt, rg, hred_was, hred_now, hqnil, hne_r⟩
                  · exact ⟨paths', hcache', by rw [hsame]; exact hpaths',
                      fun f hf => by rw [hsame]; exact hinv.owedOk f hf⟩
                  · have hp_was : PathsInv c (some (rs, rd, rt, rg)) q.paths := by
                      rw [← hred_was]; exact hinv.paths
                    have hhop_was : hop4For c e4 (some (rs, rd, rt, rg)) src32 dst32 rq.tos = some nh := by
                      rw [← hred_was]; exact hhop_case
                    obtain ⟨_, paths_e, hcache_e, hpaths_e⟩ :=
                      firstHop4_of_hop4For_evict c e4 e6 g4 g6 rs rd rt rg q.paths hp_was
                        src32 dst32 rq.tos hne_r nh hhop_was
                    exact ⟨paths_e, hcache_e, by rw [hred_now]; exact hpaths_e,
                      fun f hf => by rw [hqnil] at hf; cases hf⟩
                let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s with host := host_new }
                let fr : StackBoundary.Frame :=
                  ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                have hkey_eq : sendKey (sendOf rq (wire (out.val.drop 20))) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                let keep4 := IpLayerPmtu.keep4At entries t s.host.config.path_mtu_expiry_ms.1
                have hheld : (q.pmtu4.keep keep4).floorHeld
                    (addr4 (sendOf rq (wire (out.val.drop 20))).destination) = floorHeld := by
                  simp only [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
                    ipWire_eq_wire]
                  rw [← u32_from_be_bytes_wire da, addr4_natBytes]
                  change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
                  unfold keep4
                  rw [IpLayerPmtu.estimates4_keep, pmtuRead,
                    ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans later), ← effTime,
                    ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]
                  rfl
                have hsendable : Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0
                    (sendOf rq (wire (out.val.drop 20))) (natBytes 4 nh.val) dg paths_fin floorHeld :=
                  ⟨hwb.built, hkey_eq ▸ hfh_nh, hkey_eq ▸ hcache_fin, fun h => by simp [hostOf, RfcFormIpReading.ipHostOf] at h⟩
                have hfit : dg.header.totalLength.toNat ≤
                    Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq (wire (out.val.drop 20))) := by
                  rw [currentLimit, hwb.total_length, hout_val]
                  have payloadFits : rq.payload.val ≤ most4.val := by scalar_tac
                  omega
                have time : t = host_new.now.val := clock.trans hw4.now_val.symm
                obtain ⟨valid, saved⟩ := wrapped4_history
                  (tuple := ⟨src32, dst32, rq.protocol⟩)
                  (df := (sendOf rq []).df4 floorHeld) (id := identification)
                  (mdl := (hostOf c e4 e6 g4 g6).mdl)
                  hinv.ident4Valid hinv.sent4Ids time later
                  (by have := hinv.nowBelowMax; have := hw4.now_val; omega)
                  (hostOf_mdl_pos c e4 e6 g4 g6) hwb.atomic hwb.key_eq
                  hwb.identification_eq hw4.identification
                have huniq' := saved.unique
                let q' : Whole.State :=
                  { q with paths := paths_fin, sent4 := q.sent4 ++ [(t, (hostOf c e4 e6 g4 g6).mdl, dg)] }
                have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                    (.send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent) q' := by
                  refine Whole.StepSend4Facts.step (paths := paths_fin)
                      { not_local_error := (by intro h; cases h),
                        send := ⟨keep4, fun i drop occupied =>
                            IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied,
                          dg, by rw [hheld]; exact hsendable, Or.inl ⟨hfit, rfl⟩⟩,
                        hands_link := ⟨rfl, by
                          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
                          exact ⟨hnh_eq, hwb.encodes, by simp [fr, hostOf, RfcFormIpReading.ipHostOf, hwb.length_eq, hle_mtu],
                            by simp [fr, hd, hwb.tos_eq]⟩⟩,
                        result_up := rfl, ident_unique := huniq', state_eq := rfl }
                have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
                  IpInvFrame.inv_frame hinv [.ident4, .last4, .now, .last4Until, .last6Until, .routes4, .routes6, .wantWake, .redirect4Src,
                        .redirect4Dst, .redirect4Tos, .redirect4Set, .redirect4Gw] [.paths, .sent4]
                      (by ip_frame_same [hw4.config, hw4.v4, hw4.v4_len, hw4.v6, hw4.v6_len,
                            hw4.last6, hw4.limit, hw4.limit4, hw4.icmp, hw4.payload_max,
                            hw4.routes4_len, hw4.routes6_len, hw4.groups4_len, hw4.groups6_len,
                            hw4.groups4, hw4.groups6, hw4.pmtu6, hw4.path_mtu_entries,
                            hw4.has_pmtu4, hw4.has_pmtu6, hw4.link_mtu6, hw4.acquiring4,
                            hw4.pmtu4, hw4.ident4_wake, hw4.six, hw4.address_limits])
                      (by ip_frame_same)
                      (by
                        ip_frame_rest
                        case last4 => exact hw4.last4
                        case last4Redir => exact hw4.last4_redir
                        case redirGateway =>
                          intro hset
                          have hset' : host_new.redirect4_set = true := hset
                          have hR : redirOf host_new = some (host_new.redirect4_src, host_new.redirect4_dst,
                              host_new.redirect4_tos, host_new.redirect4_gw) := by simp [redirOf, hset']
                          rcases hw4.redir with hsame | ⟨_, _, _, _, _, hred_now, _, _⟩
                          · rw [hsame] at hR; exact hinv.redir_usable _ _ _ _ hR
                          · rw [hred_now] at hR; cases hR
                        case redirStands =>
                          intro hset
                          have hset' : host_new.redirect4_set = true := hset
                          have hR : redirOf host_new = some (host_new.redirect4_src, host_new.redirect4_dst,
                              host_new.redirect4_tos, host_new.redirect4_gw) := by simp [redirOf, hset']
                          rcases hw4.redir with hsame | ⟨_, _, _, _, _, hred_now, _, _⟩
                          · rw [hsame] at hR
                            unfold redirOf at hR
                            cases hold : s.host.redirect4_set with
                            | false => rw [hold] at hR; cases hR
                            | true =>
                              simp only [hold, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hR
                              obtain ⟨hsrc, hdst, -, hgw⟩ := hR
                              have key := hinv.redirStands hold
                              rw [hsrc, hdst, hgw] at key
                              exact key
                          · rw [hred_now] at hR; cases hR
                        case owedOk => exact howedOk_fin
                        case limitLeNow =>
                          simp only [s', hw4.limit]; have := hinv.limitLeNow; have := hw4.now_val; omega
                        case agedLe =>
                          simp only [s', q']; have := hinv.agedLe; have := hw4.now_val; omega
                        case nowBelowMax =>
                          simp only [s']; have := hinv.nowBelowMax; have := hw4.now_val; omega
                        case paths => exact hpaths_fin
                        case ident4Valid => exact valid
                        case ident4Clock =>
                          have timed := hinv.ident4Clock.advance (later.trans time.le)
                          change IpLayerId4.TableAt host_new.ident4 host_new.now.val
                          rcases hw4.identification with ⟨_, same⟩ | ⟨_, _, _, issue⟩
                          · rw [same]
                            exact timed
                          · exact issue.tableAt timed
                        case ident4Deadline =>
                          simp only [s', hw4.ident4_wake]
                          exact hinv.ident4Deadline.trans (Nat.add_le_add_right (later.trans time.le) _)
                        case sent4Ids => exact saved
                        case pmtu =>
                          simp only [Pmtu6Related, IpLayerPmtu.Pmtu6View, s', q', hw4.pmtu6,
                            hw4.path_mtu_entries, hw4.has_pmtu6, hw4.config]
                          exact hinv.pmtu.withPaths hcache_fin.2.2.1)
                exact ⟨s', out', .send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent,
                  q', hw4.wrap_eq, hwb.length_eq, hwb.drop_eq, hstep, rfl, rfl, rfl, rfl, rfl, hw4.now_val, by simp [s', hw4.icmp], rfl, rfl, hinv'⟩
              · have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                intro t why
                refine ⟨.send4Unsent t 0 (RfcFormIpReading.ipRequestOf rq)
                    (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                  ⟨fun pay hpay => ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
                have hpay : pay.length = rq.payload.val := hpay
                dsimp only
                rw [RfcFormIpReading.ipRequestOf_send]
                have hbuf_max : 20 + pay.length ≤ Usize.max := by
                  rw [hpay]
                  have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                  change 65535 ≤ Usize.max at h65u
                  omega
                let buf := mkBuf 20 pay hbuf_max
                obtain ⟨_, dg, hwb⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                    (by rw [mkBuf_length, hpay]; omega)
                    (by rw [mkBuf_length, hpay]; omega)
                    httl_nz hsrc_ok hdst0 hdst_nlb
                have htot := hwb.total_length
                have hbuilt_buf := hwb.built
                have hdrop_buf : wire (buf.val.drop 20) = pay := by
                  rw [wire_drop]; exact mkBuf_drop 20 _ _
                rw [hdrop_buf] at hbuilt_buf
                have hkey_eq : sendKey (sendOf rq pay) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                have hby_eq : hd.requested.bytes.val = dg.header.totalLength.toNat := by
                  rw [htot, mkBuf_length, hpay]
                  simp [hd, bytes4]
                exact ⟨rfl, rfl, by rw [hnh_eq, hkey_eq]; exact hfh_nh, ⟨dg, hbuilt_buf, hby_eq, rfl⟩⟩
      -- Dispatch on `src32 / 2^24 = 0` vs `≠ 0`:
      have hnh4at : Host.next_hop4_for_at mem s.host src32 dst32 rq.tos s.host.now =
          ok (hop4For c e4 (redirOf s.host) src32 dst32 rq.tos) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (next_hop4_for_at_spec mem s.host s4 hs4 hs4le hinv.routes4Empty
          src32 dst32 rq.tos s.host.now (hinv.own_source4 _))
        rw [hcfg, hs4eq] at hrv; rw [hr, hrv]
      by_cases hs0 : src32.val / 2 ^ 24 = 0
      · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
        by_cases hinit : boot4 = true
        · have hboot : rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295 := by
            simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit
            refine ⟨hi, by rw [hp, IpEffect.UDP_eq]; rfl, by rw [hs]; rfl, by rw [hd]; rfl⟩
          have hinit4 : initialization4 rq src32 dst32 = ok true := by
            rw [IpEffect.initialization4_eq]; exact congrArg ok hinit
          exact hbody4 (Or.inl ⟨hs0, hboot⟩) (.lookup (.inl heq0) hnh4at) (fun _ route =>
            (IpEffect.header_for_effect mem _ _ _).mpr
              (.unspecified hdst_eq hsrc_eq httl4ne hs24 heq0 hinit4 route))
        · have hinit4 : initialization4 rq src32 dst32 = ok false := by
            rw [IpEffect.initialization4_eq]; exact congrArg ok (Bool.eq_false_iff.mpr hinit)
          have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
            (IpEffect.header_for_effect mem _ _ _).mpr
              (.unspecifiedRefused hdst_eq hsrc_eq httl4ne hs24 heq0 hinit4)
          refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun _ _ ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.fields.src_eq
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have htn : v4IsThisNetwork dg.header.src := by unfold v4IsThisNetwork; rw [hdg_src]; omega
            rcases hb.may_send.2.1 with ⟨_, hnt, _⟩ | ⟨hi, hs00, hlb, hp17⟩
            · exact hnt htn
            · have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
                    ipWire_eq_wire] using hb.fields.dst_eq
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hproto : dg.header.protocol.toNat = rq.protocol.val := by
                simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.fields.protocol_eq
              unfold v4IsLimitedBroadcast at hlb
              apply hinit
              simp only [boot4, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨hi, ?_⟩, ?_⟩, ?_⟩
              · rw [IpEffect.UDP_eq]; exact UScalar.eq_of_val_eq (by rw [← hproto, hp17]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_src, hs00]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_dst, hlb]; rfl))
      · have hne0 : s24 ≠ 0#u32 := by intro h; exact hs0 (by rw [← hs24v, h]; rfl)
        by_cases hheld : e4.any (fun e => e.address == src32) = true
        · have hhop4 : IpEffect.Hop4 mem s.host s24 src32 dst32 rq.tos
              (hop4For c e4 (redirOf s.host) src32 dst32 rq.tos) := by
            rcases hl4 : s.host.last4 with ⟨ld, lo⟩
            cases lo with
            | none => exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4])) hnh4at
            | some nh0 =>
              by_cases hhit : ld = dst32
              · subst hhit
                obtain ⟨hred_f, hhop_eq⟩ := hinv.last4 dst32 nh0 hl4
                have hheld_dec : e4.any (fun e => decide (e.address = src32)) = true := by
                  simpa [beq_iff_eq] using hheld
                have hred_none : redirOf s.host = none := by simp [redirOf, hred_f]
                rw [hred_none, hhop_eq src32 rq.tos hs0 hheld_dec]
                exact .cached hne0 (by simp only [IpEffect.cachedHop4, hl4, ↓reduceIte])
              · exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4, hhit, ↓reduceIte])) hnh4at
          exact hbody4 (Or.inr ⟨hs0, hheld⟩) hhop4 (fun _ route =>
            (IpEffect.header_for_effect mem _ _ _).mpr
              (.held hdst_eq hsrc_eq httl4ne hs24 hne0 (by rw [hholds4, hheld]) route))
        · have hheld_f : e4.any (fun e => e.address == src32) = false :=
            Bool.eq_false_iff.mpr hheld
          have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) :=
            (IpEffect.header_for_effect mem _ _ _).mpr
              (.unowned hdst_eq hsrc_eq httl4ne hs24 hne0 (by rw [hholds4, hheld_f])
                (hinv.none_taken4 src32))
          refine ⟨.Never .Arguments, { header_eq := hhf, now := (fun _ h => by cases h), later := (fun h => by cases h), never := ?_ }⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun _ _ ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.fields.src_eq
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            rcases hb.may_send.2.1 with ⟨hown, _⟩ | ⟨_, hs00, _⟩
            · simp only [hostAddresses, hostOf_local4, hdg_src, List.any_eq_true, beq_iff_eq] at hown
              obtain ⟨e, he, heq⟩ := hown
              have hval_eq := natBytes4_inj src32.val e.address.val (u32_lt _) (u32_lt _) heq
              apply hheld
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨e, he, UScalar.eq_of_val_eq hval_eq.symm⟩
            · rw [hdg_src] at hs00; omega)

theorem ipv6_built_bytes_ge (cfg : HostConfig) (req : Send) (fr : StackBoundary.Frame)
    (hbf : Ipv6Built cfg req fr) :
    40 + req.payload.length ≤ fr.bytes.length := by
  obtain ⟨pk, off, hbf6⟩ := hbf.fields
  have henc' := hbf6.encodes
  have htail' := hbf6.tail_upper
  have hbody' := hbf6.payload_eq
  have hmean := henc'.2.2.1
  have hbl := henc'.2.1
  have hoff_ge : 40 ≤ off :=
    (ipv6_encodes_tail_props _ pk fr.bytes req.protocol off henc' htail').off_ge
  have hbody_le : pk.body.length ≤ fr.bytes.length - off := by
    unfold ipv6Meaning at hmean
    have hcond : fr.bytes.length ≥ 40 ∧ fr.bytes.length ≥ 40 + v6PacketPayloadLength fr.bytes ∧
        v6Version fr.bytes = 6 := by
      by_contra hc; simp [hc] at hmean
    simp only [hcond, and_self, ↓reduceIte] at hmean
    cases hw' : (ipv6Walk (protocolConfig6 cfg) fr.bytes).result with
    | error e => simp [hw'] at hmean
    | ok t' =>
      simp only [hw', Option.some.injEq] at hmean
      have ht' : t' = .upper req.protocol off :=
        (congrArg Ipv6Packet.tail hmean).trans htail'
      subst ht'
      have hbeq : pk.body = slice fr.bytes off (40 + v6PacketPayloadLength fr.bytes - off) :=
        (congrArg Ipv6Packet.body hmean).symm
      rw [hbeq]; simp [slice, hbl]
  rw [hbody'] at hbody_le
  omega

end IpLayerSend
