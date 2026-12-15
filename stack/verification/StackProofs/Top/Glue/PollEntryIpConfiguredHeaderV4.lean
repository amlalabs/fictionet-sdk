import StackProofs.Top.Glue.PollEntryIpConfiguredWrap
import IpLayer.Top.Rfc.PreparedRefusal

/-! Exact configured IPv4 `header` / `wrap` / `headerRefusal` / `Later` / `Never`
specification on `IpConfiguredSendInv` with nonempty live static routes `r4`/`r6`
and exact native next-hop readback (`ConfiguredHop4`). Also defines the shared
`ConfiguredHeaderRefusal` and `ConfiguredHeaderPost` predicates used by both
IPv4 and IPv6 header proofs. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredHeaderV4

variable {R MB : Usize}

/-- Exact refusal cause for `Host.header_for = ok (.Never f)` against live
addresses, PMTU caches, and nonempty static routes `r4`/`r6`. -/
def ConfiguredHeaderRefusal
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit) (f : fictionet_interface_datagrams.SendRefusal) : Prop :=
  match rq.destination with
  | .V4 da =>
    let dst32 := core.num.U32.from_be_bytes da
    let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
    (f = .Arguments ∧ ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)) ∨
    (f = .NoRoute ∧ ∃ sa, rq.source = .V4 sa ∧
      ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now (core.num.U32.from_be_bytes sa) dst32 rq.tos none) ∨
    (∃ most4 : U32, f = .TooLarge most4 ∧ most4.val < rq.payload.val ∧
      q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 ∧
      ∃ sa nh, rq.source = .V4 sa ∧
        ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now (core.num.U32.from_be_bytes sa) dst32 rq.tos (some nh))
  | .V6 da =>
    let dst128 := core.num.U128.from_be_bytes da
    (f = .Arguments ∧ ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr) ∨
    (f = .NoRoute ∧ ConfiguredHop6 c e6 r6 s.host.now dst128 none) ∨
    (∃ most6 : U32, f = .TooLarge most6 ∧ most6.val < rq.payload.val ∧
      ∃ sa nh, rq.source = .V6 sa ∧
        ConfiguredHop6 c e6 r6 s.host.now dst128 (some nh) ∧
        most6.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
            ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩)))

/-- Full configured header/wrap/refusal/want-wake specification on
`IpConfiguredSendInv` with nonempty live static routes `r4`/`r6`. -/
structure ConfiguredHeaderPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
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
         ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now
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
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        s'.host.now.val = max (Machines.callTime now) s.host.now.val ∧
        s'.host.icmp.count = s.host.icmp.count ∧
        s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = q.owed ∧
        (match rq.destination with
         | .V4 _ =>
           ∃ dg, ∃ floorHeld : Bool,
             Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
             Ipv4Encodes dg (wire out'.val) ∧
             dg.header.totalLength.toNat = out'.length ∧
             Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q'.sent4 ∧
             q'.sent4 = q.sent4 ++ [(s'.host.now.val, dg)]
         | .V6 da =>
           ∃ sa, rq.source = .V6 sa ∧
             Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
               ⟨addrOf hd.requested.next_hop, wire out'.val, rq.tos.val⟩ ∧
             out'.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
               (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                 ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩) ∧
             IpSendLast6Fresh r6 s' ∧
             q'.sent6 = q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))]) ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
      ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s hd.len selected f = ok g ∧
        sendRefusalOf g = sendRefusalOf f)
  later : o = .Later → ∀ (now : U64) s',
    (ipLayer R MB).want s now rq = ok s' →
    IpEffect.RetryArmed s'.host (max (Machines.callTime now) s.host.now.val) ∧
    ∃ w, (ipLayer R MB).wake s' = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → ConfiguredHeaderRefusal c e4 e6 r4 r6 g4 g6 s q rq f

theorem configured_headerRefusal_ok (s : StackDriven.IpState R MB)
    (len : Usize) (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool) :
    ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s len selected f = ok g ∧
      sendRefusalOf g = sendRefusalOf f := by
  cases selected with
  | false => exact ⟨f, rfl, rfl⟩
  | true =>
    cases f with
    | TooLarge limit =>
      obtain ⟨payloadLimit, effect, _⟩ := prepared_size_refusal_rfc (ipMem R MB) s limit len
      exact ⟨.TooLarge payloadLimit, effect, rfl⟩
    | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩

theorem layer_header_of_host {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit} {o}
    (h : Host.header_for (ipMem R MB) s.host rq = ok o) :
    (ipLayer R MB).header s rq = ok (o, s) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (ipMem R MB) s rq = _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [h, bind_ok]

private theorem configured_wrapped4_history
    {before after : id4.Identifications} {clock : U64} {t previous mdl : Nat}
    {history : List (Nat × Ipv4Datagram)} {d : Ipv4Datagram} {id : U16}
    {tuple : id4.Tuple} {df : Bool}
    (valid : IpLayerId4.Valid before)
    (saved : Ipv4IdHistory mdl previous (IpLayerId4.windows before) history)
    (time : t = clock.val) (later : previous ≤ t)
    (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = IpLayerId4.key tuple)
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ after = before) ∨
      ∃ (lifetime : U64) (issued : Nat), lifetime.val = mdl ∧
        IpLayerId4.Issue before after tuple clock lifetime id issued) :
    IpLayerId4.Valid after ∧ Ipv4IdHistory mdl clock.val (IpLayerId4.windows after)
      (history ++ [(t, d)]) := by
  subst t
  have current := saved.advance later
  rcases selected with ⟨set, rfl⟩ | ⟨lifetime, issued, rfl, issue⟩
  · exact ⟨valid, current.append_atomic _ (atomic set)⟩
  · have equality : d.header.identification = id.bv := BitVec.eq_of_toNat_eq read
    refine ⟨issue.valid, current.issue issue.positive issue.bounded
      (equality.trans issue.identification) (by rw [key]; exact issue.written)
      (by rw [key]; exact issue.increment) (by rw [key]; exact issue.other)⟩

private theorem configured_admit4
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    {address : Option addresses.Address} {most : U32} {hd : layer.Header (Frame U32)}
    (safe : h.host.now.val < U64.max) (limit : Host.payload_max4 (ipMem R MB) h.host dst = ok most)
    (header : header_to rq v4.HEADER most address = ok (.Now hd))
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok (if df then Df.Set else Df.Clear)) :
    (∃ deadline, Host.header4 (ipMem R MB) h.host rq src dst address = ok .Later ∧
      Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear ∧
      id4.Identifications.wait h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now = ok (some deadline)) ∨
    IpEffect.Ready4 (ipMem R MB) h.host rq src dst := by
  cases df with
  | true => exact Or.inr (Or.inl selected)
  | false =>
    change Host.send_df4 (ipMem R MB) h.host rq.df_mode dst = ok .Clear at selected
    obtain ⟨result, wait⟩ := IpLayerId4.wait_total h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now
      (by simpa [U64.max_eq] using safe)
    cases result with
    | none => exact Or.inr (Or.inr ⟨selected, wait⟩)
    | some deadline =>
      refine Or.inl ⟨deadline, ?_, selected, wait⟩
      unfold fictionet_layer_ip.Host.header4; rw [limit, bind_ok, header, bind_ok]
      simp [bind_ok, selected, wait, core.option.Option.is_some]

private theorem configured_allocation4
    (h : StackDriven.IpState R MB) (rq : IpSend U32 Unit) (src dst : U32)
    (ready : IpEffect.Ready4 (ipMem R MB) h.host rq src dst)
    (valid : IpLayerId4.Valid h.host.ident4) (oldSafe : h.host.now.val < U64.max)
    (eff : U64) (safe : eff.val < U64.max) (later : h.host.now.val ≤ eff.val)
    {df : Bool} (selected : Host.send_df4 (ipMem R MB) { h.host with now := eff } rq.df_mode dst =
      ok (if df then Df.Set else Df.Clear))
    {life : U64} (duration : Host.identification_lifetime (ipMem R MB) h.host = ok life)
    (bounded : life.val = max 120000 (max 1 h.host.config.reassembly_timeout_ms.val))
    (timed : IpLayerId4.TableAt h.host.ident4 h.host.now.val life.val) :
    ∃ (id : U16) (after : id4.Identifications),
      let tuple : id4.Tuple := ⟨src, dst, rq.protocol⟩
      if df then id = 0#u16 ∧ after = h.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) h.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 h.host.config.reassembly_timeout_ms.val) ∧
        id4.Identifications.take h.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue h.host.ident4 after tuple eff lifetime id issued := by
  cases df with
  | true => exact ⟨0#u16, h.host.ident4, rfl, rfl⟩
  | false =>
    rcases ready with set | ⟨_, wait⟩
    · exact False.elim (IpEffect.send_df4_not_cleared (ipMem R MB) later set selected)
    obtain ⟨id, after, issued, take, issue⟩ :=
      IpLayerId4.take_issued h.host.ident4 ⟨src, dst, rq.protocol⟩ h.host.now eff life
        (by simpa [U64.max_eq] using oldSafe) (by simpa [U64.max_eq] using safe)
        later wait valid timed
    exact ⟨id, after, life, issued, duration, bounded, take, issue⟩

/-- Complete IPv4 `header` / `wrap` / `headerRefusal` / `Later` / `Never`
specification on `IpConfiguredSendInv` with nonempty live static routes `r4`/`r6`. -/
theorem ipConfiguredSendInv_header_v4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
  have mkArg : ∀ (hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never .Arguments))
      (hbad : ∀ pay : List UInt8, pay.length = rq.payload.val →
        ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)),
      ∃ o, ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o := fun hhf hbad =>
    ⟨.Never .Arguments, {
      header_eq := hhf, layer_header_eq := layer_header_of_host hhf
      now := fun _ h => (nomatch h), later := fun h => nomatch h
      never := fun f hf => by
        injection hf with hf; subst hf
        simp only [ConfiguredHeaderRefusal, hdst_eq]
        exact Or.inl ⟨trivial, hbad⟩ }⟩
  cases hsrc_eq : rq.source with
  | V6 sa =>
    exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr (.mixed hdst_eq hsrc_eq))
      (fun _ _ ⟨_, hb⟩ => by
        have hlen : (addrOf rq.source).length = 4 := hb.2.1
        rw [hsrc_eq] at hlen; change (wire sa.val).length = 4 at hlen
        rw [wire_length] at hlen; have : sa.val.length = 16 := by simp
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
    have hmost4_link : most4.val ≤ c.mtu.val - 20 := by
      rw [most4Value, hinv.pmax.payload4]; split <;> omega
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
            have h1 : dg.header.ttl.toNat =
                (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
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
      obtain ⟨hopOpt, hConfHop, hnh4at⟩ := hinv.next_hop4_lookup src32 dst32 rq.tos s.host.now
      have hbody4 :
          ((src32.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295) ∨
           (src32.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src32) = true)) →
          IpEffect.Hop4 (ipMem R MB) s.host s24 src32 dst32 rq.tos hopOpt →
          (∀ r, IpEffect.Route4 (ipMem R MB) s.host rq s24 src32 dst32 r →
            Host.header_for (ipMem R MB) s.host rq = ok r) →
          ∃ o, ConfiguredHeaderPost c e4 e6 r4 r6 g4 g6 s q rq o := by
        intro hsrc_ok hhop hrun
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
            refine ⟨.Never .NoRoute, {
              header_eq := hhf, layer_header_eq := layer_header_of_host hhf
              now := fun _ h => (nomatch h), later := fun h => nomatch h
              never := fun f hf => by
                injection hf with hf; subst hf
                simp only [ConfiguredHeaderRefusal, hdst_eq]
                exact Or.inr (Or.inl ⟨trivial, sa, hsrc_eq, hConfHop⟩) }⟩
          | some nh =>
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                (IpEffect.header4_refused (ipMem R MB) cap ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge hbig))))
              refine ⟨.Never (.TooLarge most4), {
                header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                now := fun _ h => (nomatch h), later := fun h => nomatch h
                never := fun f hf => by
                  injection hf with hf; subst hf
                  simp only [ConfiguredHeaderRefusal, hdst_eq]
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
                obtain ⟨x, hx, hxv⟩ := ok_of_spec h
                rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
              let hd : layer.Header (Frame U32) :=
                ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes nh), bytes4, rq.tos⟩, 0#usize⟩
              have hheader : header_to rq v4.HEADER most4 (some (.V4 (core.num.U32.to_be_bytes nh))) = ok (.Now hd) := by
                rw [hhdr4]; exact (IpEffect.header_to_effect _ _ _ _ _).mpr (.now hbig hlu hadd)
              obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec (ipMem R MB) s.host
              rcases configured_admit4 s rq src32 dst32 hinv.nowBelowMax cap hheader
                  (select_df4 (ipMem R MB) s.host rq entries pmtuView dst32) with
                  ⟨_, postponed, _, _⟩ | ready
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1) postponed)
                exact ⟨.Later, {
                  header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := fun _ h => nomatch h
                  later := fun _ now s' hwant =>
                    by simpa [Machines.callTime] using header_spec_later (ipMem R MB) s rq hhf hinv.owed now s' hwant
                  never := fun _ h => nomatch h }⟩
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                  (IpEffect.header4_now (ipMem R MB) cap hheader ready))
                refine ⟨.Now hd, {
                  header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := ?_, later := fun h => (nomatch h), never := fun _ h => nomatch h }⟩
                intro hd' heq; injection heq with heq; subst heq
                refine ⟨by simp [hd]; omega, by simp [hd, RfcFormIpReading.ipMaxPacketLen],
                  rfl, by simp [hd, bytes4], rfl,
                  by simpa only [hdst_eq] using ⟨sa, nh, hsrc_eq, rfl, rfl, hConfHop⟩, ?_,
                  configured_headerRefusal_ok s hd.len⟩
                intro now out _ hout_len
                have hout_val : out.length = 20 + rq.payload.val := by simpa [hd] using hout_len
                let eff := if callNow now > s.host.now then callNow now else s.host.now
                have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
                  simpa [eff, Machines.callTime] using ipEff_val now s.host.now
                have hlater : s.host.now.val ≤ eff.val := by omega
                have hsafe : eff.val < U64.max := by
                  have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
                let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
                  dst32 eff s.host.config.path_mtu_expiry_ms.1
                obtain ⟨identification, after, allocation⟩ := configured_allocation4 s rq src32 dst32
                  ready hinv.ident4Valid hinv.nowBelowMax eff hsafe hlater
                  (select_df4 (ipMem R MB) { s.host with now := eff } rq entries pmtuView dst32)
                  duration bounded (by rw [bounded, hcfg]; exact hinv.ident4Clock)
                rw [show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms by rw [hcfg]] at allocation
                obtain ⟨out', dg, hwb⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da out 0
                    hsrc_eq hdst_eq (by omega) (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
                obtain ⟨host_new, hwrap, hnow_new, hcfg_n, hv4_n, hv4l_n, hv6_n, hv6l_n,
                    hr4_n, hr4l_n, hr6_n, hr6l_n, hg4_n, hg4l_n, hg6_n, hg6l_n, _, _,
                    hicmp_n, hpmax_n, hlim_n, hlim4_n, hpm6_n, hpme_n, hhp4_n, hhp6_n, hlm6_n, hpm4_n,
                    hidw_n, hsix_n, hacq_n, hid_sel, hcache_n, hl4r_n, hredir_n⟩ :=
                  ipConfiguredSendInv_wrap4_exact hinv entries pmtuView floorHeld rfl hsrc_eq hdst_eq
                    hsrc_ok identification after allocation hwb.write_eq
                have hnow_eff : host_new.now.val = eff.val := by rw [hnow_new, heff_val]
                obtain ⟨hvalid', hsaved'⟩ := configured_wrapped4_history
                  (tuple := ⟨src32, dst32, rq.protocol⟩) (df := (sendOf rq []).df4 floorHeld) (id := identification)
                  hinv.ident4Valid hinv.sent4Ids rfl (by omega) hwb.atomic hwb.key_eq hwb.identification_eq hid_sel
                let paths_fin : HostPaths :=
                  if host_new.redirect4_set = s.host.redirect4_set then q.paths
                  else { q.paths with routes := [] }
                have hpaths_fin : PathsInv c (redirOf host_new) paths_fin := by
                  rcases hredir_n with hsame | ⟨_, _, _, _, _, hred_none, _, _⟩
                  · have hb : host_new.redirect4_set = s.host.redirect4_set := by
                      unfold redirOf at hsame
                      cases h1 : host_new.redirect4_set <;> cases h2 : s.host.redirect4_set <;> simp_all
                    simp only [paths_fin, hb, ↓reduceIte]; rw [hsame]; exact hinv.paths
                  · have hrf : host_new.redirect4_set = false := by
                      cases h1 : host_new.redirect4_set <;> simp [redirOf, h1] at hred_none ⊢
                    have hsf : s.host.redirect4_set = true := by
                      cases h1 : s.host.redirect4_set <;> simp [redirOf, h1] at *
                    simp only [paths_fin, hrf, hsf, Bool.false_eq_true, ↓reduceIte, hred_none]
                    exact ⟨hinv.paths.1, hinv.paths.2.1, (fun _ hm => nomatch hm),
                      fun _ _ _ _ hr => nomatch hr⟩
                have howedOk6_fin : r6 = [] → ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
                    OwedFrameOk c e4 e6 g4 g6 (redirOf host_new) f := by
                  intro hr6 f hf hne
                  rcases hredir_n with hsame | ⟨_, _, _, _, _, _, hqnil, _⟩
                  · rw [hsame]; exact hinv.owedOk6 hr6 f hf hne
                  · rw [hqnil] at hf; cases hf
                have hpmtu_paths_eq : paths_fin.paths = q.paths.paths := by
                  dsimp only [paths_fin]; split_ifs <;> rfl
                let q' : Whole.State := { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }
                let s' : StackDriven.IpState R MB := { s with host := host_new }
                have hinv' : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q' := {
                  memLaws := hinv.memLaws, cfgEq := hcfg_n.trans hcfg, cfgOk := hinv.cfgOk
                  pmax := {
                    payload4 := by show host_new.payload_max.1.val = _; rw [hpmax_n]; exact hinv.pmax.payload4
                    payload6 := by show host_new.payload_max.2.val = _; rw [hpmax_n]; exact hinv.pmax.payload6
                    mtu6_eq := by
                      show (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 host_new
                      simp only [IpLayerPmtu.hostMtu6, hlm6_n, hcfg_n]; exact hinv.pmax.mtu6_eq
                    mtu6_floor := hinv.pmax.mtu6_floor, mtu6_le := hinv.pmax.mtu6_le }
                  addr4 := by rw [hv4_n, hv4l_n]; exact hinv.addr4
                  addr6 := by rw [hv6_n, hv6l_n]; exact hinv.addr6
                  groups4Len := by show host_new.groups4_len.val ≤ 8; rw [hg4l_n]; exact hinv.groups4Len
                  groups4Take := by show host_new.groups4.val.take host_new.groups4_len.val = g4; rw [hg4_n, hg4l_n]; exact hinv.groups4Take
                  groups6Len := by show host_new.groups6_len.val ≤ 8; rw [hg6l_n]; exact hinv.groups6Len
                  groups6Take := by show host_new.groups6.val.take host_new.groups6_len.val = g6; rw [hg6_n, hg6l_n]; exact hinv.groups6Take
                  cache := hcache_n, last4Redir := hl4r_n
                  redirGateway := fun hset => by
                    have hset' : host_new.redirect4_set = true := hset
                    have hR : redirOf host_new = some (host_new.redirect4_src, host_new.redirect4_dst,
                        host_new.redirect4_tos, host_new.redirect4_gw) := by simp [redirOf, hset']
                    rcases hredir_n with hsame | ⟨_, _, _, _, _, hnone, _, _⟩
                    · rw [hsame] at hR
                      have hset0 : s.host.redirect4_set = true := by
                        cases h1 : s.host.redirect4_set <;> simp [redirOf, h1] at hR ⊢
                      have hgw_eq : host_new.redirect4_gw = s.host.redirect4_gw := by
                        simp only [redirOf, hset0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hR
                        exact hR.2.2.2.symm
                      rw [hgw_eq]; exact hinv.redirGateway hset0
                    · rw [hnone] at hR; cases hR
                  reasm := hinv.reasm
                  owed := by show Owes (ipMem R MB) host_new.icmp q.owed; rw [hicmp_n]; exact hinv.owed
                  icmpCountHalf := by show host_new.icmp.count.val + host_new.icmp.count.val ≤ Usize.max; rw [hicmp_n]; exact hinv.icmpCountHalf
                  icmpSizeMtu := by show c.mtu.val ≤ host_new.icmp.size.val; rw [hicmp_n]; exact hinv.icmpSizeMtu
                  icmpSizeMax := by show host_new.icmp.size.val ≤ 65535; rw [hicmp_n]; exact hinv.icmpSizeMax
                  owedWire := hinv.owedWire, owedOk6 := howedOk6_fin
                  limit := by show LimitInv host_new.limit q.errors6; rw [hlim_n]; exact hinv.limit
                  limit4 := by show host_new.limit4.tokens.val ≤ 10; rw [hlim4_n]; exact hinv.limit4
                  limitLeNow := by show host_new.limit.last.val ≤ host_new.now.val; rw [hlim_n, hnow_eff]; exact hinv.limitLeNow.trans hlater
                  nowBelowMax := by show host_new.now.val < U64.max; rw [hnow_eff]; exact hsafe
                  paths := hpaths_fin, ident4Valid := hvalid'
                  ident4Clock := by
                    have htimed := hinv.ident4Clock.advance
                      (by show s.host.now.val ≤ host_new.now.val; rw [hnow_eff]; exact hlater)
                    rcases hid_sel with ⟨_, hsame⟩ | ⟨life', _, hmdl, hissue⟩
                    · rw [hsame]; exact htimed
                    · change life'.val = (hostOf c e4 e6 g4 g6).mdl at hmdl
                      rw [← hmdl] at htimed ⊢; exact hissue.tableAt htimed
                  ident4Deadline := by
                    show host_new.ident4_wake.val ≤ host_new.now.val + (hostOf c e4 e6 g4 g6).mdl
                    rw [hidw_n, hnow_eff]; exact hinv.ident4Deadline.trans (Nat.add_le_add_right hlater _)
                  sent4Ids := hsaved', heldNone := hinv.heldNone, anyIpOff := hinv.anyIpOff
                  routes4Len := by show host_new.routes4_len.val ≤ 8; rw [hr4l_n]; exact hinv.routes4Len
                  routes4Take := by show liveRoutes4 s' = r4; simp only [liveRoutes4, s', hr4_n, hr4l_n]; exact hinv.routes4Take
                  routes6Len := by show host_new.routes6_len.val ≤ 8; rw [hr6l_n]; exact hinv.routes6Len
                  routes6Take := by show liveRoutes6 s' = r6; simp only [liveRoutes6, s', hr6_n, hr6l_n]; exact hinv.routes6Take
                  expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min
                  agedLe := by show q.aged ≤ host_new.now.val; rw [hnow_eff]; exact hinv.agedLe.trans hlater
                  slotsFrozen := hinv.slotsFrozen
                  ringFrozen := by show q.ring = host_new.icmp.count.val; rw [hicmp_n]; exact hinv.ringFrozen
                  dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
                  sound := hinv.sound, v4Live := hinv.v4Live
                  pmtu := by
                    show Pmtu6Related (ipMem R MB) host_new q.pmtu6Slots c.mtu.val q.aged paths_fin.paths
                    rw [hpmtu_paths_eq]
                    simpa only [Pmtu6Related, IpLayerPmtu.Pmtu6View, hpm6_n, hpme_n, hhp6_n, hcfg_n] using hinv.pmtu
                  pmtu4 := by
                    show Pmtu4Related (ipMem R MB) host_new q.aged q.pmtu4
                    simpa only [Pmtu4Related, IpLayerPmtu.Pmtu4View, hpm4_n, hpme_n, hhp4_n, hcfg_n] using hinv.pmtu4
                  acquiring4 := by show q.acquiring4 = _; rw [hacq_n]; exact hinv.acquiring4
                  sixLen := by show host_new.six.len.val ≤ 8; rw [hsix_n]; exact hinv.sixLen
                  six := by show SixRel host_new.six e6 c.gateway6 q.six; rw [hsix_n]; exact hinv.six
                  sixValid := by rw [hsix_n]; exact hinv.sixValid, holdNone := hinv.holdNone }
                refine ⟨s', out', q', hwrap, hwb.length_eq, hwb.drop_eq, hnow_new,
                  by simp [s', hicmp_n], rfl, rfl, rfl, ?_, hinv'⟩
                simpa only [hdst_eq] using
                  ⟨dg, floorHeld, hwb.built, hwb.encodes, by rw [hwb.total_length, hwb.length_eq], hsaved'.unique, rfl⟩
      by_cases hs0 : src32.val / 2 ^ 24 = 0
      · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
        by_cases hinit : boot4 = true
        · have hboot : rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295 := by
            simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit
            exact ⟨hi, by rw [hp]; unfold UDP; rfl, by rw [hs]; rfl, by rw [hd]; rfl⟩
          have hinit4 : initialization4 rq src32 dst32 = ok true := by
            rw [IpEffect.initialization4_eq]; exact congrArg ok hinit
          exact hbody4 (Or.inl ⟨hs0, hboot⟩) (.lookup (.inl heq0) hnh4at) (fun _ route =>
            (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.unspecified hdst_eq hsrc_eq httl4ne hs24 heq0 hinit4 route))
        · have hinit4 : initialization4 rq src32 dst32 = ok false := by
            rw [IpEffect.initialization4_eq]; exact congrArg ok (Bool.eq_false_iff.mpr hinit)
          exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.unspecifiedRefused hdst_eq hsrc_eq httl4ne hs24 heq0 hinit4))
            (fun _ _ ⟨dg, hb⟩ => by
              have hdg_src : dg.header.src.toNat = src32.val := by
                have h1 : dg.header.src = addr4 (wire sa.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.src_eq
                rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
              have htn : v4IsThisNetwork dg.header.src := by unfold v4IsThisNetwork; rw [hdg_src]; omega
              rcases hb.may_send.2.1 with ⟨_, hnt, _⟩ | ⟨hi, hs00, hlb, hp17⟩
              · exact hnt htn
              · have hdg_dst : dg.header.dst.toNat = dst32.val := by
                  have h1 : dg.header.dst = addr4 (wire da.val) := by
                    simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire] using hb.fields.dst_eq
                  rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1; exact congrArg BitVec.toNat h1
                have hproto : dg.header.protocol.toNat = rq.protocol.val := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.fields.protocol_eq
                unfold v4IsLimitedBroadcast at hlb
                apply hinit; simp only [boot4, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨⟨hi, by unfold UDP; exact UScalar.eq_of_val_eq (by rw [← hproto, hp17]; rfl)⟩,
                  UScalar.eq_of_val_eq (by rw [← hdg_src, hs00]; rfl)⟩,
                  UScalar.eq_of_val_eq (by rw [← hdg_dst, hlb]; rfl)⟩)
      · have hne0 : s24 ≠ 0#u32 := fun h => hs0 (by rw [← hs24v, h]; rfl)
        by_cases hheld : e4.any (fun e => e.address == src32) = true
        · have hhop4 : IpEffect.Hop4 (ipMem R MB) s.host s24 src32 dst32 rq.tos hopOpt := by
            rcases hl4 : s.host.last4 with ⟨ld, lo⟩
            cases lo with
            | none => exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4])) hnh4at
            | some nh0 =>
              by_cases hhit : ld = dst32
              · subst hhit
                obtain ⟨hr4_nil, hred_f, hhop_eq⟩ := hinv.cache.last4Cache dst32 nh0 hl4
                have hheld_dec : e4.any (fun e => decide (e.address = src32)) = true := by
                  simpa [beq_iff_eq] using hheld
                have hred_none : redirOf s.host = none := by simp [redirOf, hred_f]
                have hhop_eq' : hopOpt = some nh0 := by
                  rw [hr4_nil, configuredHop4_empty, hred_none] at hConfHop
                  exact hConfHop.trans (hhop_eq src32 rq.tos hs0 hheld_dec)
                rw [hhop_eq']
                exact .cached hne0 (by simp only [IpEffect.cachedHop4, hl4, ↓reduceIte])
              · exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4, hhit, ↓reduceIte])) hnh4at
          exact hbody4 (Or.inr ⟨hs0, hheld⟩) hhop4 (fun _ route =>
            (IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.held hdst_eq hsrc_eq httl4ne hs24 hne0 (by rw [hholds4, hheld]) route))
        · have hheld_f : e4.any (fun e => e.address == src32) = false := Bool.eq_false_iff.mpr hheld
          exact mkArg ((IpEffect.header_for_effect (ipMem R MB) _ _ _).mpr
              (.unowned hdst_eq hsrc_eq httl4ne hs24 hne0 (by rw [hholds4, hheld_f])
                (IpLayerAnyIpOff.any_ip_ours4_off (ipMem R MB) s.host src32 (by rw [hcfg]; exact hinv.anyIpOff))))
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

end ConfiguredHeaderV4

#print axioms configured_headerRefusal_ok
#print axioms layer_header_of_host
#print axioms ipConfiguredSendInv_header_v4

end StackGlue.Poll
