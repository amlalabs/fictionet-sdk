import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV4Aux

/-! Full native `68..65535` IPv4 `header` / `wrap` / `headerRefusal` / `Later` /
`Never` specification on `IpNativeEvolvedInv`:
1. `ipNativeEvolvedInv_header_v4`: exact `IpNativeHeaderPost` across the entire
   `68..65535` link MTU range with arbitrary live static routes `r4`/`r6` (zero
   `Last6Fresh` premise);
2. `ipNativeEvolvedInv_header_v4_rfc`: exact `IpNativeHeaderRfcPost` (`Whole.Step`
   events `.send4`, `.send4Unsent`, `.send4Refused`) across the entire `68..65535`
   link MTU range when `r4 = []`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderV4

variable {R MB : Usize}

/-- Combined native `68..65535` IPv4 `header` specification on `IpNativeEvolvedInv`:
produces `IpNativeHeaderPost` for arbitrary live static routes `r4`/`r6`, plus
`IpNativeHeaderRfcPost` (`Whole.Step` events) whenever `r4 = []`. -/
theorem ipNativeEvolvedInv_header_v4_both {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, IpNativeHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o ∧
      (r4 = [] → IpNativeHeaderRfcPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.stored
  have huniq_cur : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q.sent4 :=
    hinv.sent4Ids.unique
  let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
  have mkArg : ∀ (hhf : Host.header_for (ipMem R MB) s.host rq = ok (.Never .Arguments))
      (hbad : ∀ pay : List UInt8, pay.length = rq.payload.val →
        ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)),
      ∃ o, IpNativeHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o ∧
        (r4 = [] → IpNativeHeaderRfcPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o) := fun hhf hbad =>
    ⟨.Never .Arguments,
      { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
        now := fun _ h => (nomatch h), later := fun h => nomatch h
        never := fun f hf => by
          injection hf with hf; subst hf
          simp only [NativeHeaderRefusal, hdst_eq]; exact Or.inl ⟨trivial, hbad⟩ },
      fun _ =>
      { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
        never := fun f hf t => by
          injection hf with hf; subst hf
          exact ⟨.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .arguments,
            ⟨fun pay hpay => ⟨⟨rfl, fun ⟨_, dg, _, hs, _⟩ => hbad pay hpay ⟨dg, hs.1⟩⟩,
                Or.inl ⟨rfl, hbad pay hpay⟩⟩, huniq_cur, rfl⟩,
            by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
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
    obtain ⟨entries, pmtuView, pmtuRead, pmtuFloor, pmtuTimes⟩ := hinv.pmtu4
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
    have currentLimit (pay : List UInt8) :
        Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
      have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6) (sendKey (sendOf rq pay)) = c.mtu.val := by
        rw [sendLimit_hostOf]
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
      have hdst : addr4 (sendOf rq pay).destination = dst32.bv := by
        simp only [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
        rw [← u32_from_be_bytes_wire da, addr4_natBytes]
      unfold Whole.sendLimit4
      have hdisc : (hostOf c e4 e6 g4 g6).discover4 = false := rfl
      rw [hdisc, ite_eq_right (by decide), hsend, hdst, cacheLimit]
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
      have asIs (empty : r4 = []) : sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq = hostOf c e4 e6 g4 g6 :=
        sendHost_of_none (by rw [empty]; exact senderOf_nil4 hdst_eq)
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
          ∃ o, IpNativeHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o ∧
            (r4 = [] → IpNativeHeaderRfcPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o) := by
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
            refine ⟨.Never .NoRoute,
              { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                now := fun _ h => (nomatch h), later := fun h => nomatch h
                never := fun f hf => by
                  injection hf with hf; subst hf
                  simp only [NativeHeaderRefusal, hdst_eq]
                  exact Or.inr (Or.inl ⟨trivial, sa, hsrc_eq, hConfHop⟩) },
              fun hr4nil =>
              { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
                never := fun f hf t => by
                  injection hf with hf; subst hf
                  have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                    src32 dst32 rq.tos
                  have hnone : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos = none := by
                    rw [hr4nil, senderHop4_empty] at hConfHop; exact hConfHop.symm
                  rw [hnone] at hfh4
                  have hno (pay : List UInt8) : ¬ ∃ nh, FirstHop (hostOf c e4 e6 g4 g6) q.paths
                      (sendKey (sendOf rq pay)) nh := by
                    simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh4
                  exact ⟨.send4Refused t t (RfcFormIpReading.ipRequestOf rq) .noRoute,
                    ⟨fun pay _ => ⟨⟨rfl, fun ⟨nh, _, _, hs, _⟩ => hno pay ⟨nh, hs.2.1⟩⟩,
                        Or.inr (Or.inl ⟨rfl, hno pay⟩)⟩, huniq_cur, rfl⟩,
                    by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
          | some nh =>
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                (IpEffect.header4_refused (ipMem R MB) cap ((IpEffect.header_to_effect _ _ _ _ _).mpr (.tooLarge hbig))))
              refine ⟨.Never (.TooLarge most4),
                { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                  now := fun _ h => (nomatch h), later := fun h => nomatch h
                  never := fun f hf => by
                    injection hf with hf; subst hf
                    simp only [NativeHeaderRefusal, hdst_eq]
                    exact Or.inr (Or.inr ⟨most4, rfl, hgt, cacheLimit, sa, nh, hsrc_eq, hConfHop⟩) },
                fun hr4nil =>
                { header_eq := hhf, now := fun _ h => (nomatch h), later := fun h => nomatch h
                  never := fun f hf t => by
                    injection hf with hf; subst hf
                    have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                      src32 dst32 rq.tos
                    have hsome : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos = some nh := by
                      rw [hr4nil, senderHop4_empty] at hConfHop; exact hConfHop.symm
                    rw [hsome] at hfh4
                    have hfh_key (pay : List UInt8) : FirstHop (hostOf c e4 e6 g4 g6) q.paths
                        (sendKey (sendOf rq pay)) (natBytes 4 nh.val) := by
                      simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh4.1
                    have hno_fit (pay : List UInt8) (hpay : pay.length = rq.payload.val) : ¬ ∃ nh' dg' st'',
                        Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0 (sendOf rq pay) nh' dg' st'' ∧
                        dg'.header.totalLength.toNat ≤ Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq pay) := by
                      rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
                      rw [currentLimit] at hfit
                      obtain ⟨b, henc'⟩ := hbd'.fields.encodes
                      have hpay' := hbd'.fields.payload_eq
                      have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
                        have hmd := henc'.fields.meaning
                        unfold ipv4Meaning at hmd; dsimp only at hmd
                        split at hmd
                        · split at hmd
                          · cases hmd
                            have hbl : v4TotalLength b < 65536 := by
                              unfold v4TotalLength be16; have := IpLayerWire.beNat_lt b 2 2; omega
                            have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
                                v4TotalLength b - v4HeaderLen b := by simp [slice]
                            have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
                            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]; omega
                          · cases hmd
                        · cases hmd
                      have hpay_len : dg'.payload.length = rq.payload.val := by
                        dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'; rw [hpay', hpay]
                      omega
                    have hbuilt_disj (pay : List UInt8) (hpay : pay.length = rq.payload.val) :
                        (∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)) ∨
                        (20 + (sendOf rq pay).payload.length > 65535 ∧
                          ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0
                            { sendOf rq pay with payload := [] } dg (floorHeld := refusalFloor)) := by
                      by_cases h65 : rq.payload.val ≤ 65515
                      · left
                        have hbuf_max : 20 + pay.length ≤ Usize.max := by
                          rw [hpay]; have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                          change 65535 ≤ Usize.max at h65u; omega
                        let buf := mkBuf 20 pay hbuf_max
                        obtain ⟨_, dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da buf 0
                          hsrc_eq hdst_eq (by rw [mkBuf_length, hpay]; omega) (by rw [mkBuf_length, hpay]; omega)
                          httl_nz hsrc_ok hdst0 hdst_nlb refusalFloor
                        have hbuilt_buf := hwb.built
                        rw [show wire (buf.val.drop 20) = pay by rw [wire_drop]; exact mkBuf_drop 20 _ _] at hbuilt_buf
                        exact ⟨dg, hbuilt_buf⟩
                      · right
                        refine ⟨by change 20 + pay.length > 65535; rw [hpay]; omega, ?_⟩
                        have hbuf_max : 20 + ([] : List UInt8).length ≤ Usize.max := by
                          have h20u : (20#usize : Usize).val ≤ Usize.max := by scalar_tac
                          change 20 ≤ Usize.max at h20u; simpa using h20u
                        let buf := mkBuf 20 [] hbuf_max
                        obtain ⟨_, dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da buf 0
                          hsrc_eq hdst_eq (by rw [mkBuf_length]; simp) (by rw [mkBuf_length]; simp)
                          httl_nz hsrc_ok hdst0 hdst_nlb refusalFloor
                        have hbuilt_buf := hwb.built
                        rw [show wire (buf.val.drop 20) = [] by rw [wire_drop]; exact mkBuf_drop 20 [] hbuf_max] at hbuilt_buf
                        exact ⟨dg, hbuilt_buf⟩
                    exact ⟨.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .tooLarge,
                      ⟨fun pay hpay => ⟨⟨rfl, hno_fit pay hpay⟩,
                          Or.inr (Or.inr ⟨rfl, by have built := hbuilt_disj pay hpay; rw [asIs hr4nil] at built; exact built, ⟨natBytes 4 nh.val, hfh_key pay⟩⟩)⟩,
                        huniq_cur, rfl⟩,
                      by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩ }⟩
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
              rcases native_admit4 s rq src32 dst32 hinv.nowBelowMax cap hheader
                  (select_df4 (ipMem R MB) s.host rq entries pmtuView dst32) with
                  ⟨_, postponed, _, _⟩ | ready
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1) postponed)
                exact ⟨.Later,
                  { header_eq := hhf, layer_header_eq := layer_header_of_host hhf
                    now := fun _ h => nomatch h
                    later := fun _ => ipNativeEvolvedInv_header_later_clause hinv hhf
                    never := fun _ h => nomatch h },
                  fun _ =>
                  { header_eq := hhf, now := fun _ h => nomatch h
                    later := fun _ => ipNativeEvolvedInv_header_later_clause hinv hhf
                    never := fun _ h => nomatch h }⟩
              · have hhf := hrun _ (.routed hd24 hne0 hne127 hhop (.some (addrOf_v4 nh).1)
                    (IpEffect.header4_now (ipMem R MB) cap hheader ready))
                have hWrapCore := ipNativeEvolvedInv_wrap4_core hinv pmtuView hsrc_eq hdst_eq
                  httl_nz hsrc_ok hdst0 hdst_nlb hle_pay ready
                refine ⟨.Now hd, ?_, ?_⟩
                · exact {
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
                      let paths_fin : HostPaths :=
                        if host_new.redirect4_set = s.host.redirect4_set then q.paths
                        else { q.paths with routes := [] }
                      have hpaths_fin : ConfiguredPaths c (redirOf host_new) paths_fin := by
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
                          exact ⟨hinv.paths.failed, hinv.paths.learned, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm),
                            fun _ _ _ _ hr => nomatch hr⟩
                      have hpmtu_eq : paths_fin.paths = q.paths.paths := by dsimp only [paths_fin]; split_ifs <;> rfl
                      exact ⟨{ s with host := host_new }, out',
                        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] },
                        hwrap, hlen, hdrop, hnow_new, by simp [hicmp_n], rfl, rfl, rfl,
                        by simpa only [hdst_eq] using ⟨dg, _, hbuilt, henc, htot, huniq', rfl⟩,
                        hmkInv paths_fin hpaths_fin hpmtu_eq⟩
                    later := fun h => (nomatch h), never := fun _ h => nomatch h }
                · intro hr4nil
                  have hhop_case : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos = some nh := by
                    rw [hr4nil, senderHop4_empty] at hConfHop; exact hConfHop.symm
                  have hfh4 := ConfiguredPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                    src32 dst32 rq.tos
                  rw [hhop_case] at hfh4
                  obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh4
                  have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                    simp [hd, addrOf, u32_to_be_bytes_wire]
                  exact {
                    header_eq := hhf
                    now := fun hd' heq => by
                      injection heq with heq; subst heq
                      refine ⟨by simp [hd]; omega, rfl, by simp [hd, bytes4], ?_, ?_⟩
                      · intro now t out hclock hout_len
                        have hout_val : out.length = 20 + rq.payload.val := by simpa [hd, bytes4] using hout_len
                        obtain ⟨host_new, out', dg, hwrap, hlen, hdrop, hnow_new, hnow_eff, _, hbuilt,
                          henc, htot, htos, huniq', hredir_n, hmkInv⟩ := hWrapCore now out hout_val
                        obtain ⟨paths_fin, hcache_fin, hpaths_fin⟩ :
                            ∃ paths_fin,
                              CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
                                ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩
                                (natBytes 4 nh.val) paths_fin ∧
                              ConfiguredPaths c (redirOf host_new) paths_fin := by
                          rcases hredir_n with hsame | ⟨rs, rd, rt, rg, hred_was, hred_now, _, hne_r⟩
                          · exact ⟨paths', hcache', by rw [hsame]; exact hpaths'⟩
                          · have hp_was : ConfiguredPaths c (some (rs, rd, rt, rg)) q.paths := by
                              rw [← hred_was]; exact hinv.paths
                            have hhop_was : hop4For c e4 (some (rs, rd, rt, rg)) src32 dst32 rq.tos = some nh := by
                              rw [← hred_was]; exact hhop_case
                            obtain ⟨_, paths_e, hcache_e, hpaths_e⟩ :=
                              ConfiguredPaths.firstHop4_evict c e4 e6 g4 g6 rs rd rt rg q.paths hp_was
                                src32 dst32 rq.tos hne_r nh hhop_was
                            exact ⟨paths_e, hcache_e, by rw [hred_now]; exact hpaths_e⟩
                        let fr : StackBoundary.Frame :=
                          ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                        have hkey_eq : sendKey (sendOf rq (wire (out.val.drop 20))) =
                            ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                          simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                            RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                        have ht_eq : t = host_new.now.val := hclock.trans hnow_new.symm
                        let eff := if callNow now > s.host.now then callNow now else s.host.now
                        have hlater : s.host.now.val ≤ t := by omega
                        let keep4 := IpLayerPmtu.keep4At entries t s.host.config.path_mtu_expiry_ms.1
                        have hheld : (q.pmtu4.keep keep4).floorHeld
                            (addr4 (sendOf rq (wire (out.val.drop 20))).destination) =
                            IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
                              dst32 eff s.host.config.path_mtu_expiry_ms.1 := by
                          simp only [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
                          rw [← u32_from_be_bytes_wire da, addr4_natBytes]
                          change (IpLayerPmtu.estimates4 (q.pmtu4.keep keep4)).floorHeld dst32.bv = _
                          unfold keep4
                          rw [IpLayerPmtu.estimates4_keep, pmtuRead,
                            ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans hlater),
                            show t = eff.val from ht_eq.trans hnow_eff,
                            ← IpLayerPmtu.ipv4CacheAt_eq_N, IpLayerPmtu.ipv4CacheAt_floorHeld]
                          rfl
                        have hsendable : Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0
                            (sendOf rq (wire (out.val.drop 20))) (natBytes 4 nh.val) dg paths_fin
                            (IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
                              dst32 eff s.host.config.path_mtu_expiry_ms.1) :=
                          ⟨by rw [asIs hr4nil] at hbuilt; exact hbuilt, hkey_eq ▸ hfh_nh, hkey_eq ▸ hcache_fin, fun h => by simp [hostOf, RfcFormIpReading.ipHostOf] at h⟩
                        have hfit : dg.header.totalLength.toNat ≤
                            Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq (wire (out.val.drop 20))) := by
                          rw [currentLimit, htot, hlen, hout_val]
                          have : rq.payload.val ≤ most4.val := by scalar_tac
                          omega
                        let q' : Whole.State := { q with paths := paths_fin, sent4 := q.sent4 ++ [(t, dg)] }
                        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                            (.send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent) q' :=
                          Whole.StepSend4Facts.step (paths := paths_fin)
                            { not_local_error := fun h => by cases h
                              send := ⟨keep4, fun i drop occupied =>
                                  IpLayerPmtu.keep4At_dropped pmtuRead pmtuTimes i drop occupied,
                                dg, by rw [hheld]; exact hsendable, Or.inl ⟨hfit, rfl⟩⟩
                              hands_link := ⟨rfl, by
                                simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
                                exact ⟨hnh_eq, henc, by simp [fr, hostOf, RfcFormIpReading.ipHostOf, hlen, hout_val]; omega,
                                  by simp [fr, hd, htos]⟩⟩
                              result_up := rfl, ident_unique := by rw [ht_eq]; exact huniq', state_eq := rfl }
                        refine ⟨{ s with host := host_new }, out',
                          .send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent,
                          q', hwrap, hlen, hdrop, hstep, by simp [Whole.Ev.Reconfig],
                          rfl, rfl, rfl, rfl, rfl, ht_eq.symm, rfl, rfl, ?_⟩
                        dsimp only [q']; rw [ht_eq]; exact hmkInv paths_fin hpaths_fin hcache_fin.2.2.1
                      · intro t why
                        refine ⟨.send4Unsent t 0 (RfcFormIpReading.ipRequestOf rq)
                            (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                          ⟨fun pay hpay => ?_, rfl⟩, by simp [Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
                        have hpay : pay.length = rq.payload.val := hpay
                        dsimp only; rw [RfcFormIpReading.ipRequestOf_send]
                        have hbuf_max : 20 + pay.length ≤ Usize.max := by
                          rw [hpay]; have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                          change 65535 ≤ Usize.max at h65u; omega
                        let buf := mkBuf 20 pay hbuf_max
                        obtain ⟨_, dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da buf 0
                          hsrc_eq hdst_eq (by rw [mkBuf_length, hpay]; omega) (by rw [mkBuf_length, hpay]; omega)
                          httl_nz hsrc_ok hdst0 hdst_nlb
                        have hbuilt_buf := hwb.built
                        rw [show wire (buf.val.drop 20) = pay by rw [wire_drop]; exact mkBuf_drop 20 _ _] at hbuilt_buf
                        have hkey_eq : sendKey (sendOf rq pay) =
                            ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                          simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                            RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                        exact ⟨rfl, rfl, by rw [hnh_eq, hkey_eq]; exact hfh_nh,
                          ⟨dg, by rw [asIs hr4nil] at hbuilt_buf; exact hbuilt_buf, by rw [hwb.total_length, mkBuf_length, hpay]; simp [hd, bytes4], rfl⟩⟩
                    later := fun h => (nomatch h), never := fun _ h => nomatch h }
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
          obtain ⟨hopOpt, hConfHop, hnh4at⟩ := configured (takenSender4_of_zero hs0) (own_source4_of_zero hs0)
          exact hbody4 hopOpt (Or.inl ⟨hs0, hboot⟩) hConfHop (.lookup (.inl heq0) hnh4at) (fun _ route =>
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
        · obtain ⟨hopOpt, hConfHop, hnh4at⟩ := configured (takenSender4_of_held hheld) (own_source4_of_any hinv.addr4 hheld)
          have hhop4 : IpEffect.Hop4 (ipMem R MB) s.host s24 src32 dst32 rq.tos hopOpt := by
            rcases hl4 : s.host.last4 with ⟨ld, lo⟩
            cases lo with
            | none => exact .lookup (.inr (by simp only [IpEffect.cachedHop4, hl4])) hnh4at
            | some nh0 =>
              by_cases hhit : ld = dst32
              · subst hhit
                have hr4_nil : r4 = [] := by
                  by_contra hne
                  have hnone := hinv.routeCache.last4_empty hne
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

/-- Full native `68..65535` IPv4 `header` / `wrap` / `headerRefusal` / `Later` /
`Never` specification on `IpNativeEvolvedInv` with arbitrary live static routes
`r4`/`r6` (zero `Last6Fresh` premise). -/
theorem ipNativeEvolvedInv_header_v4 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, IpNativeHeaderPost (times := times) c e4 e6 r4 r6 g4 g6 s q rq o :=
  let ⟨o, hp, _⟩ := ipNativeEvolvedInv_header_v4_both hinv aged hdst_eq
  ⟨o, hp⟩

/-- Full native `68..65535` IPv4 `Whole.Step` header specification on
`IpNativeEvolvedInv` when `r4 = []`. -/
theorem ipNativeEvolvedInv_header_v4_rfc {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 [] r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hdst_eq : rq.destination = .V4 da) :
    ∃ o, IpNativeHeaderRfcPost (times := times) c e4 e6 [] r6 g4 g6 s q rq o :=
  let ⟨o, _, hr⟩ := ipNativeEvolvedInv_header_v4_both hinv aged hdst_eq
  ⟨o, hr rfl⟩

end NativeHeaderV4

#print axioms ipNativeEvolvedInv_header_v4_both
#print axioms ipNativeEvolvedInv_header_v4
#print axioms ipNativeEvolvedInv_header_v4_rfc

end StackGlue.Poll
