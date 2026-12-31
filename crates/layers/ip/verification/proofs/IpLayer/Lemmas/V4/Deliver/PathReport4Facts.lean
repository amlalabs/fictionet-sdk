import Ipv4Rejoin
import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.Constants
import IpLayer.Effect.IsUnicast4
import IpLayer.Effect.V4.BroadcastEverywhere4

/-! # IP layer proofs: V4 Deliver

This file: `valid_icmp4_meaning`, `match_cast_not`, `address_bytes`, `lower_path_announced_eq`,
`lower_path_observed`, `v4_is_icmp_error_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem valid_icmp4_meaning (m : List UInt8) (h8 : 8 ≤ m.length)
    (hk : (icmpError4 (byteAt m 0) = true ∧ byteAt m 0 ≠ 4) ∨ byteAt m 0 = 0 ∨ byteAt m 0 = 8 ∨
      ((byteAt m 0 = 13 ∨ byteAt m 0 = 14) ∧ 20 ≤ m.length) ∨
      ((byteAt m 0 = 17 ∨ byteAt m 0 = 18) ∧ 12 ≤ m.length)) :
    ∃ x, icmp4Meaning m = some x := by
  have hmin : ¬ m.length < icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength icmpType
    split
    · rename_i h13
      rcases hk with ⟨he, _⟩ | h | h | ⟨_, h20⟩ | ⟨h, _⟩
      · simp [icmpError4] at he; omega
      · omega
      · omega
      · omega
      · omega
    · split
      · rename_i h17
        rcases hk with ⟨he, _⟩ | h | h | ⟨h, _⟩ | ⟨_, h12⟩
        · simp [icmpError4] at he; omega
        · omega
        · omega
        · omega
        · omega
      · omega
  unfold icmp4Meaning
  simp only [hmin, ↓reduceIte]
  by_cases h0 : icmpType m = 0; · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h3 : icmpType m = 3; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : icmpType m = 4; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : icmpType m = 5; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h8' : icmpType m = 8; · simp [h8']
  simp only [h8', ↓reduceIte]
  by_cases h11 : icmpType m = 11; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : icmpType m = 12; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : icmpType m = 13; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : icmpType m = 14; · simp [h14]
  simp only [h14, ↓reduceIte]
  by_cases h15 : icmpType m = 15; · simp [h15]
  simp only [h15, ↓reduceIte]
  by_cases h16 : icmpType m = 16; · simp [h16]
  simp only [h16, ↓reduceIte]; exact ⟨_, rfl⟩

theorem match_cast_not : ∀ (c : v4.Cast4), c ≠ .Not →
    (match c with
     | .Ours => ok false
     | .Broadcast => ok false
     | .Multicast => ok false
     | .Not => ok true
     | .Acquiring => ok false) = ok false
  | .Ours, _ => rfl
  | .Broadcast, _ => rfl
  | .Multicast, _ => rfl
  | .Not, h => absurd rfl h
  | .Acquiring, _ => rfl

theorem be32_from_octets (w : List UInt8) (i : Nat) (a b c d : U8)
    (ha : byteAt w i = a.val) (hb : byteAt w (i + 1) = b.val)
    (hc : byteAt w (i + 2) = c.val) (hd : byteAt w (i + 3) = d.val) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val = be32 w i := by
  rw [u32_from_be_bytes_val, Array.make_val, Ipv4Decode.be32_eq, ha, hb, hc, hd]
  simp [wire, beNat, byteAt, show List.range 4 = [0, 1, 2, 3] from rfl]

private theorem be16_from_octets (w : List UInt8) (i : Nat) (a b : U8)
    (ha : byteAt w i = a.val) (hb : byteAt w (i + 1) = b.val) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a, b])).val = be16 w i := by
  rw [CodecMeaning.u16_from_be_bytes, Array.make_val, Ipv4Decode.be16_eq, ha, hb]
  simp [Wire.beNat]

theorem address_bytes (w : List UInt8) (i : Nat) (x : U32)
    (hlen : i + 4 ≤ w.length) (hx : x.val = be32 w i) :
    slice w i 4 = natBytes 4 x.val := by
  have hlen' : (slice w i 4).length = 4 := by simp [slice]; omega
  rw [← natBytes_addr4 _ hlen']; congr 1
  simp only [addr4, BitVec.toNat_ofNat]
  have hread : beNat (slice w i 4) 0 4 = x.val := by
    rw [hx]; unfold be32
    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [List.getElem?_take, List.getElem?_drop]
  rw [hread, Nat.mod_eq_of_lt (u32_lt x)]

/-- `routes::is_unicast4` says what the rule for paths says. -/
private theorem is_unicast4_named (dst : U32) : routes.is_unicast4 dst = ok (decide (unicast4 dst.bv)) := by
  rw [IpEffect.is_unicast4_run]
  simp only [unicast4, ne_eq, IpEffect.link_local_broadcast_bv]
  rfl

private theorem lower_path_unicast_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U32) (t : fictionet_interface_datagrams.TooBig)
    (total headerLen : U16)
    (huni : unicast4 dst.bv)
    (hq : t.quoted = (total, headerLen)) :
    v4.lower_path mem h dst t =
      (if (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = true then ok h
       else do
         let announced ← lift (UScalar.cast .U16 t.mtu)
         if announced = 0#u16 then do
           let i ← Host.payload_max4 mem h dst
           let i1 ← lift (UScalar.cast .U32 v4.HEADER)
           let estimate ← i + i1
           let i2 ← lift (core.convert.num.FromU32U16.from total)
           let corrected ←
             if i2 ≥ estimate then ok (core.num.U16.saturating_sub total headerLen)
             else ok total
           v4.lower_path_loop mem h dst corrected
             (Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16, 1492#u16, 1006#u16, 508#u16, 296#u16])
             0#usize
         else if announced < total then do
           let i ← lift (core.cmp.impls.OrdU16.max announced 68#u16)
           Host.lower_pmtu4 mem h dst i
         else ok h) := by
  unfold v4.lower_path
  rw [is_unicast4_named dst, bind_ok, ite_eq_left (decide_eq_true huni), hq]
  rfl

/-- For a unicast IPv4 destination with a valid quoted packet and nonzero
announced MTU smaller than the quoted total length, `v4.lower_path` delegates
directly to `Host.lower_pmtu4` with the `68`-octet floor applied. -/
theorem lower_path_announced_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U32) (t : fictionet_interface_datagrams.TooBig)
    (total headerLen : U16)
    (huni : unicast4 dst.bv)
    (hq : t.quoted = (total, headerLen))
    (hgt68 : 68 < total.val) (hgthdr : headerLen.val < total.val)
    (hnonzero : (UScalar.cast .U16 t.mtu : U16) ≠ 0#u16)
    (hless : (UScalar.cast .U16 t.mtu : U16) < total) :
    v4.lower_path mem h dst t =
      Host.lower_pmtu4 mem h dst
        (core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16) := by
  rw [lower_path_unicast_eq mem h dst t total headerLen huni hq]
  have h1 : ¬ (total ≤ 68#u16) := by
    change ¬ total.val ≤ 68
    omega
  have h2 : ¬ (total ≤ headerLen) := by
    change ¬ total.val ≤ headerLen.val
    omega
  have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = false := by
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hnonzero, hless]

/-- Lowering an IPv4 path estimate from a transport-validated `TooBig` report
changes only the IPv4 path MTU table, matches `Pmtu4Cache.learn` at `h.now` for
unicast destinations, preserves the `[min 552 link, link]` bounds and every other bucket,
and never raises an existing estimate. -/
theorem lower_path_observed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32)
    (t : fictionet_interface_datagrams.TooBig) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20)
    (hexp : 0 < h.config.path_mtu_expiry_ms.1.val)
    (entries : Slice PathMtu4) (view : IpLayerPmtu.Pmtu4View mem h entries)
    (bounds : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → min 552 link ≤ row.mtu.val ∧ row.mtu.val ≤ link) :
    ∃ (p : P4) (learned : Bool) (updated : Slice PathMtu4),
      v4.lower_path mem h dst t = ok { h with pmtu4 := p, has_pmtu4 := learned } ∧
      IpLayerPmtu.Pmtu4View mem { h with pmtu4 := p, has_pmtu4 := learned } updated ∧
      IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
        (if unicast4 dst.bv
         then (IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).learn
           link dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
         else IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1) ∧
      (∀ row ∈ updated.val.take h.path_mtu_entries.1.val,
        row.mtu ≠ 0#u16 → min 552 link ≤ row.mtu.val ∧ row.mtu.val ≤ link) ∧
      (∀ other : U32,
        other.val % h.path_mtu_entries.1.val ≠ dst.val % h.path_mtu_entries.1.val →
        IpLayerPmtu.pathSlot4 updated h.path_mtu_entries.1.val other =
          IpLayerPmtu.pathSlot4 entries h.path_mtu_entries.1.val other) ∧
      (600000 ≤ h.config.path_mtu_expiry_ms.1.val → ∀ c : Pmtu4Cache,
        IpLayerPmtu.estimates4 c =
          IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 →
        IpLayerPmtu.Times4 entries h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1 c →
        IpLayerPmtu.Times4 updated h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1
          (if unicast4 dst.bv
           then c.learnAt link dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val h.now.val
           else c)) ∧
      (∀ i, (h.path_mtu_entries.1.val ≤ i ∨ i ≠ dst.val % h.path_mtu_entries.1.val) →
        updated.val[i]? = entries.val[i]?) := by
  have floor : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → min 552 link ≤ row.mtu.val :=
    fun row hmem hne => (bounds row hmem hne).1
  by_cases unicast : unicast4 dst.bv
  · rcases hq : t.quoted with ⟨total, headerLen⟩
    rw [lower_path_unicast_eq mem h dst t total headerLen unicast hq, ite_eq_left unicast]
    dsimp only
    unfold Pmtu4Cache.learn
    by_cases small : total.val ≤ 68 ∨ total.val ≤ headerLen.val
    · have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = true := by
        rcases small with h1 | h2
        · have : total ≤ 68#u16 := h1
          simp [this]
        · have : total ≤ headerLen := h2
          simp [this]
      refine ⟨h.pmtu4, h.has_pmtu4, entries, by simp only [hcond, ↓reduceIte], view,
        by simp [small], bounds, fun _ _ => rfl, fun _ cc _ times => ?_, fun _ _ => rfl⟩
      rw [ite_eq_left unicast]
      have hnone : cc.named link dst.bv (t.mtu.val % 65536) total.val headerLen.val = none := by
        unfold Pmtu4Cache.named
        rw [ite_eq_left small]
      rw [IpLayerPmtu.Times4, IpLayerPmtu.learnAt_tooBigAt_of_none _ hnone]
      exact times
    · have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = false := by
        have h1 : ¬ (total ≤ 68#u16) := fun v => small (Or.inl v)
        have h2 : ¬ (total ≤ headerLen) := fun v => small (Or.inr v)
        simp [h1, h2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ite_eq_right small, lift, bind_ok]
      let announced : U16 := UScalar.cast .U16 t.mtu
      have announceVal : announced.val = t.mtu.val % 65536 := by
        simp [announced, UScalar.cast_val_eq]
      rw [← announceVal]
      have floorSlot := IpLayerPmtu.pathSlot4_floor_take entries h.path_mtu_entries.1.val dst floor
      by_cases legacy : announced = 0#u16
      · have zero : announced.val = 0 := congrArg UScalar.val legacy
        have hleg : UScalar.cast .U16 t.mtu = 0#u16 := legacy
        simp only [hleg, ↓reduceIte, zero]
        obtain ⟨payload, readPayload, payloadVal⟩ := IpLayerPmtu.payload_max4_native mem h entries view dst
        let cache := IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1
        have linkLimit : payload.val + 20 = cache.limit link dst.bv := by
          unfold cache
          rw [IpLayerPmtu.ipv4CacheAt_limit, payloadVal, hpayload]
          split
          · rename_i hit
            have := floorSlot hit.1
            omega
          · omega
        have payloadBound : payload.val ≤ link - 20 := by
          rw [payloadVal, hpayload]
          split
          · exact min_le_left _ _
          · rfl
        let hdr := UScalar.cast .U32 v4.HEADER
        have hdrVal : hdr.val = 20 := by
          simp [hdr, IpEffect.v4_HEADER_eq, UScalar.cast_val_eq]
        obtain ⟨estimate, computed, computedVal⟩ := ok_of_spec
          (UScalar.add_spec (x := payload) (y := hdr) (by scalar_tac))
        have estimateVal : estimate.val = cache.limit link dst.bv := by
          rw [computedVal, hdrVal, linkLimit]
        have castTotal : (core.convert.num.FromU32U16.from total).val = total.val :=
          U16.cast_U32_val_eq total
        have comparison : core.convert.num.FromU32U16.from total >= estimate ↔
            cache.limit link dst.bv ≤ total.val := by
          change estimate.val ≤ (core.convert.num.FromU32U16.from total).val ↔ _
          rw [estimateVal, castTotal]
        simp only [readPayload, bind_ok, show UScalar.cast .U32 v4.HEADER = hdr from rfl, computed]
        let corrected := if core.convert.num.FromU32U16.from total >= estimate
          then core.num.U16.saturating_sub total headerLen
          else total
        have correction : corrected.val = if cache.limit link dst.bv ≤ total.val
            then total.val - headerLen.val else total.val := by
          dsimp only [corrected]
          by_cases large : cache.limit link dst.bv ≤ total.val
          · rw [ite_eq_left (comparison.mpr large), ite_eq_left large]
            change (max 0 (total.val - headerLen.val)) % 65536 = _
            rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := u16_lt total; omega)]
          · rw [ite_eq_right (fun v => large (comparison.mp v)), ite_eq_right large]
        have correctRun :
            (if core.convert.num.FromU32U16.from total >= estimate then
              ok (core.num.U16.saturating_sub total headerLen)
            else ok total) = ok corrected := by
          unfold corrected
          split <;> rfl
        simp only [correctRun, bind_ok]
        obtain ⟨mtu, plateauRun, mtuVal, -⟩ :=
          IpLayerPmtu.lower_path_plateau mem h dst corrected
        rw [plateauRun]
        obtain ⟨out, updated, post⟩ :=
          IpLayerPmtu.lower_pmtu4_observed mem laws h dst mtu link hlink hwidth hpayload hexp entries view bounds
        have sameCount : out.path_mtu_entries.1 = h.path_mtu_entries.1 :=
          congrArg (fun a => a.path_mtu_entries.1) post.frame
        have hcacheEq : IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
            cache.lower link dst.bv mtu.val := by
          rw [← sameCount, post.cache_eq]
        refine ⟨out.pmtu4, out.has_pmtu4, updated, post.run.trans (congrArg ok post.frame), ?_, ?_, ?_, post.other_slots, ?_, post.rows_other⟩
        · exact post.frame ▸ post.view
        · rw [← sameCount, post.cache_eq, sameCount, mtuVal, correction]
        · simpa only [sameCount] using post.bounds
        · intro hexp4 cc est times
          rw [ite_eq_left unicast]
          have climit : cc.limit link dst.bv = cache.limit link dst.bv := by
            rw [← IpLayerPmtu.limit_estimates4, est]
          have hnamed : cc.named link dst.bv 0 total.val headerLen.val = some mtu.val := by
            unfold Pmtu4Cache.named
            rw [ite_eq_right small]
            simp only [↓reduceIte]
            rw [climit, mtuVal, correction]
          refine IpLayerPmtu.times4_lower_pmtu4 post hexp4 est times ?_ ?_
          · rw [IpLayerPmtu.estimates4_learnAt, est, hcacheEq]
            unfold Pmtu4Cache.learn
            rw [ite_eq_right small]
            simp only [↓reduceIte]
            rw [mtuVal, correction]
          · intro i
            rw [IpLayerPmtu.learnAt_tooBigAt, hnamed]
            simp only [Option.any_some]
      · have nzero : announced.val ≠ 0 := fun v => legacy (UScalar.eq_of_val_eq v)
        have hleg : ¬ (UScalar.cast .U16 t.mtu = 0#u16) := legacy
        simp only [hleg, ↓reduceIte, nzero]
        by_cases lower : announced < total
        · have lowerVal : announced.val < total.val := lower
          have hlow : UScalar.cast .U16 t.mtu < total := lower
          simp only [hlow, ↓reduceIte, lowerVal]
          let mtu := core.cmp.impls.OrdU16.max announced 68#u16
          have mtuVal : mtu.val = max 68 announced.val := by
            unfold mtu core.cmp.impls.OrdU16.max
            change (if 68#u16 < announced then announced else 68#u16).val = _
            by_cases large : 68 < announced.val
            · rw [ite_eq_left (show 68#u16 < announced from large), max_eq_right (Nat.le_of_lt large)]
            · rw [ite_eq_right (show ¬ (68#u16 < announced) from large),
                max_eq_left (Nat.le_of_not_gt large)]
              rfl
          obtain ⟨out, updated, post⟩ := IpLayerPmtu.lower_pmtu4_observed mem laws h dst mtu link
            hlink hwidth hpayload hexp entries view bounds
          have sameCount : out.path_mtu_entries.1 = h.path_mtu_entries.1 :=
            congrArg (fun a => a.path_mtu_entries.1) post.frame
          refine ⟨out.pmtu4, out.has_pmtu4, updated, post.run.trans (congrArg ok post.frame), ?_, ?_, ?_, post.other_slots, ?_, post.rows_other⟩
          · exact post.frame ▸ post.view
          · rw [← sameCount, post.cache_eq, sameCount, mtuVal]
          · simpa only [sameCount] using post.bounds
          · intro hexp4 cc est times
            rw [ite_eq_left unicast]
            have hcacheEq2 : IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now
                h.config.path_mtu_expiry_ms.1 =
                (IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now
                  h.config.path_mtu_expiry_ms.1).lower link dst.bv mtu.val := by
              rw [← sameCount, post.cache_eq, sameCount]
            have hnamed : cc.named link dst.bv announced.val total.val headerLen.val = some mtu.val := by
              unfold Pmtu4Cache.named
              rw [ite_eq_right small, ite_eq_right nzero, ite_eq_left lowerVal, mtuVal]
            refine IpLayerPmtu.times4_lower_pmtu4 post hexp4 est times ?_ ?_
            · rw [IpLayerPmtu.estimates4_learnAt, est, hcacheEq2]
              unfold Pmtu4Cache.learn
              rw [ite_eq_right small, ite_eq_right nzero, ite_eq_left lowerVal, mtuVal]
            · intro i
              rw [IpLayerPmtu.learnAt_tooBigAt, hnamed]
              simp only [Option.any_some]
        · have hlow : ¬ (UScalar.cast .U16 t.mtu < total) := lower
          refine ⟨h.pmtu4, h.has_pmtu4, entries, by simp only [hlow, ↓reduceIte], view,
            by rw [ite_eq_right (show ¬ announced.val < total.val from lower)], bounds, fun _ _ => rfl,
            fun _ cc _ times => ?_, fun _ _ => rfl⟩
          rw [ite_eq_left unicast]
          have hnone : cc.named link dst.bv announced.val total.val headerLen.val = none := by
            unfold Pmtu4Cache.named
            rw [ite_eq_right small, ite_eq_right nzero, ite_eq_right (show ¬ announced.val < total.val from lower)]
          rw [IpLayerPmtu.Times4, IpLayerPmtu.learnAt_tooBigAt_of_none _ hnone]
          exact times
  · have no : ¬ decide (unicast4 dst.bv) = true :=
      fun h => unicast (of_decide_eq_true h)
    exact ⟨h.pmtu4, h.has_pmtu4, entries,
      by unfold v4.lower_path; rw [is_unicast4_named dst, bind_ok, ite_eq_right no],
      view, by rw [ite_eq_right unicast], bounds, fun _ _ => rfl,
      fun _ cc _ times => by rw [ite_eq_right unicast]; exact times, fun _ _ => rfl⟩

theorem pmtu4_no_observe_of_type (cache : Pmtu4Cache) (cfg : HostConfig) (now : Nat)
    (w : List UInt8) (link : StackBoundary.LinkCast) (h : icmpType (payload4 w) ≠ 3) :
    cache.observeIcmp cfg now w link = cache := by
  simp [Pmtu4Cache.observeIcmp, h]

/-- `v4::is_icmp_error`: whether no ICMP error goes about the ICMPv4 message `m`, as
`icmp4NoErrorAbout` (an empty message, or a type `linuxIcmpError4` holds of). -/
theorem v4_is_icmp_error_spec (m : Slice U8) :
    v4.is_icmp_error m = ok (icmp4NoErrorAbout (wire m.val)) := by
  unfold v4.is_icmp_error
  obtain ⟨emp, hemp, hemp_iff⟩ := ok_of_spec (show core.slice.Slice.is_empty m ⦃ b => b = true ↔ m.length = 0 ⦄ by
    unfold core.slice.Slice.is_empty; simp [Slice.length, WP.spec_ok])
  rw [hemp, bind_ok]
  cases emp with
  | true =>
    have h0 : m.length = 0 := hemp_iff.mp rfl
    have hw : (wire m.val).length = 0 := by rw [wire_length]; exact h0
    simp [icmp4NoErrorAbout, hw]
  | false =>
    have hpos : 0 < m.length := by
      have : m.length ≠ 0 := fun e => by have := hemp_iff.mpr e; cases this
      omega
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (show Slice.index_usize m 0#usize ⦃ b => b = m.val[0]'(by simpa [Slice.length] using hpos) ⦄ by
      step as ⟨b, hb⟩; exact hb)
    have hba0 : byteAt (wire m.val) 0 = b0.val := by
      rw [hb0v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 0 < m.val.length by simpa [Slice.length] using hpos)]
    have hne : (wire m.val).length ≠ 0 := by rw [wire_length]; simpa [Slice.length] using hpos.ne'
    have hkey : icmp4NoErrorAbout (wire m.val) =
        decide ((1 ≤ b0.val ∧ b0.val ≤ 7) ∨ (9 ≤ b0.val ∧ b0.val ≤ 12) ∨ 19 ≤ b0.val) := by
      unfold icmp4NoErrorAbout
      rw [decide_eq_false hne, Bool.false_or, hba0]
      unfold linuxIcmpError4 icmpError4
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor <;> intro h <;> omega
    rw [hkey]
    simp only [Bool.false_eq_true, ↓reduceIte, hb0, bind_ok]
    split_ifs <;> simp only [ok.injEq] <;> scalar_tac

end IpLayerV4
