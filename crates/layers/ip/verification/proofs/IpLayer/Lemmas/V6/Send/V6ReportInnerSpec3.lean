import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.ReportRoomPost
import IpLayer.Top.Routed.Config
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Queue.LimitTake
import IpLayer.Lemmas.V6.Send.V6SendSpec3
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # IPv6 ICMPv6 send, report, and Parameter Problem (`v6.send`, `v6.report`, `v6.parameter`)

This file: `v6_report_inner_spec_3`, `v6_report_spec_3`, `v6_report_spec`, `v6_fixed_header_prefix`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- Shared inner body of `v6.report` after the source and group checks have passed,
for a 3-piece invoking packet `[inv0, inv1, inv2]`. -/
theorem v6_report_inner_spec_3
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (gw : U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : IpLayerTop.RoutedConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    {t : Nat} (checks : ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) host q now t)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hpath : e6.held ≠ [] → ∀ to_, ∃ path, Host.payload_max6 mem host to_ = ok path ∧ 1240 ≤ path.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (fixed : fictionet_proto_ip.ipv6.Fixed)
    (hnh6 : Host.next_hop6 mem host fixed.source =
      ok ((hop6Of gw e6 fixed.source).map fun y => .V6 (core.num.U128.to_be_bytes y)))
    (hsrc_nz : fixed.source ≠ 0#u128) (hsrc_nl : fixed.source ≠ 1#u128)
    (hsrc_nm : multicast6 (natBytes 16 fixed.source.val) = false)
    (hdst_nl : fixed.destination ≠ 1#u128)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : _) (owe : Option StackBoundary.Frame) (ring : _) (left : Whole.State)
        (drops : List StackBoundary.Frame),
      (do
        let b2 ← v6.Host.own6 mem host fixed.destination
        if b2 then
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else do
            let (hasRoom, settled) ← Host.room_for_error mem host now
            if hasRoom then do
              let (b4, l) ← icmp.Limit.take settled.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER
                let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i1 := Slice.len first
                let i2 ← room - i1
                let second ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i3 := Slice.len first
                let i4 ← room - i3
                let i5 := Slice.len second
                let i6 ← i4 - i5
                let third ← v6.cut s2 i6
                v6.send mem { settled with limit := l } (fixed.source, fixed.destination) rep.error
                  (Array.make 3#usize [first, second, third])
              else ok { settled with limit := l }
            else ok settled
        else if host.v6_len > 0#usize then
          let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
          let c0 ← Slice.index_usize s1 0#usize
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else do
            let (hasRoom, settled) ← Host.room_for_error mem host now
            if hasRoom then do
              let (b4, l) ← icmp.Limit.take settled.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER
                let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s2 ← Array.index_usize invoking 1#usize
                let i1 := Slice.len first
                let i2 ← room - i1
                let second ← v6.cut s2 i2
                let s3 ← Array.index_usize invoking 2#usize
                let i3 := Slice.len first
                let i4 ← room - i3
                let i5 := Slice.len second
                let i6 ← i4 - i5
                let third ← v6.cut s3 i6
                v6.send mem { settled with limit := l } (fixed.source, c0.address) rep.error
                  (Array.make 3#usize [first, second, third])
              else ok { settled with limit := l }
            else ok settled
        else ok host) = ok h' ∧
      ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (left.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          (e6.held = [] ∧ h' = host) ∨
          (hop6Of gw e6 fixed.source = none ∧ h' = host ∧
            ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination)) ∨
          (ring.len.val = ring.count.val ∧ h' = { host with icmp := ring }) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ Goes6 (hop6Of gw e6 fixed.source) fixed.source f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro invoking fullInv
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec mem host s6 hs6 hs6le fixed.destination)
  rw [hs6eq] at hown_val
  -- Helper for executing the route + queue + rate-limit + send block with a chosen source `from_ ∈ e6.held`:
  have hfrom_step : ∀ (from_ : U128),
      (∃ e ∈ e6.held, e.address = from_) →
      ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination) →
      ∃ (h' : _) (owe : Option StackBoundary.Frame) (ring : _) (left : Whole.State)
        (drops : List StackBoundary.Frame),
        (do
          let o1 ← Host.next_hop6 mem host fixed.source
          let b3 := core.option.Option.is_none o1
          if b3 then ok host
          else do
            let (hasRoom, settled) ← Host.room_for_error mem host now
            if hasRoom then do
              let (b4, l) ← icmp.Limit.take settled.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER
                let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i1 := Slice.len first
                let i2 ← room - i1
                let second ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i3 := Slice.len first
                let i4 ← room - i3
                let i5 := Slice.len second
                let i6 ← i4 - i5
                let third ← v6.cut s2 i6
                v6.send mem { settled with limit := l } (fixed.source, from_) rep.error
                  (Array.make 3#usize [first, second, third])
              else ok { settled with limit := l }
            else ok settled) = ok h' ∧
        ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops ∧
        HostSameCore host h' ∧
        h'.limit.last.val ≤ max host.limit.last.val now.val ∧
        Owes mem h'.icmp (left.owed ++ owe.toList) ∧
        h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
        LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
        match owe with
        | none =>
            (e6.held = [] ∧ h' = host) ∨
            (hop6Of gw e6 fixed.source = none ∧ h' = host ∧
              ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
                ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv → from_ = fixed.destination)) ∨
            (ring.len.val = ring.count.val ∧ h' = { host with icmp := ring }) ∨
            ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
        | some f =>
            Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
            f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ Goes6 (hop6Of gw e6 fixed.source) fixed.source f ∧
            Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
            ∃ pk x,
              (match rep.error with
               | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
               | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
               | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
               | _ => False) ∧
              (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
              Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
              pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
              Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
    intro from_ ⟨ef, hef_mem, hef_eq⟩ hfrom_uni
    have he6_ne : e6.held ≠ [] := fun hnil => by rw [hnil] at hef_mem; cases hef_mem
    cases hcase : hop6Of gw e6 fixed.source with
    | none =>
      rw [hcase, Option.map_none] at hnh6
      refine ⟨host, none, _, q, [], ?_, .unneeded, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, Or.inr (Or.inl ⟨rfl, rfl, from_, ⟨ef, hef_mem, hef_eq⟩, hfrom_uni⟩)⟩
      exact v6_step_bind hnh6 rfl
    | some nh =>
      have hsend6 := hnh6
      rw [hcase, Option.map_some] at hnh6
      obtain ⟨ring, left, drops, room, checked⟩ := checks
      have owes := checked.owes
      have count := checked.count
      have size := checked.size
      dsimp only at owes count size
      let settled := { host with icmp := ring }
      have prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops :=
        .checked checked
      have hcap : settled.icmp.count.val + settled.icmp.count.val ≤ Usize.max := by
        change ring.count.val + ring.count.val ≤ Usize.max
        rwa [count]
      have roomNative : room = decide (ring.len < ring.count) := by
        have ran := checked.run
        unfold Host.room_for_error at ran
        obtain ⟨after, _, ran⟩ := Library.bind_ok_inv ran
        have same := Library.ok_pair_inj ran
        have fits := same.1
        change decide (after.icmp.len < after.icmp.count) = room at fits
        rw [same.2] at fits
        exact fits.symm
      cases room with
      | false =>
        have hfull_eq : ring.len.val = ring.count.val := by
          have notRoom := of_decide_eq_false roomNative.symm
          have := owes.len_le
          have : ¬ ring.len.val < ring.count.val := notRoom
          omega
        refine ⟨settled, none, ring, left, drops, ?_, prefix_, hostSameCore_with_icmp host ring count, le_max_left _ _,
          by simpa using owes, count, size, by simpa using hlim, Or.inr (Or.inr (Or.inl ⟨hfull_eq, rfl⟩))⟩
        exact v6_step_bind hnh6 (by
          simp only [core.option.Option.is_none, checked.run, bind_ok, Std.uncurry_apply_pair]
          rfl)
      | true =>
        have hasRoom : ring.len.val < ring.count.val := of_decide_eq_true roomNative.symm
        obtain ⟨b_lim, lim', htakePost⟩ := limit_take_spec host.limit q.errors6 now hlim hmono
        have htake_ok := htakePost.run; have hlim_t := htakePost.allowed_true
        have hlim_f := htakePost.allowed_false
        have hlast_le := limit_take_last_le host.limit lim' now b_lim htake_ok
        cases hb : b_lim with
        | false =>
          rw [hb] at htake_ok
          obtain ⟨hlim_p, hnot_rl⟩ := hlim_f hb
          refine ⟨{ settled with limit := lim' }, none, ring, left, drops, ?_, prefix_,
            { hostSameCore_with_icmp host ring count with }, hlast_le,
            by simpa using owes, count, size, by simpa using hlim_p, Or.inr (Or.inr (Or.inr hnot_rl))⟩
          exact v6_step_bind hnh6 (by
            simp only [core.option.Option.is_none, ↓reduceIte, checked.run, bind_ok, Std.uncurry_apply_pair]
            exact v6_step_bind htake_ok rfl)
        | true =>
          rw [hb] at htake_ok
          obtain ⟨hlim_app, hrl_app⟩ := hlim_t hb
          have hm1240 : v6.MTU_MIN - v6.HEADER = ok 1240#usize := by
            unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1280#usize) (y := 40#usize) (by scalar_tac))
            rw [hv, show v = 1240#usize from UScalar.eq_of_val_eq hvv.1]
          have hr1232 : (1240#usize : Usize) - 8#usize = ok 1232#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1240#usize) (y := 8#usize) (by scalar_tac))
            rw [hv, show v = 1232#usize from UScalar.eq_of_val_eq hvv.1]
          obtain ⟨first, hfirst_ok, hfirst_v, hfirst_l⟩ := ok_of_spec (cut_spec inv0 1232#usize)
          have hfirst_le : first.length ≤ 1232 := by rw [hfirst_l]; exact Nat.min_le_right _ _
          obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := 1232#usize) (y := Slice.len first) (by show first.length ≤ 1232; exact hfirst_le))
          obtain ⟨second, hsec_ok, hsec_v, hsec_l⟩ := ok_of_spec (cut_spec inv1 rem1)
          have hsec_le : second.length ≤ rem1.val := by rw [hsec_l]; exact Nat.min_le_right _ _
          obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len second) (by show second.length ≤ rem1.val; exact hsec_le))
          obtain ⟨third, hth_ok, hth_v, hth_l⟩ := ok_of_spec (cut_spec inv2 rem2)
          have hth_le : third.length ≤ rem2.val := by rw [hth_l]; exact Nat.min_le_right _ _
          have hrem1_eq : rem1.val = 1232 - first.length := hrem1v.1
          have hrem2_eq : rem2.val = rem1.val - second.length := hrem2v.1
          have hsum_1232 : first.length + second.length + third.length ≤ 1232 := by omega
          have hcat_eq : wire (first.val ++ second.val ++ third.val) = fullInv.take 1232 := by
            dsimp only [fullInv]; rw [← wire_take, take_append3]
            congr 1
            rw [hfirst_v, hsec_v, hth_v, hrem2_eq, hrem1_eq]
            have hf_l : first.length = min inv0.length 1232 := hfirst_l
            have hs_l : second.length = min inv1.length (1232 - first.length) := by rw [hsec_l, hrem1_eq]
            have hinv0_l : inv0.val.length = inv0.length := rfl
            have hinv1_l : inv1.val.length = inv1.length := rfl
            congr 1
            · congr 1; congr 1; omega
            · congr 1; omega
          let x : Icmp6Message := match rep.error with
            | .V6DestinationUnreachable code => .destinationUnreachable code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6TimeExceeded code => .timeExceeded code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6ParameterProblem code ptr => .parameterProblem code.bv ptr.bv (wire (first.val ++ second.val ++ third.val))
            | _ => .destinationUnreachable 0 []
          have hmsg_ok : match rep.error with
            | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire (first.val ++ second.val ++ third.val))
            | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire (first.val ++ second.val ++ third.val))
            | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire (first.val ++ second.val ++ third.val))
            | _ => False := by
            rcases hrep_msg with ⟨code, hc, hre⟩ | ⟨code, hc, hre⟩ | ⟨code, ptr, hc, hre⟩ <;> simp [hre, x, hc]
          have hmtu6 := hok.mtu6 he6_ne
          obtain ⟨path, readPath, pathLo⟩ := hpath he6_ne fixed.source
          have settledPath : Host.payload_max6 mem { settled with limit := lim' } fixed.source = ok path := by
            change Host.payload_max6 mem { host with icmp := ring } fixed.source = ok path
            rw [IpLayerPmtu.payload_max6_with_icmp, readPath]
          obtain ⟨h', sent, hsend⟩ :=
            v6_send_spec_3 mem c (hop6Of gw e6 fixed.source) { settled with limit := lim' } left.owed hml hcfg owes hcap
              fixed.source from_ ((next_hop6_reads mem (b := host) (by constructor <;> rfl) _).trans hsend6)
              rep.error x first second third (by scalar_tac) settledPath (by omega) hmsg_ok fun _ _ _ => by omega
          obtain ⟨hident, hframes⟩ := hsend.whole (by omega)
          have hsend_ok := hsend.send_ok
          have hcore' := hsend.core
          have hlim_eq' := hsend.limit
          have howes' := hsend.owes
          rw [hframes] at howes'
          have hcnt' := hsend.icmp_count
          have hsz' := hsend.icmp_size
          have hpost := hsend.outcome
          have hbody_eq : (do
            let o1 ← Host.next_hop6 mem host fixed.source
            let b3 := core.option.Option.is_none o1
            if b3 then ok host
            else do
              let (hasRoom, settled) ← Host.room_for_error mem host now
              if hasRoom then do
                let (b4, l) ← icmp.Limit.take settled.limit now
                if b4 then do
                  let i ← v6.MTU_MIN - v6.HEADER
                  let room ← i - 8#usize
                  let first' ← v6.cut inv0 room
                  let s1 ← Array.index_usize invoking 1#usize
                  let i1 := Slice.len first'
                  let i2 ← room - i1
                  let second' ← v6.cut s1 i2
                  let s2 ← Array.index_usize invoking 2#usize
                  let i3 := Slice.len first'
                  let i4 ← room - i3
                  let i5 := Slice.len second'
                  let i6 ← i4 - i5
                  let third' ← v6.cut s2 i6
                  v6.send mem { settled with limit := l } (fixed.source, from_) rep.error
                    (Array.make 3#usize [first', second', third'])
                else ok { settled with limit := l }
              else ok settled) = ok h' := by
            refine v6_step_bind hnh6 ?_
            rw [show core.option.Option.is_none (some (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes nh))) = false from rfl]
            rw [v6_if_f (by decide : ¬ false = true), checked.run, bind_ok]
            simp only [Std.uncurry_apply_pair, ↓reduceIte]
            refine v6_step_bind htake_ok ?_; change (if true = true then _ else _) = _; rw [v6_if_t rfl]
            have hi1 : Array.index_usize invoking 1#usize = ok inv1 := rfl
            have hi2 : Array.index_usize invoking 2#usize = ok inv2 := rfl
            exact v6_step_bind hm1240 (v6_step_bind hr1232 (v6_step_bind hfirst_ok (v6_step_bind hi1
              (v6_step_bind hrem1 (v6_step_bind hsec_ok (v6_step_bind hi2 (v6_step_bind hrem1
                (v6_step_bind hrem2 (v6_step_bind hth_ok hsend_ok)))))))))
          cases sent with
          | none =>
            exfalso
            rcases hpost.2 with hgt | hnh_n | hf_eq
            · change min ring.size.val 65575 < 48 + first.length + second.length + third.length at hgt
              rw [size] at hgt
              omega
            · rw [hcase] at hnh_n; cases hnh_n
            · exact (Nat.ne_of_lt hasRoom) hf_eq
          | some m =>
            let f := m.toFrame
            have hsent := hpost.frame
            have hflen1280 : f.bytes.length ≤ 1280 := by rw [hsent.length_eq]; omega
            have hfsrc := hsent.src_eq
            have goes := hsent.goes; have hfdst := goes.destination
            obtain ⟨pk, hsentp⟩ := hsent.packet
            have henc_all := hsentp.encodes; have hpsrc := hsentp.src_eq; have hpdst := hsentp.dst_eq
            have hpexts := hsentp.exts; have hptail := hsentp.tail; have henc_i := hsentp.body_encodes
            obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hok.addrs6_ok ef hef_mem
            rw [hef_eq] at hf_nm hf_nz hf_nl
            have hsrc_bv : BitVec.ofNat 128 (v6Src f.bytes) = from_.bv := by
              rw [hfsrc]; exact BitVec.eq_of_toNat_eq (by simp)
            have hdst_bv : BitVec.ofNat 128 (v6Dst f.bytes) = fixed.source.bv := by
              rw [hfdst]; exact BitVec.eq_of_toNat_eq (by simp)
            have hown_from : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast from_.bv := by
              show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
              rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨ef, hef_mem, by rw [hef_eq]⟩
            have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) fixed.destination.bv
                (BitVec.ofNat 128 (v6Src f.bytes)) := by
              rw [hsrc_bv]
              refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
                fun hu => by rw [hfrom_uni hu],
                fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
            have hmay_send : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
              unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc, hpdst]
              have hdst_nm : v6IsMulticast fixed.source.val = false := by
                rw [multicast6_natBytes fixed.source.val (u128_lt _)] at hsrc_nm; exact hsrc_nm
              refine ⟨Or.inl hown_from,
                (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
                (by intro h; exact hsrc_nz (UScalar.eq_of_val_eq h)),
                (by rintro ⟨hm, _⟩; rw [show fixed.source.bv.toNat = fixed.source.val from rfl, hdst_nm] at hm; cases hm),
                fun _ => ⟨hf_nl, fun h => hsrc_nl (UScalar.eq_of_val_eq h),
                  by rintro ⟨hm, _⟩; rw [show fixed.source.bv.toNat = fixed.source.val from rfl, hdst_nm] at hm; cases hm⟩⟩
            have hx_take : match rep.error with
                | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
                | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
                | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
                | _ => False := by
              rcases hrep_msg with ⟨code, _, hre⟩ | ⟨code, _, hre⟩ | ⟨code, ptr, _, hre⟩ <;> simp only [hre, x, hcat_eq]
            refine ⟨h', some f, ring, left, drops, hbody_eq, prefix_, { hcore' with icmp_count := hcnt'.trans count, ident6 := hident }, by rw [hlim_eq']; exact hlast_le,
              by simpa using howes', hcnt'.trans count, hsz'.trans size, by rw [hlim_eq']; simpa using hlim_app,
              hrl_app, hflen1280, le_trans hflen1280 hmtu6, hcase ▸ goes, hsrc_addr,
              pk, x, hx_take, fun cfg6 _ => henc_all cfg6, hmay_send, hpexts, hptail, by rw [hsrc_bv, hdst_bv]; exact henc_i⟩
  -- Dispatch on `b_own`:
  by_cases hown : b_own = true
  · have hmem_dst : ∃ e ∈ e6.held, e.address = fixed.destination := by
      rw [hown] at hown_val
      obtain ⟨e, he, hd⟩ := List.any_eq_true.mp hown_val.symm
      exact ⟨e, he, by simpa using hd⟩
    obtain ⟨h', owe, ring, left, drops, hbody, hrest⟩ := hfrom_step fixed.destination hmem_dst (fun _ => rfl)
    exact ⟨h', owe, ring, left, drops, v6_step_bind hown_ok (by rw [hown]; simp only [↓reduceIte]; exact hbody), hrest⟩
  · have hown_f : b_own = false := Bool.eq_false_iff.mpr hown
    have hnot_own : ¬ (nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst fixed.destination.bv := by
      intro ⟨hu, _, _, _⟩
      rcases hu with h1 | hlb
      · simp only [nodeAddresses] at h1; rw [hostOf_own6] at h1
        simp only [List.any_eq_true, beq_iff_eq] at h1
        obtain ⟨e, he, heq⟩ := h1
        have heq' : e.address = fixed.destination :=
          UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) heq).symm
        rw [hown_f] at hown_val
        have := List.any_eq_false.mp hown_val.symm e he
        simp [heq'] at this
      · exact hdst_nl (UScalar.eq_of_val_eq hlb)
    by_cases hv6_pos : host.v6_len > 0#usize
    · have h0lt_v6 : 0 < host.v6_len.val := hv6_pos
      have hs6_0 : 0 < s6.length := by omega
      obtain ⟨c0, hc0_ok, hc0_v⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize hs6_0)
      have hc0_mem : c0 ∈ e6.held := by
        rw [← hs6eq]
        have h0s : 0 < s6.val.length := hs6_0
        have : (s6.val.take host.v6_len.val)[0]'(by simp [h0lt_v6, h0s]) = c0 := by rw [List.getElem_take, hc0_v]; rfl
        rw [← this]; exact List.getElem_mem _
      obtain ⟨h', owe, ring, left, drops, hbody, hrest⟩ := hfrom_step c0.address ⟨c0, hc0_mem, rfl⟩ (fun hu => absurd hu hnot_own)
      refine ⟨h', owe, ring, left, drops, ?_, hrest⟩
      exact v6_step_bind hown_ok (by
        rw [hown_f, v6_if_f (by decide), v6_if_t hv6_pos]
        exact v6_step_bind hs6 (v6_step_bind hc0_ok hbody))
    · have hv6_0 : host.v6_len.val = 0 := by
        have : ¬ (0 : Nat) < host.v6_len.val := hv6_pos
        omega
      have he6_nil : e6.held = [] := by rw [← hs6eq, hv6_0]; rfl
      refine ⟨host, none, _, q, [], ?_, .unneeded, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, Or.inl ⟨he6_nil, rfl⟩⟩
      exact v6_step_bind hown_ok (by rw [hown_f, v6_if_f (by decide), v6_if_f hv6_pos])

/-- Full specification of `v6.report` over all `LinkCast` values and a 3-piece invoking packet `[inv0, inv1, inv2]`. -/
theorem v6_report_spec_3
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (gw : U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : IpLayerTop.RoutedConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    {t : Nat} (checks : ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) host q now t)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hpath : e6.held ≠ [] → ∀ to_, ∃ path, Host.payload_max6 mem host to_ = ok path ∧ 1240 ≤ path.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (hnh6 : ∀ src : U128, src.val = v6Src (wire inv0.val) → Host.next_hop6 mem host src =
      ok ((hop6Of gw e6 src).map fun y => .V6 (core.num.U128.to_be_bytes y)))
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : _) (owe : Option StackBoundary.Frame) (ring : _) (left : Whole.State)
        (drops : List StackBoundary.Frame),
      v6.report mem host now cast (Array.make 3#usize [inv0, inv1, inv2]) rep = ok h' ∧
      ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (left.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨
          v6Src (wire inv0.val) = 1 ∨
          v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6.held = [] ∧ h' = host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of gw e6 src_ = none ∧ h' = host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (ring.len.val = ring.count.val ∧ h' = { host with icmp := ring }) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
          v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ Goes6
              (hop6Of gw e6 src_) src_ f) ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro fullInv
  let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
  have hi0 : Array.index_usize invoking 0#usize = ok inv0 := rfl
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire inv0.val).length < 40 at hlt; rw [wire_length] at hlt; change inv0.length < 40 at hlt; omega
    · exact hbv.2 hv6
  | some fixed =>
    have hfx := Ipv6FixedFields.of hfix_spec
    have hsrc := hfx.source_eq; have hdst := hfx.destination_eq
    change fixed.source.val = v6Src (wire inv0.val) at hsrc
    change fixed.destination.val = v6Dst (wire inv0.val) at hdst
    obtain ⟨bm_s, hbm_s, hbm_sv⟩ := ok_of_spec (multicast_spec fixed.source)
    have hmc_s_iff : bm_s = v6IsMulticast (v6Src (wire inv0.val)) := by
      rw [hbm_sv, multicast6_natBytes fixed.source.val (u128_lt _), hsrc]; rfl
    by_cases hbad_s : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || bm_s) = true
    · have hbad_prop : v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_s
        rcases hbad_s with (h0 | h1) | hm
        · exact Or.inl (by rw [← hsrc, h0]; rfl)
        · exact Or.inr (Or.inl (by rw [← hsrc, h1]; rfl))
        · exact Or.inr (Or.inr (by rw [← hmc_s_iff]; exact hm))
      refine ⟨host, none, _, q, [], ?_, .unneeded, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, ?_⟩
      · unfold v6.report
        exact v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (v6_if_t hbad_s)))
      · rcases hbad_prop with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    · have hs_nz : fixed.source ≠ 0#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nl : fixed.source ≠ 1#u128 := by
        intro h; apply hbad_s; simp [h]
      have hs_nm_b : bm_s = false := by
        cases h : bm_s
        · rfl
        · exact absurd (by simp [h]) hbad_s
      have hs_nm : multicast6 (natBytes 16 fixed.source.val) = false := by rw [← hbm_sv]; exact hs_nm_b
      have hvs_nz : v6Src (wire inv0.val) ≠ 0 := fun h => hs_nz (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nl : v6Src (wire inv0.val) ≠ 1 := fun h => hs_nl (UScalar.eq_of_val_eq (by rw [hsrc, h]; rfl))
      have hvs_nm : v6IsMulticast (v6Src (wire inv0.val)) = false := by rw [← hmc_s_iff]; exact hs_nm_b
      obtain ⟨bm_d, hbm_d, hbm_dv⟩ := ok_of_spec (multicast_spec fixed.destination)
      have hmc_d_iff : bm_d = v6IsMulticast (v6Dst (wire inv0.val)) := by
        rw [hbm_dv, multicast6_natBytes fixed.destination.val (u128_lt _), hdst]; rfl
      have hdst_nl_u : fixed.destination ≠ 1#u128 := fun h => hdst_nl (by rw [← hdst, h]; rfl)
      have hdst_bv : fixed.destination.bv = BitVec.ofNat 128 (v6Dst (wire inv0.val)) := by
        rw [← hdst]; exact BitVec.eq_of_toNat_eq (by simp)
      have hcond_eq : ∀ (isUni : Bool),
          (((bm_d || !isUni) && !rep.group) = true ↔
            ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ isUni = false) ∧ rep.group = false)) := by
        intro isUni; rw [← hmc_d_iff]; cases bm_d <;> cases isUni <;> cases rep.group <;> simp
      have hrun_inner : ∀ (isUni : Bool),
          (isUni = true ↔ cast = .Unicast) →
          (if (bm_d || !isUni) && !rep.group then ok host
           else do
            let b2 ← v6.Host.own6 mem host fixed.destination
            if b2 then
              let o1 ← Host.next_hop6 mem host fixed.source
              let b3 := core.option.Option.is_none o1
              if b3 then ok host
              else do
                let (hasRoom, settled) ← Host.room_for_error mem host now
                if hasRoom then do
                  let (b4, l) ← icmp.Limit.take settled.limit now
                  if b4 then do
                    let i ← v6.MTU_MIN - v6.HEADER
                    let room ← i - 8#usize
                    let first ← v6.cut inv0 room
                    let s1 ← Array.index_usize invoking 1#usize
                    let i1 := Slice.len first
                    let i2 ← room - i1
                    let second ← v6.cut s1 i2
                    let s2 ← Array.index_usize invoking 2#usize
                    let i3 := Slice.len first
                    let i4 ← room - i3
                    let i5 := Slice.len second
                    let i6 ← i4 - i5
                    let third ← v6.cut s2 i6
                    v6.send mem { settled with limit := l } (fixed.source, fixed.destination) rep.error
                      (Array.make 3#usize [first, second, third])
                  else ok { settled with limit := l }
                else ok settled
            else if host.v6_len > 0#usize then
              let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
              let c0 ← Slice.index_usize s1 0#usize
              let o1 ← Host.next_hop6 mem host fixed.source
              let b3 := core.option.Option.is_none o1
              if b3 then ok host
              else do
                let (hasRoom, settled) ← Host.room_for_error mem host now
                if hasRoom then do
                  let (b4, l) ← icmp.Limit.take settled.limit now
                  if b4 then do
                    let i ← v6.MTU_MIN - v6.HEADER
                    let room ← i - 8#usize
                    let first ← v6.cut inv0 room
                    let s2 ← Array.index_usize invoking 1#usize
                    let i1 := Slice.len first
                    let i2 ← room - i1
                    let second ← v6.cut s2 i2
                    let s3 ← Array.index_usize invoking 2#usize
                    let i3 := Slice.len first
                    let i4 ← room - i3
                    let i5 := Slice.len second
                    let i6 ← i4 - i5
                    let third ← v6.cut s3 i6
                    v6.send mem { settled with limit := l } (fixed.source, c0.address) rep.error
                      (Array.make 3#usize [first, second, third])
                  else ok { settled with limit := l }
                else ok settled
            else ok host) = v6.report mem host now cast invoking rep →
          ∃ (h' : _) (owe : Option StackBoundary.Frame) (ring : _) (left : Whole.State)
        (drops : List StackBoundary.Frame),
            v6.report mem host now cast invoking rep = ok h' ∧
            ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops ∧
            HostSameCore host h' ∧
            h'.limit.last.val ≤ max host.limit.last.val now.val ∧
            Owes mem h'.icmp (left.owed ++ owe.toList) ∧
            h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
            LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
            match owe with
            | none =>
                v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
                ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
                (e6.held = [] ∧ h' = host) ∨
                (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of gw e6 src_ = none ∧ h' = host ∧
                  v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
                  ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
                  ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
                    ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                      from_.val = v6Dst (wire inv0.val))) ∨
                (ring.len.val = ring.count.val ∧ h' = { host with icmp := ring }) ∨
                ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
            | some f =>
                v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
                v6IsMulticast (v6Src (wire inv0.val)) = false ∧
                ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
                Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
                f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ Goes6
                    (hop6Of gw e6 src_) src_ f) ∧
                Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
                ∃ pk x,
                  (match rep.error with
                   | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
                   | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
                   | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
                   | _ => False) ∧
                  (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
                  Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
                  pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
                  Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
        intro isUni hisUni hrep_eq
        by_cases hgrp : ((bm_d || !isUni) && !rep.group) = true
        · rw [v6_if_t hgrp] at hrep_eq
          obtain ⟨hmc_or, hrgf⟩ := (hcond_eq isUni).mp hgrp
          have hgrp_c : (v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false :=
            ⟨hmc_or.imp id (fun h hf => by rw [hisUni.mpr hf] at h; cases h), hrgf⟩
          exact ⟨host, none, _, q, [], hrep_eq.symm, .unneeded, hostSameCore_refl host, le_max_left _ _, by simpa using howes, rfl, rfl,
            by simpa using hlim, Or.inr (Or.inr (Or.inr (Or.inl hgrp_c)))⟩
        · rw [v6_if_f hgrp] at hrep_eq
          have hallow : (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true := by
            by_cases hrg : rep.group = true
            · exact Or.inr hrg
            · have hrgf : rep.group = false := Bool.eq_false_iff.mpr hrg
              have hnf := mt (hcond_eq isUni).mpr hgrp
              cases hmd : v6IsMulticast (v6Dst (wire inv0.val))
              · cases hi : isUni
                · exfalso; exact hnf ⟨Or.inr hi, hrgf⟩
                · exact Or.inl ⟨rfl, hisUni.mp hi⟩
              · exfalso; exact hnf ⟨Or.inl hmd, hrgf⟩
          obtain ⟨h', owe, ring, left, drops, hinner, prefix_, hcore', hlast', howes', hcnt', hsz', hlim', hpost⟩ :=
            v6_report_inner_spec_3 mem c e4 e6 g4 g6 gw host q now hml hcfg hok haddr6
              checks howes hsz_ge hpath hadd_cap hlim hmono inv0 inv1 inv2 fixed (hnh6 _ hsrc) hs_nz hs_nl hs_nm hdst_nl_u rep hrep_msg
          refine ⟨h', owe, ring, left, drops, hrep_eq.symm.trans hinner, prefix_, hcore', hlast', howes', hcnt', hsz', hlim', ?_⟩
          cases owe with
          | none =>
            rcases hpost with h1 | ⟨h2, hheq, from_, hfe, hfu⟩ | h3 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨fixed.source, hsrc, h2, hheq, hvs_nz, hvs_nl, hvs_nm, hallow, from_, hfe, fun hu => ?_⟩)))))
              rw [← hdst_bv] at hu; rw [hfu hu, hdst]
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
          | some f =>
            rw [hdst_bv] at hpost
            obtain ⟨limited, short, fits, goes, rest⟩ := hpost
            exact ⟨hvs_nz, hvs_nl, hvs_nm, hallow, limited, short, fits, ⟨fixed.source, hsrc, goes⟩, rest⟩
      cases cast with
      | Unicast =>
        refine hrun_inner true (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Multicast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm
      | Broadcast =>
        refine hrun_inner false (by simp) ?_
        unfold v6.report
        exact (v6_step_bind hi0 (v6_step_bind hfix_ok (v6_step_bind hbm_s (by rw [v6_if_f hbad_s]; exact v6_step_bind hbm_d rfl)))).symm

/-- Single-slice corollary of `v6_report_spec_3`. -/
theorem v6_report_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (gw : U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : IpLayerTop.RoutedConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    {t : Nat} (checks : ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) host q now t)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hpath : e6.held ≠ [] → ∀ to_, ∃ path, Host.payload_max6 mem host to_ = ok path ∧ 1240 ≤ path.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (hnh6 : ∀ src : U128, src.val = v6Src (wire inv0.val) → Host.next_hop6 mem host src =
      ok ((hop6Of gw e6 src).map fun y => .V6 (core.num.U128.to_be_bytes y)))
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    ∃ (h' : _) (owe : Option StackBoundary.Frame) (ring : _) (left : Whole.State)
        (drops : List StackBoundary.Frame),
      v6.report mem host now cast (Array.make 3#usize [inv0, emp, emp]) rep = ok h' ∧
      ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops ∧
      HostSameCore host h' ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (left.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6.held = [] ∧ h' = host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of gw e6 src_ = none ∧ h' = host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
              ((nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (ring.len.val = ring.count.val ∧ h' = { host with icmp := ring }) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
          v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ Goes6
              (hop6Of gw e6 src_) src_ f) ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv ((wire inv0.val).take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro emp
  have hemp_v : emp.val = [] := rfl
  simpa only [hemp_v, List.append_nil] using
    v6_report_spec_3 mem c e4 e6 g4 g6 gw host q now cast hml hcfg hok haddr6 checks howes hsz_ge hpath hadd_cap
      hlim hmono inv0 emp emp h40 hv6 hdst_nl hnh6 rep hrep_msg

/-! ## `v6.parameter` (100% unconditional Parameter Problem refinement) -/

/-- The fixed IPv6 header fields of the first `n` octets of `b` are those of `b`. -/
structure FixedHeaderPrefix (b : Bytes) (n : Nat) : Prop where
  version : v6Version (b.take n) = v6Version b
  source : v6Src (b.take n) = v6Src b
  destination : v6Dst (b.take n) = v6Dst b
  next_header : v6NextHeader (b.take n) = v6NextHeader b
  payload_length : v6PayloadLength (b.take n) = v6PayloadLength b

theorem v6_fixed_header_prefix (b : Bytes) (n : Nat) (h40 : 40 ≤ n) :
    FixedHeaderPrefix b n := by
  have hb : ∀ i < 40, byteAt (b.take n) i = byteAt b i := fun i hi => by
    unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
  have hbe : ∀ off len, off + len ≤ 40 → beNat (b.take n) off len = beNat b off len := fun off len h => by
    unfold beNat; apply List.foldl_ext; intro acc k hk
    have hk' := List.mem_range.mp hk; rw [hb (off + k) (by omega)]
  exact
    { version := by unfold v6Version; rw [hb 0 (by omega)]
      source := by unfold v6Src; exact hbe 8 16 (by omega)
      destination := by unfold v6Dst; exact hbe 24 16 (by omega)
      next_header := by unfold v6NextHeader; rw [hb 6 (by omega)]
      payload_length := by unfold v6PayloadLength be16; exact hbe 4 2 (by omega) }

end IpLayerV6
