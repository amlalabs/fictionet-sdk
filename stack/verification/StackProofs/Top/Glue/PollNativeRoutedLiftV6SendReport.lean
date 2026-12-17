import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire6

/-! IPv6 send and report preserve the masked IPv4 Redirect and route-cache fields. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftV6SendReport

variable {R MB : Usize}

private theorem bind_v6a {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

private theorem bind_pair_inv6 {α β γ : Type} {x : Result (α × β)} {f : α → β → Result γ} {c : γ}
    (h : (do let (a, b) ← x; f a b) = ok c) : ∃ a b, x = ok (a, b) ∧ f a b = ok c := by
  obtain ⟨⟨a, b⟩, hx, hf⟩ := Library.bind_ok_inv h; exact ⟨a, b, hx, hf⟩

/-- Clear IPv4 Redirect/cache fields without touching any IPv6 field. -/
def clearV4Host (h : StackHost R MB) : StackHost R MB :=
  { h with redirect4_set := false, last4 := (0#u32, none) }

/-- Restore IPv4 Redirect/cache fields from `orig` onto an IPv6-updated host `h'`. -/
def restoreV4Host (orig h' : StackHost R MB) : StackHost R MB :=
  { h' with redirect4_set := orig.redirect4_set, last4 := orig.last4 }

/-- `v6.send` commutes with clearing/restoring `redirect4_set` and `last4`. -/
theorem v6_send_clearV4
    (host h' : StackHost R MB) (to_ from_ : U128)
    (msg : fictionet_proto_ip.icmp.Message) (arr : Std.Array (Slice U8) 3#usize) (room : Usize)
    (hRun : v6.send (ipMem R MB) (clearV4Host host) (to_, from_) msg arr room = ok h') :
    v6.send (ipMem R MB) host (to_, from_) msg arr room = ok (restoreV4Host host h') := by
  unfold v6.send at hRun ⊢
  obtain ⟨s0, hs0, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs0 ?_
  by_cases hg0 : Slice.len s0 > room
  · simp only [hg0, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
  · simp only [hg0, ↓reduceIte] at hRun ⊢
    obtain ⟨s1, hs1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs1 ?_
    obtain ⟨rem1, hrem1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hrem1 ?_
    by_cases hg1 : Slice.len s1 > rem1
    · simp only [hg1, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
    · simp only [hg1, ↓reduceIte] at hRun ⊢
      obtain ⟨s2, hs2, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs2 ?_
      obtain ⟨rem1b, hrem1b, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hrem1b ?_
      obtain ⟨rem2, hrem2, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hrem2 ?_
      by_cases hg2 : Slice.len s2 > rem2
      · simp only [hg2, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
      · simp only [hg2, ↓reduceIte] at hRun ⊢
        obtain ⟨i5, hi5, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi5 ?_
        obtain ⟨at0, hat0, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hat0 ?_
        obtain ⟨at1, hat1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hat1 ?_
        obtain ⟨lenU, hlenU, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hlenU ?_
        have hnh6 : Host.next_hop6 (ipMem R MB) host to_ = Host.next_hop6 (ipMem R MB) (clearV4Host host) to_ := rfl
        obtain ⟨hop, hhop, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a (hnh6.trans hhop) ?_
        cases hop with
        | none => simp only [ok.injEq] at hRun ⊢; subst hRun; rfl
        | some nh =>
          obtain ⟨placeOpt, back, hslot, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a hslot ?_
          cases placeOpt with
          | none => simp only [ok.injEq] at hRun ⊢; subst hRun; rfl
          | some place =>
            change (if lenU > Slice.len place then ok { host with icmp := back (some place) } else _) =
              ok (restoreV4Host host h')
            by_cases hgt : lenU > Slice.len place
            · simp only [hgt, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
            · simp only [hgt, ↓reduceIte] at hRun ⊢
              obtain ⟨out, b0, h0, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h0 ?_
              obtain ⟨i7, hi7, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi7 ?_
              obtain ⟨s3, b1, h1, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h1 ?_
              obtain ⟨s4, h2, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a h2 ?_
              obtain ⟨i8, hi8, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi8 ?_
              obtain ⟨i9, hi9, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi9 ?_
              obtain ⟨s5, b2, h3, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h3 ?_
              obtain ⟨s6, h4, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a h4 ?_
              obtain ⟨i10, hi10, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi10 ?_
              obtain ⟨s7, b3, h5, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h5 ?_
              obtain ⟨s8, h6, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a h6 ?_
              obtain ⟨s9, b4, h7, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h7 ?_
              obtain ⟨ok1, s10, h8, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h8 ?_
              cases ok1 with
              | Err _ => simp only [ok.injEq] at hRun ⊢; subst hRun; rfl
              | Ok i22 =>
                change (match i22.val with | 8 => _ | _ => _) = ok h' at hRun
                change (match i22.val with | 8 => _ | _ => _) = ok (restoreV4Host host h')
                by_cases h8v : i22.val = 8
                · rw [h8v] at hRun ⊢
                  obtain ⟨s11, b5, h9, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h9 ?_
                  obtain ⟨ok2, s12, h10, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h10 ?_
                  obtain ⟨ok3, out6, h11, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a h11 ?_
                  cases ok3 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
                  | true =>
                    simp only [↓reduceIte] at hRun ⊢
                    obtain ⟨icmp', hpush, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hpush ?_
                    simp only [ok.injEq] at hRun ⊢; subst hRun; rfl
                · rcases i22 with ⟨bv_i22⟩
                  have hne8 : bv_i22.toNat ≠ 8 := h8v
                  change (match bv_i22.toNat with | 8 => _ | _ => _) = ok h' at hRun
                  rcases hn_c : bv_i22.toNat with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl
                  · exact absurd hn_c hne8
                  · simp only [hn_c, ok.injEq] at hRun ⊢; subst hRun; rfl

private theorem v6_report_send_branch_clearV4
    (host h' : StackHost R MB) (now : U64) (s : Slice U8) (invoking : Std.Array (Slice U8) 3#usize)
    (src dst : U128) (err : fictionet_proto_ip.icmp.Message)
    (hRun : (do
        let o1 ← Host.next_hop6 (ipMem R MB) (clearV4Host host) src
        if core.option.Option.is_none o1 then ok (clearV4Host host)
        else if (clearV4Host host).icmp.len >= (clearV4Host host).icmp.count then ok (clearV4Host host)
        else
          let (b4, l) ← icmp.Limit.take (clearV4Host host).limit now
          if b4 then
            let i ← v6.MTU_MIN - v6.HEADER
            let room ← i - 8#usize
            let first ← v6.cut s room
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
            v6.send (ipMem R MB) { clearV4Host host with limit := l } (src, dst) err
              (Array.make 3#usize [first, second, third]) room
          else ok { clearV4Host host with limit := l }) = ok h') :
    (do
        let o1 ← Host.next_hop6 (ipMem R MB) host src
        if core.option.Option.is_none o1 then ok host
        else if host.icmp.len >= host.icmp.count then ok host
        else
          let (b4, l) ← icmp.Limit.take host.limit now
          if b4 then
            let i ← v6.MTU_MIN - v6.HEADER
            let room ← i - 8#usize
            let first ← v6.cut s room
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
            v6.send (ipMem R MB) { host with limit := l } (src, dst) err
              (Array.make 3#usize [first, second, third]) room
          else ok { host with limit := l }) = ok (restoreV4Host host h') := by
  have hnh6 : Host.next_hop6 (ipMem R MB) host src = Host.next_hop6 (ipMem R MB) (clearV4Host host) src := rfl
  obtain ⟨o1, ho1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a (hnh6.trans ho1) ?_
  by_cases hnone : core.option.Option.is_none o1 = true
  · simp only [hnone, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
  · simp only [hnone] at hRun ⊢
    by_cases hfull : host.icmp.len >= host.icmp.count
    · simp only [clearV4Host, hfull, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
    · simp only [clearV4Host, hfull, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
      obtain ⟨b4, l, hlim, hRun⟩ := bind_pair_inv6 hRun; refine bind_v6a hlim ?_
      cases b4 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
      | true =>
        simp only [↓reduceIte] at hRun ⊢
        obtain ⟨i, hi, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi ?_
        obtain ⟨room, hroom, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hroom ?_
        obtain ⟨first, hfirst, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hfirst ?_
        obtain ⟨s1, hs1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs1 ?_
        obtain ⟨i2, hi2, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi2 ?_
        obtain ⟨second, hsec, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hsec ?_
        obtain ⟨s2, hs2, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs2 ?_
        obtain ⟨i4, hi4, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi4 ?_
        obtain ⟨i6, hi6, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hi6 ?_
        obtain ⟨third, hth, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hth ?_
        exact v6_send_clearV4 { host with limit := l } h' src dst err (Array.make 3#usize [first, second, third]) room hRun

/-- `v6.report` commutes with clearing/restoring `redirect4_set` and `last4`. -/
theorem v6_report_clearV4
    (host h' : StackHost R MB) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (invoking : Std.Array (Slice U8) 3#usize) (report : v6.Report6)
    (hRun : v6.report (ipMem R MB) (clearV4Host host) now cast invoking report = ok h') :
    v6.report (ipMem R MB) host now cast invoking report = ok (restoreV4Host host h') := by
  unfold v6.report at hRun ⊢
  obtain ⟨s, hs, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hs ?_
  obtain ⟨o, ho, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a ho ?_
  cases o with
  | none => simp only [ok.injEq] at hRun ⊢; subst hRun; rfl
  | some fixed =>
    obtain ⟨b, hb, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hb ?_
    by_cases hbad : ((fixed.source = 0#u128) || (fixed.source = 1#u128)) || b
    · simp only [hbad, ↓reduceIte, ok.injEq] at hRun ⊢; subst hRun; rfl
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
      obtain ⟨b1, hb1, hRun⟩ := Library.bind_ok_inv hRun; refine bind_v6a hb1 ?_
      have hbody : ∀ (flag : Bool),
          (if (b1 || !flag) && !report.group then ok (clearV4Host host)
           else do
             let b2 ← v6.Host.own6 (ipMem R MB) (clearV4Host host) fixed.destination
             if b2 then do
               let o1 ← Host.next_hop6 (ipMem R MB) (clearV4Host host) fixed.source
               if core.option.Option.is_none o1 then ok (clearV4Host host)
               else if (clearV4Host host).icmp.len >= (clearV4Host host).icmp.count then ok (clearV4Host host)
               else
                 let (b4, l) ← icmp.Limit.take (clearV4Host host).limit now
                 if b4 then
                   let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                   let first ← v6.cut s room; let s1 ← Array.index_usize invoking 1#usize
                   let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
                   let s2 ← Array.index_usize invoking 2#usize
                   let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                   let third ← v6.cut s2 i6
                   v6.send (ipMem R MB) { clearV4Host host with limit := l } (fixed.source, fixed.destination) report.error
                     (Array.make 3#usize [first, second, third]) room
                 else ok { clearV4Host host with limit := l }
             else if (clearV4Host host).v6_len > 0#usize then do
               let s1 ← (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref (clearV4Host host).v6
               let c ← Slice.index_usize s1 0#usize
               let o1 ← Host.next_hop6 (ipMem R MB) (clearV4Host host) fixed.source
               if core.option.Option.is_none o1 then ok (clearV4Host host)
               else if (clearV4Host host).icmp.len >= (clearV4Host host).icmp.count then ok (clearV4Host host)
               else
                 let (b4, l) ← icmp.Limit.take (clearV4Host host).limit now
                 if b4 then
                   let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                   let first ← v6.cut s room; let s2 ← Array.index_usize invoking 1#usize
                   let i2 ← room - Slice.len first; let second ← v6.cut s2 i2
                   let s3 ← Array.index_usize invoking 2#usize
                   let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                   let third ← v6.cut s3 i6
                   v6.send (ipMem R MB) { clearV4Host host with limit := l } (fixed.source, c.address) report.error
                     (Array.make 3#usize [first, second, third]) room
                 else ok { clearV4Host host with limit := l }
             else ok (clearV4Host host)) = ok h' →
          (if (b1 || !flag) && !report.group then ok host
           else do
             let b2 ← v6.Host.own6 (ipMem R MB) host fixed.destination
             if b2 then do
               let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
               if core.option.Option.is_none o1 then ok host
               else if host.icmp.len >= host.icmp.count then ok host
               else
                 let (b4, l) ← icmp.Limit.take host.limit now
                 if b4 then
                   let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                   let first ← v6.cut s room; let s1 ← Array.index_usize invoking 1#usize
                   let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
                   let s2 ← Array.index_usize invoking 2#usize
                   let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                   let third ← v6.cut s2 i6
                   v6.send (ipMem R MB) { host with limit := l } (fixed.source, fixed.destination) report.error
                     (Array.make 3#usize [first, second, third]) room
                 else ok { host with limit := l }
             else if host.v6_len > 0#usize then do
               let s1 ← (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
               let c ← Slice.index_usize s1 0#usize
               let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
               if core.option.Option.is_none o1 then ok host
               else if host.icmp.len >= host.icmp.count then ok host
               else
                 let (b4, l) ← icmp.Limit.take host.limit now
                 if b4 then
                   let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                   let first ← v6.cut s room; let s2 ← Array.index_usize invoking 1#usize
                   let i2 ← room - Slice.len first; let second ← v6.cut s2 i2
                   let s3 ← Array.index_usize invoking 2#usize
                   let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                   let third ← v6.cut s3 i6
                   v6.send (ipMem R MB) { host with limit := l } (fixed.source, c.address) report.error
                     (Array.make 3#usize [first, second, third]) room
                 else ok { host with limit := l }
             else ok host) = ok (restoreV4Host host h') := by
        intro flag hB
        by_cases hsup : ((b1 || !flag) && !report.group) = true
        · simp only [hsup, ↓reduceIte, ok.injEq] at hB ⊢; subst hB; rfl
        · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at hB ⊢
          have hown : v6.Host.own6 (ipMem R MB) host fixed.destination =
              v6.Host.own6 (ipMem R MB) (clearV4Host host) fixed.destination := rfl
          obtain ⟨b2, hb2, hB⟩ := Library.bind_ok_inv hB; refine bind_v6a (hown.trans hb2) ?_
          cases b2 with
          | true => exact v6_report_send_branch_clearV4 host h' now s invoking fixed.source fixed.destination report.error hB
          | false =>
            by_cases hpos : host.v6_len > 0#usize
            · simp only [clearV4Host, hpos, ↓reduceIte] at hB ⊢
              obtain ⟨s1, hs1, hB⟩ := Library.bind_ok_inv hB; refine bind_v6a hs1 ?_
              obtain ⟨c, hc, hB⟩ := Library.bind_ok_inv hB; refine bind_v6a hc ?_
              exact v6_report_send_branch_clearV4 host h' now s invoking fixed.source c.address report.error hB
            · simp only [clearV4Host, hpos, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hB ⊢; subst hB; rfl
      cases cast with
      | Unicast => exact hbody true hRun
      | Multicast => exact hbody false hRun
      | Broadcast => exact hbody false hRun

end RoutedLiftV6SendReport

end StackGlue.Poll
