import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk

/-! # IP layer proofs: V4 Base

This file: `v4_send_spec`, `acquisition_meaning_fields`, `acceptedAcquiring4_not_addressed`, `acceptedAcquiring4_whole`, `addr4_from_header`, `unicast_top_iff`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `v4.send` of the ICMPv4 message `msg` (read as `x`) with body `data` from `from_` to
`to_` leaves in the host `h'`: every field but the ICMP ring as it was, and either nothing
queued or the frame `f` carrying the datagram `out` queued for the next hop `nh`. -/
structure V4SendPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.send mem s.host (from_, to_) msg data = ok h'
  config : h'.config = s.host.config
  v4 : h'.v4 = s.host.v4
  v4_len : h'.v4_len = s.host.v4_len
  v6 : h'.v6 = s.host.v6
  v6_len : h'.v6_len = s.host.v6_len
  last4 : h'.last4 = s.host.last4
  last6 : h'.last6 = s.host.last6
  limit : h'.limit = s.host.limit
  limit4 : h'.limit4 = s.host.limit4
  now : h'.now = s.host.now
  payload_max : h'.payload_max = s.host.payload_max
  redirect4_src : h'.redirect4_src = s.host.redirect4_src
  redirect4_dst : h'.redirect4_dst = s.host.redirect4_dst
  redirect4_tos : h'.redirect4_tos = s.host.redirect4_tos
  redirect4_set : h'.redirect4_set = s.host.redirect4_set
  redirect4_gw : h'.redirect4_gw = s.host.redirect4_gw
  groups4_len : h'.groups4_len = s.host.groups4_len
  groups6_len : h'.groups6_len = s.host.groups6_len
  groups4 : h'.groups4 = s.host.groups4
  groups6 : h'.groups6 = s.host.groups6
  want_wake : h'.want_wake = s.host.want_wake
  icmp_count : h'.icmp.count = s.host.icmp.count
  outcome :
    ((c.mtu.val < 28 + data.length ∨
        hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = none ∨
        s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
     (∃ nh f out,
       28 + data.length ≤ c.mtu.val ∧
       hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = some nh ∧
       s.host.icmp.len.val < s.host.icmp.count.val ∧
       Carries4 out f ∧
       Ipv4Whole out ∧
       out.header.ihl.toNat = 5 ∧
       out.header.tos.toNat = 0 ∧
       out.header.totalLength.toNat = 28 + data.length ∧
       out.header.identification.toNat = 0 ∧
       out.header.df = true ∧
       out.header.mf = false ∧
       out.header.fragmentOffset.toNat = 0 ∧
       out.header.ttl.toNat = c.hop_limit.val ∧
       out.header.protocol.toNat = 1 ∧
       out.header.src = from_.bv ∧
       out.header.dst = to_.bv ∧
       out.header.options = [] ∧
       Icmp4Encodes x out.payload ∧
       f.nextHop = natBytes 4 nh.val ∧
       f.bytes.length = 28 + data.length ∧
       f.tos = 0 ∧
       OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f ∧
       IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)))

/-- `v4::send`: builds an atomic (`DF=1, ID=0`) ICMPv4 message inside an IPv4 header
and queues it in `host.icmp`. Preserves `IpInv` on every branch and, whenever a
frame is queued, yields the exact `Ipv4Datagram` + `OwedFrameOk` + `Carries4`
(unconditionally via `firstHop4_of_hop4For`, with zero routing side-conditions). -/
theorem v4_send_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h', V4SendPost mem c e4 e6 g4 g6 s q from_ to_ msg data x h' := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg : s.host.config = c := hinv.cfgEq
  have hadd_c : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := hinv.icmpCountHalf
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    have h : 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ := by step as ⟨x, hx⟩; exact hx
    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  have hv4_send_let : v4.send mem s.host (from_, to_) msg data = (do
      let i ← v4.HEADER + 8#usize
      let i1 := Slice.len data
      let length ← i + i1
      if length > s.host.config.mtu then ok s.host
      else
        let o ← Host.next_hop4_for mem s.host from_ to_ 0#u8
        match o with
        | none => ok s.host
        | some hop =>
          let (o1, slot_back) ← icmp.Icmp.slot mem s.host.icmp
          match o1 with
          | none => let i2 := slot_back none; ok { s.host with icmp := i2 }
          | some place =>
            let i2 := Slice.len place
            if length > i2 then let i3 := slot_back o1; ok { s.host with icmp := i3 }
            else
              let (out, index_mut_back) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) place
                  { «end» := length }
              let (s0, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out
                  { start := i }
              let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 data
              let out1 := index_mut_back1 s1
              let (s2, index_mut_back2) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1
                  { start := v4.HEADER }
              let (r, s3) ←
                fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2
              let (b, s4) ←
                match r with
                | core.result.Result.Ok i3 =>
                  do
                  let b1 ← match i3.val with
                             | 8 => ok true
                             | _ => ok false
                  ok (b1, s3)
                | core.result.Result.Err _ => ok (false, s3)
              if b then
                let out2 := index_mut_back2 s4
                let (s5, index_mut_back3) ←
                  core.slice.index.Slice.index_mut
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out2
                    { start := v4.HEADER }
                let (_, s6) ← fictionet_proto_ip.icmp.seal4 s5
                let out3 := index_mut_back3 s6
                let (b1, out4) ←
                  fictionet_proto_ip.ipv4.write out3
                    { tos := 0#u8, identification := 0#u16,
                      dont_fragment := true, ttl := s.host.config.hop_limit,
                      protocol := v4.ICMP, source := from_, destination := to_ }
                if b1 then
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  let i4 ← icmp.Icmp.push mem i3 length hop
                  ok { s.host with icmp := i4 }
                else
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  ok { s.host with icmp := i3 }
              else
                let out2 := index_mut_back2 s4
                let place1 := index_mut_back out2
                let i3 := slot_back (some place1)
                ok { s.host with icmp := i3 }) := rfl
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, {
      run := ?_,
      config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl, last4 := rfl,
      last6 := rfl, limit := rfl, limit4 := rfl, now := rfl, payload_max := rfl,
      redirect4_src := rfl, redirect4_dst := rfl, redirect4_tos := rfl, redirect4_set := rfl,
      redirect4_gw := rfl, groups4_len := rfl, groups6_len := rfl, groups4 := rfl,
      groups6 := rfl, want_wake := rfl,
      icmp_count := rfl,
      outcome := Or.inl ⟨Or.inl hbig, hinv⟩ }⟩
    rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
    rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte]
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSize.1
    obtain ⟨hop, hhop, hhop_eq⟩ := ok_of_spec
      (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ to_ 0#u8)
    rw [hcfg, hs4eq] at hhop_eq
    cases hcase : hop4For c e4 (redirOf s.host) from_ to_ 0#u8 with
    | none =>
      rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
      refine ⟨s.host, {
        run := ?_,
        config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl, last4 := rfl,
        last6 := rfl, limit := rfl, limit4 := rfl, now := rfl, payload_max := rfl,
        redirect4_src := rfl, redirect4_dst := rfl, redirect4_tos := rfl, redirect4_set := rfl,
        redirect4_gw := rfl, groups4_len := rfl, groups6_len := rfl, groups4 := rfl,
        groups6 := rfl, want_wake := rfl,
        icmp_count := rfl,
        outcome := Or.inl ⟨Or.inr (Or.inl hcase), hinv⟩ }⟩
      rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
      rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok]
    | some nh =>
      rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
      by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ :=
          slot_full mem s.host.icmp q.owed hinv.owed hadd_c hfull
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with icmp := back none }
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } q :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            groups4 := hinv.groups4, groups6 := hinv.groups6,
            last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
            reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
            owed := by simpa [h', hback_eq] using hinv.owed,
            icmpCountHalf := by simpa [h', hback_eq] using hinv.icmpCountHalf,
            icmpSize := by simpa [h', hback_eq] using hinv.icmpSize,
            owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
            paths := hinv.paths, sent4Atomic := hinv.sent4Atomic,
            heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
            frozen := hinv.frozen_of rfl rfl rfl (by simp [h', hback_eq]) rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu,
            pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
        refine ⟨h', {
          run := ?_,
          config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl, last4 := rfl,
          last6 := rfl, limit := rfl, limit4 := rfl, now := rfl, payload_max := rfl,
          redirect4_src := rfl, redirect4_dst := rfl, redirect4_tos := rfl, redirect4_set := rfl,
          redirect4_gw := rfl, groups4_len := rfl, groups6_len := rfl, groups4 := rfl,
          groups6 := rfl, want_wake := rfl,
          icmp_count := by simp [h', hback_eq],
          outcome := Or.inl ⟨Or.inr (Or.inr hfull), hinv'⟩ }⟩
        rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
        rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok, hslot]; rfl
      · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by
          have := hinv.owed.2.2.1; omega
        obtain ⟨place, back, hslotPost⟩ :=
          slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hadd_c hlt_c
        have hslot := hslotPost.run; have hplen := hslotPost.slot_length
        have hback_all := hslotPost.write_back
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [hlenU_val] using hfit_sz
        obtain ⟨⟨out0, back0⟩, hidx0, hout0_eq, hout0_len, hback0⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
              place { «end» := lenU } ⦃ p =>
              p.1.val = place.val.slice 0 lenU.val ∧ p.1.length = lenU.val ∧
              ∀ s', (p.2 s').val = place.val.setSlice! 0 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        obtain ⟨⟨s_d, back1⟩, hidx1, hsd_eq, hsd_len, hback1⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out0 { start := 28#usize } ⦃ p =>
              p.1.val = out0.val.drop 28 ∧ p.1.length = out0.length - 28 ∧
              ∀ s', (p.2 s').val = out0.val.setSlice! 28 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hsd_eq_d : s_d.length = data.length := by rw [hsd_len, hout0_len, hlenU_val]; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by
            simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, hlenU_val] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by
            simpa [Slice.length, hlenU_val] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨⟨s2, back2⟩, hidx2, hs2_eq, hs2_len, hback2⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out1 { start := 20#usize } ⦃ p =>
              p.1.val = out1.val.drop 20 ∧ p.1.length = out1.length - 20 ∧
              ∀ s', (p.2 s').val = out1.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs2_len_eq : s2.length = 8 + data.length := by rw [hs2_len, hout1_len]; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by
          rw [hs2_eq, List.drop_drop]; simpa using hout1_drop28
        have hwf_msg : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
            | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
            | .V4ParameterProblem c p =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
                (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
            | .V4TimestampRequest _ | .V4TimestampReply _ => s2.length = 20
            | .V4InformationRequest _ | .V4InformationReply _ => s2.length = 8
            | _ => True := by
          have hq_eq : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg <;> simp only [hq_eq] at hmsg_ok hquote_ok ⊢
          all_goals trivial
        obtain ⟨⟨r_w, s3⟩, hw_icmp, hwrite_ok⟩ := ok_of_spec
          (IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s2)
        have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
          cases r_w with
          | Ok nw =>
            obtain ⟨_, _, _, _, _, _, _, hnf, _, hs3l, _⟩ := hwrite_ok
            refine ⟨nw, rfl, ?_, hs3l⟩
            cases msg with
            | V4EchoReply e => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | V4DestinationUnreachable code mtu =>
              cases mtu with
              | Unused => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
              | Mtu _ => simp at hmsg_ok
            | V4TimeExceeded code => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable code mtu =>
                cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | V4TimeExceeded code => exact hmsg_ok.1
              | _ => simp at hmsg_ok)
            rw [ho'] at hw_icmp
            have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
              simpa only [Result.ok.injEq] using hw_icmp
            exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
        obtain ⟨nw, rfl, hnw8, hlen3_s2⟩ := hr_w_ok
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨⟨ok_s, s6⟩, hseal, hlen3, _, _⟩ := ok_of_spec (IcmpChecksum.icmp4_seal s3)
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨hoks, hlen6, hdrop_i, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨⟨s5, back3⟩, hidx3, hs5_eq, hs5_len, hback3⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out2 { start := 20#usize } ⦃ p =>
              p.1.val = out2.val.drop 20 ∧ p.1.length = out2.length - 20 ∧
              ∀ s', (p.2 s').val = out2.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs5_is_s3 : s5 = s3 := by
          have hs5_v : s5.val = s3.val := by
            rw [hs5_eq, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hback2]]
            have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
            have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
            rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
          have listn_len : ∀ {n : Nat} (x : Data.ListN.ListN U8 n), x.toList.length = n := by
            intro n x
            induction x with
            | nil => rfl
            | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
          have listn_eq : ∀ {n : Nat} {x y : Data.ListN.ListN U8 n}, x.toList = y.toList → x = y := by
            intro n x y
            induction x with
            | nil => cases y; intro _; rfl
            | cons a xs ih =>
              cases y with
              | cons b ys =>
                intro h
                simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
                rw [h.1, ih h.2]
          cases s5 with | mk l5 a5 b5 =>
          cases s3 with | mk l3 a3 b3 =>
          have hl : l5 = l3 := by
            rw [← listn_len a5, ← listn_len a3]
            exact congrArg List.length hs5_v
          subst hl
          have ha : a5 = a3 := listn_eq hs5_v
          subst ha; rfl
        rw [← hs5_is_s3] at hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hback3]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨⟨bw4, out4⟩, hw4, hbw4_spec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out3 og4)
        have hbw4_t : bw4 = true := by
          cases bw4 with
          | false => exact False.elim (hbw4_spec.2 ⟨by omega, by omega⟩)
          | true => rfl
        subst hbw4_t
        dsimp only at hbw4_spec
        obtain ⟨_, _, hlen4, hdrop4, dg, henc4, hfields4⟩ := hbw4_spec
        obtain ⟨hihl4, htot4, htos4, hid4, _, hdf4, hmf4, hfo4, httl4, hpr4, hsrc4, hdst4, hopts4, hpay4⟩ := hfields4
        have hpay_eq : dg.payload = wire s6.val := by
          rw [hpay4, ← wire_eq, ← wire_drop, hout3_drop20]
        have hx_eq : Icmp4Encodes x dg.payload := by
          rw [hpay_eq]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply e =>
            simp only at hmsg_ok; subst hmsg_ok
            simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable code mtu =>
            cases mtu with
            | Unused =>
              obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
              simpa [wire, hd8, hbv8] using henc_i
            | Mtu _ => simp at hmsg_ok
          | V4TimeExceeded code =>
            obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
            simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at hmsg_ok
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hlen4.trans hout3_len
          unfold List.setSlice!
          have hle_p : lenU.val ≤ place.val.length := hlen_le_pl
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hle_p]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        have htake_eq : wire (place1.val.take lenU.val) = wire out4.val := by rw [hplace1_take]
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, htake_eq]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hlen4.trans hout3_len
        have hv4_all : byteAt f.bytes 0 / 16 = 4 := by
          have hv4_b : v4Version f.bytes = 4 := by
            by_contra hne
            have h1 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out4.val).length ≥ 1 := by
              change f.bytes.length ≥ 1; omega
            exact henc4.1 .badVersion ⟨h1, hne⟩
          unfold v4Version at hv4_b; exact hv4_b
        have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
          rintro ⟨_, h6⟩; omega
        have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          have hlen_ge20 : 20 ≤ f.bytes.length := by omega
          have hsrc_f : source4 f.bytes = natBytes 4 from_.val := by
            have h4 : (source4 f.bytes).length = 4 := by simp [source4, slice]; omega
            have hb_src : v4Src f.bytes = from_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hsrc4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Src f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 12 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (source4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (source4 f.bytes) 0 4 = v4Src f.bytes := by
              unfold source4 v4Src be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_src, Nat.mod_eq_of_lt (u32_lt from_)]
          have hdst_f : destination4 f.bytes = natBytes 4 to_.val := by
            have h4 : (destination4 f.bytes).length = 4 := by simp [destination4, slice]; omega
            have hb_dst : v4Dst f.bytes = to_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hdst4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Dst f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 16 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (destination4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (destination4 f.bytes) 0 4 = v4Dst f.bytes := by
              unfold destination4 v4Dst be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_dst, Nat.mod_eq_of_lt (u32_lt to_)]
          have htos_f : v4Tos f.bytes = 0 := by
            unfold ipv4Meaning at hmd; dsimp only at hmd
            split at hmd
            · split at hmd
              · cases hmd
                have h1 := htos4
                simp only [BitVec.toNat_ofNat] at h1
                have hlt : v4Tos f.bytes < 256 := Ipv4Decode.byteAt_lt f.bytes 1
                rw [Nat.mod_eq_of_lt hlt] at h1
                exact h1
              · cases hmd
            · cases hmd
          simp [Whole.key4, hsrc_f, hdst_f, htos_f]
        have hhl_f : v4HeaderLen f.bytes = 20 := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          unfold ipv4Meaning at hmd; dsimp only at hmd
          split at hmd
          · split at hmd
            · cases hmd
              have h1 := hihl4
              simp only [BitVec.toNat_ofNat] at h1
              have hlt : v4Ihl f.bytes < 16 := by
                unfold v4Ihl; have := Ipv4Decode.byteAt_lt f.bytes 0; omega
              rw [Nat.mod_eq_of_lt hlt] at h1
              unfold v4HeaderLen; omega
            · cases hmd
          · cases hmd
        have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
          unfold OwedFrameOk
          have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
            decide_eq_false hnot6
          refine ⟨by omega, rfl,
            fun _ => ⟨⟨dg, by rw [← ipv4Meaning_sending_eq_recv_no_opts _ hhl_f]; exact henc4.2.2.2.2, hdf4, hmf4, hfo4⟩, hv4_all⟩,
            fun st hst => ?_⟩
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ to_ 0#u8
          rw [hcase] at hfh
          exact hfh
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with icmp := icmp' }
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)) :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            groups4 := hinv.groups4, groups6 := hinv.groups6,
            last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
            reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
            owed := by simpa [State.owe, h'] using howes',
            icmpCountHalf := by simpa [h', hcnt_eq'] using hinv.icmpCountHalf,
            icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
            owedOk := by
              intro fr hfr
              simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
              rcases hfr with hm | rfl
              · exact hinv.owedOk fr hm
              · exact howed_f
            limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
            sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
            frozen := hinv.frozen_of rfl rfl rfl (by simp [h', hcnt_eq']) rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu,
            pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
        have hcar4 : Carries4 dg f := ⟨henc4, by dsimp only [f]; rw [htos4]; rfl⟩
        have hwhole_dg : Ipv4Whole dg := ⟨hfo4, hmf4⟩
        have hsend_eq : v4.send mem s.host (from_, to_) msg data = ok h' := by
          have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
              x = ok a → f a = r → (do let y ← x; f y) = r := by
            intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
          rw [hv4_send_let]
          refine step_bind hstep_len ?_
          refine step_bind hadd_len ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
          refine step_bind hhop ?_
          refine step_bind hslot ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
          refine step_bind hidx0 ?_
          refine step_bind hidx1 ?_
          refine step_bind hcopy ?_
          refine step_bind (by rw [hhdr4]; exact hidx2) ?_
          refine step_bind hw_icmp ?_
          refine step_bind (a := (true, s3)) (by
            change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
            rw [hnw8]; exact bind_ok true _) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind (by rw [hhdr4]; exact hidx3) ?_
          refine step_bind hseal ?_
          refine step_bind (by
            rw [hcfg, hicmp_n]
            exact hw4) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind hpush ?_
          rfl
        refine ⟨h', {
          run := hsend_eq,
          config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl, last4 := rfl,
          last6 := rfl, limit := rfl, limit4 := rfl, now := rfl, payload_max := rfl,
          redirect4_src := rfl, redirect4_dst := rfl, redirect4_tos := rfl, redirect4_set := rfl,
          redirect4_gw := rfl, groups4_len := rfl, groups6_len := rfl, groups4 := rfl,
          groups6 := rfl, want_wake := rfl,
          icmp_count := by simpa [h'] using hcnt_eq',
          outcome := Or.inr ⟨nh, f, dg, hle_mtu, hcase, hlt_c, hcar4, hwhole_dg,
            hihl4, htos4,
            by rw [htot4, hout3_len], hid4, hdf4, hmf4, hfo4,
            httl4, hpr4,
            BitVec.eq_of_toNat_eq (by simpa using hsrc4),
            BitVec.eq_of_toNat_eq (by simpa using hdst4), hopts4, hx_eq,
            rfl, hf_len, rfl, howed_f, hinv'⟩ }⟩

/-! ## `v4.datagram`, `v4.quoted`, `v4.reply_target_forbidden`, `v4.on_arrival_net`, `v4.handle_redirect` -/

/-- The header fields of the meaning `d` of `p` that acquisition reads, as `p` carries them. -/
private structure AcquisitionMeaningFields (p : List UInt8) (d : Ipv4Datagram) : Prop where
  mf : d.header.mf = v4MF p
  fragment_offset : d.header.fragmentOffset = BitVec.ofNat 13 (v4FragmentOffset p)
  protocol : d.header.protocol = BitVec.ofNat 8 (v4Protocol p)
  src : d.header.src = addr4 (source4 p)
  dst : d.header.dst = addr4 (destination4 p)

private theorem acquisition_meaning_fields (p : List UInt8) (d : Ipv4Datagram)
    (read : ipv4Meaning p = some d) :
    AcquisitionMeaningFields p d := by
  unfold ipv4Meaning at read
  dsimp only at read
  split at read
  · split at read
    · have eq := Option.some.inj read
      subst d
      constructor <;> simp [addr4, source4, destination4, beNat_slice4, v4Src, v4Dst]
    · cases read
  · cases read

theorem acceptedAcquiring4_not_addressed {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    ¬ Addressed4 cfg p link := by
  obtain ⟨hw, _, d, meaning, takes⟩ := accepted
  have dst := (acquisition_meaning_fields p d meaning).dst
  intro addressed
  have destined := ((addressed4_iff cfg p link hw.1).mp addressed).1
  rw [← dst] at destined
  exact takes.2.2.2.2.2.1 destined

theorem acceptedAcquiring4_whole {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    Whole4 p := by
  obtain ⟨_, _, d, meaning, takes⟩ := accepted
  have fields := acquisition_meaning_fields p d meaning
  have mf := fields.mf
  have offset := fields.fragment_offset
  refine ⟨mf.symm.trans takes.2.2.2.1, ?_⟩
  have off := takes.2.2.2.2.1
  rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at off
  · exact off
  · unfold v4FragmentOffset
    exact Nat.mod_lt _ (by decide)

theorem addr4_from_header (p : List UInt8) (i : Nat) (value : U32)
    (read : value.val = be32 p i) : addr4 (slice p i 4) = value.bv := by
  unfold addr4
  rw [beNat_slice4, ← read]
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.bv_toNat, Nat.mod_eq_of_lt (u32_lt value)]

private theorem unicast_top_iff (a : BitVec 32) :
    a.toNat / 2 ^ 28 < 14 ↔
      ¬ v4IsLimitedBroadcast a ∧ ¬ v4IsMulticast a ∧ ¬ v4IsClassE a := by
  have bound := a.isLt
  simp only [v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
  constructor
  · intro high
    refine ⟨by omega, by omega, fun ⟨last, _⟩ => by omega⟩
  · intro ⟨notBig, notGroup, notClassE⟩
    by_contra bad
    have last : a.toNat / 2 ^ 28 = 15 := by omega
    exact notClassE ⟨last, notBig⟩

private theorem acquisition_scan_iff (e4 : List Cidr4) (s d : U32) (cfg : HostConfig)
    (src : (hostAddresses cfg).directedBroadcast s.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val)
    (dst : (hostAddresses cfg).directedBroadcast d.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val) :
    e4.any (fun e => decide
      (e.«prefix».val < 31 ∧ ((directed e).toNat = s.val ∨ (directed e).toNat = d.val))) = false ↔
      ¬ (hostAddresses cfg).directedBroadcast s.bv ∧
      ¬ (hostAddresses cfg).directedBroadcast d.bv := by
  rw [src, dst]
  simp only [List.any_eq_false, decide_eq_true_eq]
  constructor
  · intro clear
    constructor
    · rintro ⟨e, mem, p, eq⟩
      exact clear e mem ⟨p, Or.inl eq⟩
    · rintro ⟨e, mem, p, eq⟩
      exact clear e mem ⟨p, Or.inr eq⟩
  · rintro ⟨left, right⟩ e mem
    rintro ⟨p, eq | eq⟩
    · exact left ⟨e, mem, p, eq⟩
    · exact right ⟨e, mem, p, eq⟩

/-- The native acquisition gate reads the configured mode, unicast link,
whole UDP header and source and destination broadcast checks. -/
theorem acquired4_gate
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length) :
    v4.Host.acquired4 mem host h link = ok
      (decide ((match host.acquiring4 with | .No => false | .OnLink => true) = true ∧
        link = .Unicast ∧ h.protocol.val = 17 ∧ h.more_fragments = false ∧
        h.fragment_offset.val = 0 ∧ h.destination.val / 2 ^ 24 ≠ 0 ∧
        h.destination.val / 2 ^ 24 ≠ 127 ∧ h.destination.val / 2 ^ 28 < 14 ∧
        h.source.val / 2 ^ 28 < 14 ∧ h.source.val / 2 ^ 24 ≠ 127) &&
        !(addresses.val.take host.v4_len.val).any (acquisitionBroadcast h.source h.destination)) := by
  unfold v4.Host.acquired4
  have frag : v4.is_fragment h = ok (h.more_fragments || (h.fragment_offset != 0#u16)) := rfl
  obtain ⟨high, highRun, highVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 28#i32) (by decide) (by decide))
  obtain ⟨octet, octetRun, octetVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 24#i32) (by decide) (by decide))
  have highValue : high.val = h.source.val / 2 ^ 28 := by
    rw [highVal, Nat.shiftRight_eq_div_pow]
    rfl
  have octetValue : octet.val = h.source.val / 2 ^ 24 := by
    rw [octetVal, Nat.shiftRight_eq_div_pow]
    rfl
  have proto : fictionet_layer_ip.UDP.val = 17 := by
    unfold fictionet_layer_ip.UDP
    rfl
  have offset : h.fragment_offset = 0#u16 ↔ h.fragment_offset.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have notLoop : octet = 127#u32 ↔ h.source.val / 2 ^ 24 = 127 := by
    rw [← octetValue]
    exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  obtain ⟨scan, scanRun, scanVal⟩ := ok_of_spec
    (acquired4_loop_spec host.v4_len h.source h.destination addresses fits host.v4_len.val
      0#usize (by simp))
  have loopResult : v4.Host.acquired4_loop host.v4_len h.source h.destination addresses 0#usize =
      ok (!(addresses.val.take host.v4_len.val).any (acquisitionBroadcast h.source h.destination)) := by
    simpa [scanVal] using scanRun
  cases mode : host.acquiring4 <;> cases frame : link <;>
    simp [mode, frame, bind_ok, frag, unicast4_native, highRun, octetRun, read, loopResult,
      proto, offset, notLoop, highValue, Bool.or_assoc, Bool.decide_and]
  split
  · rename_i bad
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [Bool.and_eq_true]
    intro protoGood unfragmented offsetZero validDst dstNotLoop dstUnicast srcUnicast srcNotLoop
    exfalso
    rcases bad with p | (mf | nonzero) | ni | si | lp
    · exact p protoGood
    · rw [unfragmented] at mf; cases mf
    · exact nonzero offsetZero
    · exact (Nat.not_le_of_gt dstUnicast) (ni validDst dstNotLoop)
    · exact (Nat.not_le_of_gt srcUnicast) si
    · exact srcNotLoop lp
  · rename_i good
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    push Not at good
    have mfFalse : h.more_fragments = false := Bool.eq_false_iff.mpr good.2.1.1
    tauto

/-- On the fallback after ordinary address classification, the native
acquisition decision is exactly the IPv4 acquisition rule. -/
theorem acquired4_accepted
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (acquiring : Bool) (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : List UInt8)
    (hw : WellFormed4 p) (clean : Clean4 p)
    (d : Ipv4Datagram) (meaning : ipv4Meaning p = some d)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) p (castOf link))
    (sourceVal : h.source.val = v4Src p) (destVal : h.destination.val = v4Dst p)
    (protocolVal : h.protocol.val = v4Protocol p) (more : h.more_fragments = v4MF p)
    (offsetVal : h.fragment_offset.val = v4FragmentOffset p) :
    v4.Host.acquired4 mem host h link ⦃ b =>
      b = true ↔ AcceptedAcquiring4 (hostOf c e4 e6 g4 g6) acquiring p (castOf link) true ⦄ := by
  rw [acquired4_gate mem host h link addresses read fits]
  simp only [WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', list]
  rw [← mode]
  let cfg := hostOf c e4 e6 g4 g6
  have model :=
    acquisition_meaning_fields p d meaning
  have modelMf := model.mf
  have modelOffset := model.fragment_offset
  have modelProtocol := model.protocol
  have modelSrc := model.src
  have modelDst := model.dst
  have srcBits : addr4 (source4 p) = h.source.bv :=
    addr4_from_header p 12 h.source sourceVal
  have dstBits : addr4 (destination4 p) = h.destination.bv :=
    addr4_from_header p 16 h.destination destVal
  have proto : d.header.protocol.toNat = h.protocol.val := by
    rw [modelProtocol, ← protocolVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt h.protocol)]
  have off : d.header.fragmentOffset.toNat = h.fragment_offset.val := by
    rw [modelOffset, BitVec.toNat_ofNat, offsetVal]
    unfold v4FragmentOffset
    omega
  have sourceBc :
      (hostAddresses cfg).directedBroadcast h.source.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.source.val := by
    change cfg.broadcast4 (natBytes 4 h.source.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.source
  have destBc :
      (hostAddresses cfg).directedBroadcast h.destination.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.destination.val := by
    change cfg.broadcast4 (natBytes 4 h.destination.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.destination
  have model : AcceptedAcquiring4 cfg acquiring p (castOf link) true ↔
      Ipv4AcquiringTakes (hostAddresses cfg) acquiring (decide (castOf link = .unicast)) d := by
    constructor
    · rintro ⟨_, _, d', read', take⟩
      have same := Option.some.inj (read'.symm.trans meaning)
      rw [same] at take
      exact take
    · exact fun take => ⟨hw, clean, d, meaning, take⟩
  have linkEq : castOf link = .unicast ↔ link = .Unicast := by cases link <;> simp [castOf]
  have forwardSrc :
      ¬ Ipv4SourceInvalid (hostAddresses cfg) true h.source.bv ↔
      h.source.val / 2 ^ 28 < 14 ∧ h.source.val / 2 ^ 24 ≠ 127 ∧
        ¬ (hostAddresses cfg).directedBroadcast h.source.bv := by
    simp only [Ipv4SourceInvalid, not_or, true_and, v4IsLoopback, UScalar.bv_toNat]
    rw [show h.source.val / 2 ^ 28 < 14 ↔ _ from unicast_top_iff h.source.bv]
    tauto
  change ((_ ∧ _) ↔ AcceptedAcquiring4 cfg acquiring p (castOf link) true)
  rw [model]
  unfold Ipv4AcquiringTakes
  simp only [decide_eq_true_eq, linkEq, proto, off, modelMf, ← more, modelSrc, modelDst,
    srcBits, dstBits, v4IsThisNetwork, v4IsLoopback, UScalar.bv_toNat, forwardSrc]
  change ((_ ∧
      e4.any (fun e => decide (e.«prefix».val < 31 ∧
        ((directed e).toNat = h.source.val ∨ (directed e).toNat = h.destination.val))) = false) ↔ _)
  rw [acquisition_scan_iff e4 h.source h.destination cfg sourceBc destBc]
  constructor
  · rintro ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, srcHi, srcLo⟩, noSrc, _⟩
    have sourceOk := forwardSrc.mpr ⟨srcHi, srcLo, noSrc⟩
    have notDest : ¬ Ipv4DestinedForHost (hostAddresses cfg) true h.destination.bv := by
      intro addressed
      apply ordinary
      apply (addressed4_iff cfg p (castOf link) hw.1).mpr
      rw [srcBits, dstBits]
      exact ⟨addressed, sourceOk, by rw [unit]; simp [castOf]⟩
    have ⟨limited, multicast, classE⟩ := (unicast_top_iff h.destination.bv).mp high
    exact ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, srcHi, srcLo, noSrc⟩
  · rintro ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, srcHi, srcLo, noSrc⟩
    have high := (unicast_top_iff h.destination.bv).mpr ⟨limited, multicast, classE⟩
    have noDst : ¬ (hostAddresses cfg).directedBroadcast h.destination.bv := by
      intro broadcast
      apply notDest
      refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl broadcast)))⟩
      simpa only [v4IsLoopback, UScalar.bv_toNat, true_and] using loop
    exact ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, srcHi, srcLo⟩, noSrc, noDst⟩

/-- Acquisition preserves the wire destination without supplying a local
specific address or permitting a reply. -/
theorem datagram_acquiring_native
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) :
    v4.datagram mem host h .Acquiring link pkt = ok
      { packet := pkt
        start := UScalar.cast .U32 h.header_len
        «end» := UScalar.cast .U32 h.total_len
        specific := .Acquiring
        link := link
        reply_allowed := false
        directed_broadcast := false
        source_directed_broadcast := false
        from_outside := true
        source_anycast := false } := by
  obtain ⟨_, hshift, _, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 24#i32) (by decide) (by decide))
  unfold v4.datagram v4.may_report4
  cases link <;> simp [hshift, lift]

/-- What the datagram `datagram4 w` and the header `h` read of `w`, as the datagram handed
up records them. -/
structure Datagram4Readback (w : List UInt8) (h : fictionet_proto_ip.ipv4.Header) : Prop where
  source_bytes : source4 (datagram4 w) = source4 w
  destination_bytes : destination4 (datagram4 w) = destination4 w
  payload : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w
  options : passedOptions4 (datagram4 w) = passedOptions4 w
  tos : v4Tos (datagram4 w) = v4Tos w
  header_len : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w
  total_len : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w

theorem datagram4_readback_fields (w : List UInt8) (hw : WellFormed4 w)
    (h : fictionet_proto_ip.ipv4.Header) (hhl : h.header_len.val = v4HeaderLen w)
    (htl : h.total_len.val = v4TotalLength w) :
    Datagram4Readback w h := by
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have hsrc_w : source4 (datagram4 w) = source4 w := by
    unfold datagram4 source4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst_w : destination4 (datagram4 w) = destination4 w := by
    unfold datagram4 destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hhdr_w : header4 (datagram4 w) = header4 w := by
    have hihl_d : v4Ihl (datagram4 w) = v4Ihl w := by
      unfold v4Ihl datagram4; simp [byteAt, List.getElem?_take, show 0 < v4TotalLength w by omega]
    unfold header4; unfold v4HeaderLen at hhl_le
    rw [hihl_d, datagram4, List.take_take, Nat.min_eq_left hhl_le]
  have htos_w : v4Tos (datagram4 w) = v4Tos w := by
    unfold v4Tos datagram4; simp [byteAt, List.getElem?_take, show 1 < v4TotalLength w by omega]
  have hpay_w : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w := by
    unfold datagram4 payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_le
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hopt_w : passedOptions4 (datagram4 w) = passedOptions4 w := by
    unfold passedOptions4; rw [hhdr_w]
  have hhl_u32 : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w := by
    rw [UScalar.cast_val_eq, hhl]; exact Nat.mod_eq_of_lt (by
      unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
      change v4Ihl w * 4 < 4294967296; omega)
  have htl_u32 : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
    rw [UScalar.cast_val_eq, htl]; exact Nat.mod_eq_of_lt (by
      have := IpLayerWire.beNat_lt w 2 2; unfold v4TotalLength be16
      change beNat w 2 2 < 4294967296; omega)
  exact {
    source_bytes := hsrc_w, destination_bytes := hdst_w, payload := hpay_w, options := hopt_w,
    tos := htos_w, header_len := hhl_u32, total_len := htl_u32 }

/-- An acquisition datagram is read with its original address in the IPv4
header and with no host-specific address. -/
theorem datagram_acquiring_readback
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (cfg : HostConfig)
    (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast)
    (pkt : Slice U8) (w : List UInt8) (interfaces : List (List UInt8))
    (hw : WellFormed4 w) (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (dest : (cfg.broadcast4 (destination4 w) || zero4 (destination4 w)) = false)
    (source : cfg.broadcast4 (source4 w) = false) :
    ∃ dg, v4.datagram mem host h .Acquiring link pkt = ok dg ∧ dg.packet = pkt ∧
      ReadDatagram4 dg { received4 cfg w (castOf link) none interfaces with replyAllowed := false } := by
  have readback := datagram4_readback_fields w hw h hhl htl
  have hs := readback.source_bytes
  have hd := readback.destination_bytes
  have hp := readback.payload
  have ho := readback.options
  have ht := readback.tos
  have hstart := readback.header_len
  have hend := readback.total_len
  refine ⟨_, datagram_acquiring_native mem host h link pkt, rfl, ?_⟩
  unfold ReadDatagram4 received4
  exact ⟨by rw [hpkt, hs], by rw [hpkt, hd], rfl,
    by rw [hpkt, hstart, hend, hp], by rw [hpkt, ho], by rw [hpkt, ht],
    rfl, dest, rfl, source, rfl, rfl⟩

end IpLayerV4
