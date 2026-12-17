import StackProofs.Top.Glue.PollEntryIpConfiguredExpire4
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Lemmas.V6.Reasm.V6Held

/-! Exact configured IPv6 ICMPv6 Time Exceeded send and report specifications
(`v6.send`, `v6.report`) on `IpConfiguredSendInv` with nonempty live static
routes `r4`/`r6`, preserving `IpConfiguredSendInv`, `HostSameCore`, `LimitInv`,
`owedWire`, and `owedOk6` (when `r6 = []`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredV6Error

variable {R MB : Usize}

private theorem step_bind6 {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem if_t6 {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) : (if P then a else b) = a :=
  ite_eq_left h

private theorem if_f6 {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) : (if P then a else b) = b :=
  ite_eq_right h

private theorem hostSameCore_of_with_limit
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {lim : icmp.Limit}
    (hc : HostSameCore { h1 with limit := lim } h2) : HostSameCore h1 h2 :=
  { config := hc.config, v4 := hc.v4, v4_len := hc.v4_len, v6 := hc.v6, v6_len := hc.v6_len
    groups4 := hc.groups4, groups4_len := hc.groups4_len, groups6 := hc.groups6, groups6_len := hc.groups6_len
    last4 := hc.last4, last6 := hc.last6, redirect4_set := hc.redirect4_set, redirect4_src := hc.redirect4_src
    redirect4_dst := hc.redirect4_dst, redirect4_tos := hc.redirect4_tos, redirect4_gw := hc.redirect4_gw
    ident4 := hc.ident4, pmtu4 := hc.pmtu4, path_mtu_entries := hc.path_mtu_entries
    has_pmtu4 := hc.has_pmtu4, has_pmtu6 := hc.has_pmtu6, routes4_len := hc.routes4_len
    routes6_len := hc.routes6_len, payload_max := hc.payload_max, now := hc.now, limit4 := hc.limit4
    want_wake := hc.want_wake, ident4_wake := hc.ident4_wake, six := hc.six
    address_limits := hc.address_limits, pmtu6 := hc.pmtu6
    link_mtu6_acquiring4 := hc.link_mtu6_acquiring4, icmp_count := hc.icmp_count }

/-- Postcondition of 3-piece `v6.send` for ICMPv6 Time Exceeded (code 1) on a
host with arbitrary live IPv6 static routes `r6`. -/
structure V6StaticSendPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (q : Whole.State) (to_ from_ : U128) (d0 d1 d2 : Slice U8) (room : Usize)
    (h' : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (owe : Option StackBoundary.Frame) : Prop where
  send_ok : v6.send (ipMem R MB) host (to_, from_) (.V6TimeExceeded 1#u8) (Array.make 3#usize [d0, d1, d2]) room = ok h'
  core : HostSameCore host h'
  routes_eq : h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until := by exact ⟨rfl, rfl, rfl⟩
  limit : h'.limit = host.limit
  owes : Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList)
  icmp_count : h'.icmp.count = host.icmp.count
  icmp_size : h'.icmp.size = host.icmp.size
  outcome : match (generalizing := false) owe with
    | none =>
        room.val < d0.length + d1.length + d2.length ∨
        (ConfiguredHop6 c e6 r6 host.now to_ none ∧ Host.next_hop6 (ipMem R MB) host to_ = ok none) ∨
        host.icmp.len.val = host.icmp.count.val
    | some f =>
        f.bytes.length = 48 + d0.length + d1.length + d2.length ∧
        f.bytes.length ≤ room.val + 48 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
        v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧ trafficClass6 f.bytes = 0 ∧
        (∃ nh, ConfiguredHop6 c e6 r6 host.now to_ (some nh) ∧ f.nextHop = natBytes 16 nh.val) ∧
        (r6 = [] → OwedFrameOk c e4 e6 g4 g6 (redirOf host) f)

/-- Live static-route 3-piece `v6.send` specification for `.V6TimeExceeded 1#u8`. -/
theorem v6_send_time_exceeded_static_spec_3
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (q : Whole.State)
    (hml : MemLaws (ipMem R MB)) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (he6_ne : e6 ≠ [])
    (haddr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (_hr6len : host.routes6_len.val ≤ 8) (hr6take : host.routes6.val.take host.routes6_len.val = r6)
    (howes : Owes (ipMem R MB) host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (to_ from_ : U128) (d0 d1 d2 : Slice U8) (room : Usize) (hroom : room.val + 48 ≤ c.mtu.val) :
    ∃ h' owe, V6StaticSendPost c e4 e6 r6 g4 g6 host q to_ from_ d0 d1 d2 room h' owe := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨hmtu1280, _⟩ := hostOf_mtu6_ge_1280 hok he6_ne
  have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  have hmtu_usz : c.mtu.val ≤ Usize.max := by scalar_tac
  have hmtu_hi : c.mtu.val ≤ 65535 := (hostOf_mtu4_ge_576 hok).2
  let arr : Std.Array (Slice U8) 3#usize := Array.make 3#usize [d0, d1, d2]
  have hi0 : Array.index_usize arr 0#usize = ok d0 := rfl
  have hi1 : Array.index_usize arr 1#usize = ok d1 := rfl
  have hi2 : Array.index_usize arr 2#usize = ok d2 := rfl
  by_cases hg0 : Slice.len d0 > room
  · have hgt : room.val < d0.length := by scalar_tac
    exact ⟨host, none, {
      send_ok := by unfold v6.send; exact step_bind6 hi0 (if_t6 hg0)
      core := hostSameCore_refl host, limit := rfl, owes := by simpa using howes
      icmp_count := rfl, icmp_size := rfl, outcome := Or.inl (by omega) }⟩
  have hd0_le : d0.length ≤ room.val := by scalar_tac
  obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := Slice.len d0) (by scalar_tac))
  have hrem1_eq : rem1.val = room.val - d0.length := hrem1v.1
  by_cases hg1 : Slice.len d1 > rem1
  · have hgt : room.val - d0.length < d1.length := by rw [← hrem1_eq]; scalar_tac
    exact ⟨host, none, {
      send_ok := by
        unfold v6.send
        exact step_bind6 hi0 (by rw [if_f6 hg0]; exact step_bind6 hi1 (step_bind6 hrem1 (if_t6 hg1)))
      core := hostSameCore_refl host, limit := rfl, owes := by simpa using howes
      icmp_count := rfl, icmp_size := rfl, outcome := Or.inl (by omega) }⟩
  have hd1_le : d1.length ≤ room.val - d0.length := by rw [← hrem1_eq]; scalar_tac
  obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len d1) (by scalar_tac))
  have hrem2_eq : rem2.val = room.val - d0.length - d1.length := by rw [hrem2v.1, hrem1_eq]; rfl
  by_cases hg2 : Slice.len d2 > rem2
  · have hgt : room.val - d0.length - d1.length < d2.length := by rw [← hrem2_eq]; scalar_tac
    exact ⟨host, none, {
      send_ok := by
        unfold v6.send
        exact step_bind6 hi0 (by
          rw [if_f6 hg0]; exact step_bind6 hi1 (step_bind6 hrem1 (by
            rw [if_f6 hg1]; exact step_bind6 hi2 (step_bind6 hrem1 (step_bind6 hrem2 (if_t6 hg2))))))
      core := hostSameCore_refl host, limit := rfl, owes := by simpa using howes
      icmp_count := rfl, icmp_size := rfl, outcome := Or.inl (by omega) }⟩
  have hd2_le : d2.length ≤ room.val - d0.length - d1.length := by rw [← hrem2_eq]; scalar_tac
  have hsum_le : d0.length + d1.length + d2.length ≤ room.val := by omega
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (Usize.add_spec (x := 48#usize) (y := Slice.len d0)
    (Nat.le_trans (by change 48 + d0.length ≤ c.mtu.val; omega) hmtu_usz))
  have hat0_val : at0.val = 48 + d0.length := by simpa [Slice.len] using hat0v
  obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at0) (y := Slice.len d1)
    (Nat.le_trans (by change at0.val + d1.length ≤ c.mtu.val; omega) hmtu_usz))
  have hat1_val : at1.val = 48 + d0.length + d1.length := by simpa [Slice.len, hat0_val] using hat1v
  obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (Usize.add_spec (x := at1) (y := Slice.len d2)
    (Nat.le_trans (by change at1.val + d2.length ≤ c.mtu.val; omega) hmtu_usz))
  have hlenU_val : lenU.val = 48 + d0.length + d1.length + d2.length := by simpa [Slice.len, hat1_val] using hlenUv
  obtain ⟨sg, hlpm, hnh6_spec⟩ :=
    next_hop6_at_static_spec (ipMem R MB) host s6 host.routes6.to_slice hs6 hs6le rfl to_ host.now
  obtain ⟨hop, hnh6_at, hhop_eq⟩ := ok_of_spec hnh6_spec
  have hnh6 : Host.next_hop6 (ipMem R MB) host to_ = ok hop := hnh6_at
  have hr6_slice : host.routes6.to_slice.val.take host.routes6_len.val = r6 := by
    simpa only [Array.val_to_slice] using hr6take
  rw [hr6_slice] at hlpm
  rw [hcfg, hs6eq] at hhop_eq
  cases hcase : hop6Of (sg.getD c.gateway6) e6 to_ with
  | none =>
    rw [hcase, Option.map_none] at hhop_eq; subst hhop_eq
    exact ⟨host, none, {
      send_ok := by
        unfold v6.send
        refine step_bind6 hi0 ?_; rw [if_f6 hg0]
        refine step_bind6 hi1 ?_; refine step_bind6 hrem1 ?_; rw [if_f6 hg1]
        refine step_bind6 hi2 ?_; refine step_bind6 hrem1 ?_; refine step_bind6 hrem2 ?_; rw [if_f6 hg2]
        refine step_bind6 h48_add ?_; refine step_bind6 hat0 ?_; refine step_bind6 hat1 ?_
        refine step_bind6 hlenU ?_; exact step_bind6 hnh6 rfl
      core := hostSameCore_refl host, limit := rfl, owes := by simpa using howes
      icmp_count := rfl, icmp_size := rfl, outcome := Or.inr (Or.inl ⟨⟨sg, hlpm, hcase.symm⟩, hnh6⟩) }⟩
  | some nh =>
    rw [hcase, Option.map_some] at hhop_eq; subst hhop_eq
    by_cases hfull : host.icmp.len.val = host.icmp.count.val
    · obtain ⟨sback, hslot, hsback⟩ := slot_full (ipMem R MB) host.icmp q.owed howes hadd_cap hfull
      exact ⟨host, none, {
        send_ok := by
          unfold v6.send
          refine step_bind6 hi0 ?_; rw [if_f6 hg0]
          refine step_bind6 hi1 ?_; refine step_bind6 hrem1 ?_; rw [if_f6 hg1]
          refine step_bind6 hi2 ?_; refine step_bind6 hrem1 ?_; refine step_bind6 hrem2 ?_; rw [if_f6 hg2]
          refine step_bind6 h48_add ?_; refine step_bind6 hat0 ?_; refine step_bind6 hat1 ?_
          refine step_bind6 hlenU ?_; refine step_bind6 hnh6 ?_; refine step_bind6 hslot ?_
          simp [hsback]
        core := hostSameCore_refl host, limit := rfl, owes := by simpa using howes
        icmp_count := rfl, icmp_size := rfl, outcome := Or.inr (Or.inr hfull) }⟩
    · have hroom_lt : host.icmp.len.val < host.icmp.count.val := by have := howes.len_le; omega
      obtain ⟨place, sback, hslotPost⟩ := slot_push (ipMem R MB) hml host.icmp q.owed howes hadd_cap hroom_lt
      have hslot := hslotPost.run; have hplen := hslotPost.slot_length; have hback_all := hslotPost.write_back
      have hfit_sz : lenU.val ≤ host.icmp.size.val := by omega
      have hlen_le_pl : lenU.val ≤ place.length := by omega
      have hnot_gt : ¬ lenU > Slice.len place := by show ¬ place.length < lenU.val; omega
      obtain ⟨out, back0, hout_ok, h_out_mut⟩ := range_to_index_mut_ok place { «end» := lenU } hlen_le_pl
      have hout_len := h_out_mut.length_eq; have hback0 := h_out_mut.back_eq; dsimp only at hout_len
      obtain ⟨s3, back1, hs3_ok, h_s3_mut⟩ :=
        range_index_mut_ok out { start := 48#usize, «end» := at0 } (by show 48 ≤ at0.val; omega) (by show at0.val ≤ out.length; omega)
      have hs3_len := h_s3_mut.length_eq; have hback1 := h_s3_mut.back_eq; dsimp only at hs3_len
      obtain ⟨s4, hs4_ok, hs4_v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 d0
        (by rw [hs3_len, hat0v, show (48#usize : Usize).val = 48 from rfl]; omega))
      let out1 := back1 s4
      have hout1_len : out1.length = lenU.val := by
        have : out1.val.length = out.val.length := by simp [out1, hback1, List.length_setSlice!]
        simpa [Slice.length, hout_len] using this
      obtain ⟨s5, back2, hs5_ok, h_s5_mut⟩ :=
        range_index_mut_ok out1 { start := at0, «end» := at1 } (by show at0.val ≤ at1.val; omega) (by show at1.val ≤ out1.length; omega)
      have hs5_len := h_s5_mut.length_eq; have hback2 := h_s5_mut.back_eq; dsimp only at hs5_len
      obtain ⟨s6', hs6'_ok, hs6'_v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 d1 (by rw [hs5_len, hat0v, hat1v]; omega))
      let out2 := back2 s6'
      have hout2_len : out2.length = lenU.val := by
        have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
        simpa [Slice.length, hout1_len] using this
      obtain ⟨s7, back3, hs7_ok, h_s7_mut⟩ := range_from_index_mut_ok out2 { start := at1 } (by show at1.val ≤ out2.length; omega)
      have hs7_len := h_s7_mut.length_eq; have hback3 := h_s7_mut.back_eq; dsimp only at hs7_len
      obtain ⟨s8, hs8_ok, hs8_v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 d2 (by rw [hs7_len, hout2_len, hlenU_val, hat1_val]; omega))
      let out3 := back3 s8
      have hout3_len : out3.length = lenU.val := by
        have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
        simpa [Slice.length, hout2_len] using this
      obtain ⟨s9, back4, hs9_ok, h_s9_mut⟩ := range_from_index_mut_ok out3 { start := v6.HEADER } (by rw [h40_hdr]; show 40 ≤ out3.length; omega)
      have hs9_len := h_s9_mut.length_eq; have hback4 := h_s9_mut.back_eq; dsimp only at hs9_len
      have hs9_len_eq : s9.length = 8 + d0.length + d1.length + d2.length := by
        rw [hs9_len, hout3_len, hlenU_val, h40_hdr, show (40#usize : Usize).val = 40 from rfl]; omega
      obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean (.V6TimeExceeded 1#u8) s9 (by omega) (Or.inr (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩)))
      let out4 := back4 s10
      have hout4_len : out4.length = lenU.val := by
        have : out4.val.length = out3.val.length := by simp [out4, hback4, List.length_setSlice!]
        simpa [Slice.length, hout3_len] using this
      obtain ⟨s11, back5, hs11_ok, h_s11_mut⟩ := range_from_index_mut_ok out4 { start := v6.HEADER } (by rw [h40_hdr]; show 40 ≤ out4.length; omega)
      have hs11_v := h_s11_mut.val_eq; have hback5 := h_s11_mut.back_eq; dsimp only at hs11_v
      have hs11_eq_s10 : s11 = s10 := by
        apply Slice.ext; rw [hs11_v, h40_hdr]; simp only [out4, hback4, h40_hdr, show (40#usize : Usize).val = 40 from rfl]
        have h40le : 40 ≤ out3.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out3.length)
        have hls10 : 40 + s10.val.length = out3.val.length := by have : s10.val.length = s9.length := hs10_len; have : out3.val.length = out3.length := rfl; omega
        unfold List.setSlice!
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append,
          List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
      have hseal_s11 : fictionet_proto_ip.icmp.seal6 from_ to_ s11 = ok (ok_s, s12) := by rw [hs11_eq_s10]; exact hseal_ok
      let out5 := back5 s12
      have hout5_len : out5.length = lenU.val := by
        have : out5.val.length = out4.val.length := by simp [out5, hback5, List.length_setSlice!]
        simpa [Slice.length, hout4_len] using this
      let outg : fictionet_proto_ip.ipv6.Outgoing :=
        { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
          hop_limit := c.hop_limit, source := from_, destination := to_ }
      obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
        ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
      dsimp only at hb6_t hout6_len; subst hb6_t
      have hw6_cfg : fictionet_proto_ip.ipv6.write out5
          { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
            hop_limit := host.config.hop_limit, source := from_, destination := to_ } = ok (true, out6) := by
        rw [hcfg]; exact hw6_ok
      let place1 := back0 out6
      have hplace1_len : place1.length = host.icmp.size.val := by
        have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
        simpa [Slice.length, hplen] using this
      have hplace1_take : place1.val.take lenU.val = out6.val := by
        rw [show place1.val = place.val.setSlice! 0 out6.val by simp [place1, hback0]]
        have hl6 : out6.val.length = lenU.val := by simpa [Slice.length] using hout6_len.trans hout5_len
        unfold List.setSlice!
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl6, Nat.min_eq_left hlen_le_pl]
        rw [List.take_append_of_le_length (by simp [hl6]), List.take_take, Nat.min_self, List.take_of_length_le (by rw [hl6])]
      obtain ⟨icmp', hpushed⟩ := (hback_all place1 hplace1_len).push lenU (.V6 (core.num.U128.to_be_bytes nh)) hfit_sz
      let f : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out6.val, 0⟩
      have howes' : Owes (ipMem R MB) icmp' (q.owed ++ [f]) := by
        have h := hpushed.owes
        rwa [show (⟨addrOf (.V6 (core.num.U128.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f by
          simp [f, addrOf, u128_to_be_bytes_wire, hplace1_take]] at h
      have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
      rw [hw6_ok, WP.spec_ok] at hspec6; dsimp only at hspec6
      have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
      have hf_len : f.bytes.length = 48 + d0.length + d1.length + d2.length := by
        dsimp only [f]; rw [wire_length]; exact (hout6_len.trans hout5_len).trans hlenU_val
      have htc6_f : trafficClass6 f.bytes = 0 := trafficClass6_of_v6TrafficClass_zero _ hw6.traffic_class_eq
      refine ⟨{ host with icmp := icmp' }, some f, {
        send_ok := by
          unfold v6.send
          refine step_bind6 hi0 ?_; rw [if_f6 hg0]
          refine step_bind6 hi1 ?_; refine step_bind6 hrem1 ?_; rw [if_f6 hg1]
          refine step_bind6 hi2 ?_; refine step_bind6 hrem1 ?_; refine step_bind6 hrem2 ?_; rw [if_f6 hg2]
          refine step_bind6 h48_add ?_; refine step_bind6 hat0 ?_; refine step_bind6 hat1 ?_
          refine step_bind6 hlenU ?_; refine step_bind6 hnh6 ?_; refine step_bind6 hslot ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_gt)) ?_
          refine step_bind6 hout_ok ?_; refine step_bind6 hat0 ?_; refine step_bind6 hs3_ok ?_
          refine step_bind6 hs4_ok ?_; refine step_bind6 hat0 ?_; refine step_bind6 hat1 ?_
          refine step_bind6 hs5_ok ?_; refine step_bind6 hs6'_ok ?_; refine step_bind6 hat1 ?_
          refine step_bind6 hs7_ok ?_; refine step_bind6 hs8_ok ?_; refine step_bind6 hs9_ok ?_
          refine step_bind6 hs10_ok ?_
          refine step_bind6 hs11_ok ?_; refine step_bind6 hseal_s11 ?_; refine step_bind6 hw6_cfg ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          exact step_bind6 hpushed.run rfl
        core := hostSameCore_with_icmp host icmp' hpushed.count_eq
        limit := rfl, owes := by simpa using howes'
        icmp_count := hpushed.count_eq, icmp_size := hpushed.size_eq
        outcome := ⟨hf_len, by omega, by omega, rfl, hw6.src_eq, hw6.dst_eq, htc6_f,
          ⟨nh, ⟨sg, hlpm, hcase.symm⟩, rfl⟩, ?_⟩ }⟩
      intro hr6_nil; subst hr6_nil
      have hhop_e : hop6Of c.gateway6 e6 to_ = some nh :=
        (configuredHop6_empty.mp ⟨sg, hlpm, hcase.symm⟩).symm
      unfold OwedFrameOk; dsimp only
      have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true :=
        decide_eq_true ⟨by omega, hw6.version_6⟩
      refine ⟨by omega, rfl, (fun h => by rw [his6] at h; cases h), fun st hst => ?_⟩
      rw [his6]; simp only [↓reduceIte]
      have hkey6_f : Whole.key6 f.bytes = ⟨true, natBytes 16 from_.val, natBytes 16 to_.val, 0⟩ := by
        unfold Whole.key6
        rw [source6_eq f.bytes (by omega), destination6_eq f.bytes (by omega), htc6_f]
        dsimp only [f]; unfold wire; rw [hw6.src_eq, hw6.dst_eq]
      rw [hkey6_f]
      have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf host) st hst (natBytes 16 from_.val) to_ 0
      rw [hhop_e] at hfh; exact hfh

/-- Live static-route 3-piece `v6.report` specification for ICMPv6 Time Exceeded
(code 1, `group := false`). -/
theorem v6_report_time_exceeded_static_spec_3
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws (ipMem R MB)) (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6len : host.routes6_len.val ≤ 8) (hr6take : host.routes6.val.take host.routes6_len.val = r6)
    (howes : Owes (ipMem R MB) host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6) (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6) :
    ∃ h', ∃ owe : Option StackBoundary.Frame,
      v6.report (ipMem R MB) host now cast (Array.make 3#usize [inv0, inv1, inv2])
        { error := .V6TimeExceeded 1#u8, group := false } = ok h' ∧
      HostSameCore host h' ∧
      (h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until) ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      (∀ f, owe = some f →
        f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
        (r6 = [] → OwedFrameOk c e4 e6 g4 g6 (redirOf host) f)) := by
  let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, inv1, inv2]
  have hi0 : Array.index_usize invoking 0#usize = ok inv0 := rfl
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  have hfix_some : ∃ fixed, ofix = some fixed := by
    cases ofix with
    | none =>
      exfalso; rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, _, hne6⟩
      · rw [List.length_map] at hlt; simp only [Slice.length] at h40; omega
      · exact hne6 hv6
    | some fx => exact ⟨fx, rfl⟩
  obtain ⟨fixed, rfl⟩ := hfix_some
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨s120, hs120, _⟩ := ok_of_spec (show fixed.source >>> 120#i32 ⦃ r => r.val = fixed.source.val / 2 ^ 120 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨d120, hd120, _⟩ := ok_of_spec (show fixed.destination >>> 120#i32 ⦃ r => r.val = fixed.destination.val / 2 ^ 120 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  have hms : v6.multicast fixed.source = ok (decide (s120 = 255#u128)) := by
    unfold v6.multicast; exact step_bind6 hs120 rfl
  have hmd : v6.multicast fixed.destination = ok (decide (d120 = 255#u128)) := by
    unfold v6.multicast; exact step_bind6 hd120 rfl
  let isNonUnicast : Bool := match cast with | .Unicast => false | _ => true
  have hrep_unfold : v6.report (ipMem R MB) host now cast invoking { error := .V6TimeExceeded 1#u8, group := false } =
      (if ((fixed.source = 0#u128 || fixed.source = 1#u128) || decide (s120 = 255#u128)) = true then ok host
       else if (decide (d120 = 255#u128) || isNonUnicast) = true then ok host
       else do
         let b2 ← v6.Host.own6 (ipMem R MB) host fixed.destination
         if b2 then do
           let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
           if core.option.Option.is_none o1 then ok host
           else if host.icmp.len >= host.icmp.count then ok host
           else do
             let (b4, l) ← icmp.Limit.take host.limit now
             if b4 then do
               let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
               let first ← v6.cut inv0 room
               let s1 ← Array.index_usize invoking 1#usize
               let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
               let s2 ← Array.index_usize invoking 2#usize
               let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
               let third ← v6.cut s2 i6
               v6.send (ipMem R MB) { host with limit := l } (fixed.source, fixed.destination)
                 (.V6TimeExceeded 1#u8) (Array.make 3#usize [first, second, third]) room
             else ok { host with limit := l }
         else if host.v6_len > 0#usize then do
           let s1 ← (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
           let c0 ← Slice.index_usize s1 0#usize
           let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
           if core.option.Option.is_none o1 then ok host
           else if host.icmp.len >= host.icmp.count then ok host
           else do
             let (b4, l) ← icmp.Limit.take host.limit now
             if b4 then do
               let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
               let first ← v6.cut inv0 room
               let s2 ← Array.index_usize invoking 1#usize
               let i2 ← room - Slice.len first; let second ← v6.cut s2 i2
               let s3 ← Array.index_usize invoking 2#usize
               let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
               let third ← v6.cut s3 i6
               v6.send (ipMem R MB) { host with limit := l } (fixed.source, c0.address)
                 (.V6TimeExceeded 1#u8) (Array.make 3#usize [first, second, third]) room
             else ok { host with limit := l }
         else ok host) := by
    unfold v6.report; refine step_bind6 hi0 ?_; refine step_bind6 hfix_ok ?_
    refine step_bind6 hms ?_
    by_cases h1 : ((fixed.source = 0#u128 || fixed.source = 1#u128) || decide (s120 = 255#u128)) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine step_bind6 hmd ?_
      cases cast with
      | Unicast => simp [isNonUnicast]
      | Multicast => simp [isNonUnicast]
      | Broadcast => simp [isNonUnicast]
  rw [hrep_unfold]
  by_cases hbad_src : ((fixed.source = 0#u128 || fixed.source = 1#u128) || decide (s120 = 255#u128)) = true
  · exact ⟨host, none, by simp only [hbad_src, ↓reduceIte], hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _,
      by simpa using howes, rfl, rfl, by simpa using hlim, fun _ h => by cases h⟩
  simp only [hbad_src, Bool.false_eq_true, ↓reduceIte]
  by_cases hbad_dst : (decide (d120 = 255#u128) || isNonUnicast) = true
  · exact ⟨host, none, by simp only [hbad_dst, ↓reduceIte], hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _,
      by simpa using howes, rfl, rfl, by simpa using hlim, fun _ h => by cases h⟩
  simp only [hbad_dst, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec (ipMem R MB) host s6 hs6 hs6le fixed.destination)
  rw [hs6eq] at hown_val
  obtain ⟨_, _, hnh6_spec⟩ :=
    next_hop6_at_static_spec (ipMem R MB) host s6 host.routes6.to_slice hs6 hs6le rfl fixed.source host.now
  obtain ⟨hop, hnh6, _⟩ := ok_of_spec hnh6_spec
  have hfrom : ∀ (from_ : U128), e6 ≠ [] →
      ∃ h', ∃ owe : Option StackBoundary.Frame,
        (do
          let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
          if core.option.Option.is_none o1 then ok host
          else if host.icmp.len >= host.icmp.count then ok host
          else do
            let (b4, l) ← icmp.Limit.take host.limit now
            if b4 then do
              let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
              let first ← v6.cut inv0 room
              let s1 ← Array.index_usize invoking 1#usize
              let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
              let s2 ← Array.index_usize invoking 2#usize
              let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
              let third ← v6.cut s2 i6
              v6.send (ipMem R MB) { host with limit := l } (fixed.source, from_)
                (.V6TimeExceeded 1#u8) (Array.make 3#usize [first, second, third]) room
            else ok { host with limit := l }) = ok h' ∧
        HostSameCore host h' ∧
        (h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until) ∧
        h'.limit.last.val ≤ max host.limit.last.val now.val ∧
        Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
        h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
        LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
        (∀ f, owe = some f → f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
          (r6 = [] → OwedFrameOk c e4 e6 g4 g6 (redirOf host) f)) := by
    intro from_ he6_ne
    cases hop with
    | none =>
      exact ⟨host, none, step_bind6 hnh6 rfl, hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _,
        by simpa using howes, rfl, rfl, by simpa using hlim, fun _ h => by cases h⟩
    | some nhAddr =>
      by_cases hfull : host.icmp.len >= host.icmp.count
      · exact ⟨host, none, step_bind6 hnh6 (by simp [core.option.Option.is_none, hfull]),
          hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _, by simpa using howes, rfl, rfl,
          by simpa using hlim, fun _ h => by cases h⟩
      · obtain ⟨b_lim, lim', htakePost⟩ := limit_take_spec host.limit q.errors6 now hlim hmono
        have hlast_le := limit_take_last_le host.limit lim' now b_lim htakePost.run
        cases hb : b_lim with
        | false =>
          have htake := htakePost.run; rw [hb] at htake
          exact ⟨{ host with limit := lim' }, none,
            step_bind6 hnh6 (by simp only [core.option.Option.is_none, ↓reduceIte, hfull]; exact step_bind6 htake (by simp)),
            hostSameCore_with_limit host lim', ⟨rfl, rfl, rfl⟩, hlast_le, by simpa using howes, rfl, rfl,
            by simpa using (htakePost.allowed_false hb).1, fun _ h => by cases h⟩
        | true =>
          have htake := htakePost.run; rw [hb] at htake
          have hm1240 : v6.MTU_MIN - v6.HEADER = ok 1240#usize := by
            unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1280#usize) (y := 40#usize) (by scalar_tac))
            rw [hv, show v = 1240#usize from UScalar.eq_of_val_eq hvv.1]
          have hr1232 : (1240#usize : Usize) - 8#usize = ok 1232#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := 1240#usize) (y := 8#usize) (by scalar_tac))
            rw [hv, show v = 1232#usize from UScalar.eq_of_val_eq hvv.1]
          obtain ⟨first, hfirst_ok, _, hfirst_l⟩ := ok_of_spec (cut_spec inv0 1232#usize)
          have hfirst_le : first.length ≤ 1232 := by rw [hfirst_l]; exact Nat.min_le_right _ _
          obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (UScalar.sub_spec (x := 1232#usize) (y := Slice.len first) (by show first.length ≤ 1232; exact hfirst_le))
          obtain ⟨second, hsec_ok, _, hsec_l⟩ := ok_of_spec (cut_spec inv1 rem1)
          have hsec_le : second.length ≤ rem1.val := by rw [hsec_l]; exact Nat.min_le_right _ _
          obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (UScalar.sub_spec (x := rem1) (y := Slice.len second) (by show second.length ≤ rem1.val; exact hsec_le))
          obtain ⟨third, hth_ok, _, hth_l⟩ := ok_of_spec (cut_spec inv2 rem2)
          have hth_le : third.length ≤ rem2.val := by rw [hth_l]; exact Nat.min_le_right _ _
          obtain ⟨h', owe, hsend⟩ :=
            v6_send_time_exceeded_static_spec_3 { host with limit := lim' } q hml hcfg hok he6_ne
              ⟨s6, hs6, hs6le, hs6eq⟩ hr6len hr6take howes hsz_ge hadd_cap fixed.source from_
              first second third 1232#usize (by have := (hostOf_mtu6_ge_1280 hok he6_ne).1; scalar_tac)
          have hbody_eq : (do
            let o1 ← Host.next_hop6 (ipMem R MB) host fixed.source
            if core.option.Option.is_none o1 then ok host
            else if host.icmp.len >= host.icmp.count then ok host
            else do
              let (b4, l) ← icmp.Limit.take host.limit now
              if b4 then do
                let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                let first ← v6.cut inv0 room
                let s1 ← Array.index_usize invoking 1#usize
                let i2 ← room - Slice.len first; let second ← v6.cut s1 i2
                let s2 ← Array.index_usize invoking 2#usize
                let i4 ← room - Slice.len first; let i6 ← i4 - Slice.len second
                let third ← v6.cut s2 i6
                v6.send (ipMem R MB) { host with limit := l } (fixed.source, from_)
                  (.V6TimeExceeded 1#u8) (Array.make 3#usize [first, second, third]) room
              else ok { host with limit := l }) = ok h' := by
            refine step_bind6 hnh6 ?_; simp only [core.option.Option.is_none, ↓reduceIte, hfull]
            refine step_bind6 htake ?_; refine (if_t6 (P := true = true) rfl).trans ?_
            refine step_bind6 hm1240 ?_; refine step_bind6 hr1232 ?_; refine step_bind6 hfirst_ok ?_
            refine step_bind6 (rfl : Array.index_usize invoking 1#usize = ok inv1) ?_
            refine step_bind6 hrem1 ?_; refine step_bind6 hsec_ok ?_
            refine step_bind6 (rfl : Array.index_usize invoking 2#usize = ok inv2) ?_
            refine step_bind6 hrem1 ?_; refine step_bind6 hrem2 ?_
            exact step_bind6 hth_ok hsend.send_ok
          cases howe : owe with
          | none =>
            exfalso; rw [howe] at hsend
            rcases hsend.outcome with hroom_lt | ⟨_, hnh_none⟩ | hfull_eq
            · change 1232 < first.length + second.length + third.length at hroom_lt
              have : rem1.val = 1232 - first.length := by simpa [Slice.len] using hrem1v.1
              have : rem2.val = rem1.val - second.length := by simpa [Slice.len] using hrem2v.1
              omega
            · have hnh_eq : Host.next_hop6 (ipMem R MB) { host with limit := lim' } fixed.source = ok (some nhAddr) := by
                unfold Host.next_hop6 Host.next_hop6_at; rw [← hnh6]; unfold Host.next_hop6_at; rfl
              have hcontra := hnh_none.symm.trans hnh_eq
              rw [Result.ok.injEq] at hcontra; cases hcontra
            · dsimp only at hfull_eq; exact hfull (by show host.icmp.count.val ≤ host.icmp.len.val; omega)
          | some f =>
            rw [howe] at hsend
            obtain ⟨_, hle1280, hle_mtu, htos, _, _, _, _, hok6⟩ := hsend.outcome
            exact ⟨h', some f, hbody_eq, hostSameCore_of_with_limit hsend.core, hsend.routes_eq,
              by rw [hsend.limit]; exact hlast_le,
              by simpa using hsend.owes, hsend.icmp_count, hsend.icmp_size,
              by rw [hsend.limit]; simpa using (htakePost.allowed_true hb).1,
              fun f' hf' => by
                injection hf' with hf'; subst hf'
                exact ⟨by change f.bytes.length ≤ 1232 + 48 at hle1280; omega, hle_mtu, htos, hok6⟩⟩
  by_cases hown : b_own = true
  · have he6_ne : e6 ≠ [] := by
      intro hnil; rw [hown, hnil] at hown_val; simp at hown_val
    obtain ⟨h', owe, hbody, hrest⟩ := hfrom fixed.destination he6_ne
    exact ⟨h', owe, step_bind6 hown_ok (by rw [hown]; simp only [↓reduceIte]; exact hbody), hrest⟩
  · have hown_f : b_own = false := Bool.eq_false_iff.mpr hown
    by_cases hv6_pos : host.v6_len > 0#usize
    · have h0lt_v6 : 0 < host.v6_len.val := hv6_pos
      obtain ⟨c0, hc0_ok, _⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize (by show 0 < s6.length; omega))
      have he6_ne : e6 ≠ [] := by
        intro hnil; have : (s6.val.take host.v6_len.val).length = 0 := by rw [hs6eq, hnil]; rfl
        rw [List.length_take] at this; simp only [Slice.length] at hs6le; omega
      obtain ⟨h', owe, hbody, hrest⟩ := hfrom c0.address he6_ne
      exact ⟨h', owe, step_bind6 hown_ok (by rw [hown_f, if_f6 (by decide), if_t6 hv6_pos]; exact step_bind6 hs6 (step_bind6 hc0_ok hbody)), hrest⟩
    · exact ⟨host, none, step_bind6 hown_ok (by rw [hown_f, if_f6 (by decide), if_f6 hv6_pos]),
        hostSameCore_refl host, ⟨rfl, rfl, rfl⟩, le_max_left _ _, by simpa using howes, rfl, rfl,
        by simpa using hlim, fun _ h => by cases h⟩

end ConfiguredV6Error

#print axioms v6_send_time_exceeded_static_spec_3
#print axioms v6_report_time_exceeded_static_spec_3

end StackGlue.Poll
