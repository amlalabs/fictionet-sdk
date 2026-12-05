import IpLayer.Lemmas.V4.Echo.WriteRoutedEchoHdr

/-! # Sending an IPv4 Echo Reply along a return route (`v4.send_echo_with_route`)

This file: `echo_nibble4`, `send_echo_with_route_full_run`, `send_echo_with_route_push_run`,
`RouteEchoQueued`, `RouteEchoPost`, `send_echo_with_route_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem echo_nibble4 (hl c : Nat) (h : hl = 20 + (4 + c * 4)) (hc : c ≤ 9) :
    (64 + hl / 4) / 16 = 4 := by omega

/-- `v4.send_echo_with_route` up to the reply slot: with the slot taken and the ring full, it
gives the slot back and returns the host with the ring as `back none` leaves it. -/
private theorem send_echo_with_route_full_run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    {i_c4 opt_len hl_u mtu_cap capU hl8 i4 roomU totU : Usize}
    {hop : fictionet_core.addresses.Address} {pay : Slice U8}
    {slot_back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    (hi_c4 : route.count * 4#usize = ok i_c4) (hopt_len : 4#usize + i_c4 = ok opt_len)
    (hhl_u : v4.HEADER + opt_len = ok hl_u)
    (hohop : Host.next_hop4_for mem h from_ route.dst 0#u8 = ok (some hop))
    (hmtu_cap : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap)
    (hcap_op : (if mtu_cap < h.icmp.size then ok mtu_cap else ok h.icmp.size) = ok capU)
    (hhl8 : hl_u + 8#usize = ok hl8) (hnot_lt_hl8 : ¬ (capU < hl8))
    (hi4 : capU - hl_u = ok i4) (hroomU : i4 - 8#usize = ok roomU)
    (hpay_op : (if Slice.len data > roomU then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
       else ok data) = ok pay)
    (htotU : hl8 + Slice.len pay = ok totU)
    (hslot_op : icmp.Icmp.slot mem h.icmp = ok (none, slot_back)) :
    v4.send_echo_with_route mem h from_ route request data =
      ok { h with icmp := slot_back none } := by
  unfold v4.send_echo_with_route
  refine step_bind hi_c4 ?_
  refine step_bind hopt_len ?_
  refine step_bind hhl_u ?_
  refine step_bind hohop ?_
  have hmtu_cap' : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap := hmtu_cap
  cases hpm : h.payload_max with
  | mk p4 p6 =>
    rw [hpm] at hmtu_cap'
    dsimp only at hmtu_cap'
    refine step_bind (a := UScalar.cast .Usize p4) rfl ?_
    refine step_bind hmtu_cap' ?_
    refine step_bind hcap_op ?_
    refine step_bind hhl8 ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_lt_hl8)) ?_
    refine step_bind hi4 ?_
    refine step_bind hroomU ?_
    refine step_bind hpay_op ?_
    refine step_bind htotU ?_
    refine step_bind hslot_op ?_
    rfl

/-- `v4.send_echo_with_route` with a reply slot: it writes the reply into the slot and pushes it
onto the ring, given each step's result. -/
private theorem send_echo_with_route_push_run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    {i_c4 opt_len hl_u mtu_cap capU hl8 i4 roomU totU nw : Usize}
    {hop : fictionet_core.addresses.Address}
    {pay place out0 s_pay s_pay1 s2 s3 s5 s6 out18 : Slice U8} {ok_s : Bool}
    {slot_back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    {back0 back1 back2 back3 : Slice U8 → Slice U8} {icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    (hi_c4 : route.count * 4#usize = ok i_c4) (hopt_len : 4#usize + i_c4 = ok opt_len)
    (hhl_u : v4.HEADER + opt_len = ok hl_u)
    (hohop : Host.next_hop4_for mem h from_ route.dst 0#u8 = ok (some hop))
    (hmtu_cap : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap)
    (hcap_op : (if mtu_cap < h.icmp.size then ok mtu_cap else ok h.icmp.size) = ok capU)
    (hhl8 : hl_u + 8#usize = ok hl8) (hnot_lt_hl8 : ¬ (capU < hl8))
    (hi4 : capU - hl_u = ok i4) (hroomU : i4 - 8#usize = ok roomU)
    (hpay_op : (if Slice.len data > roomU then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
       else ok data) = ok pay)
    (htotU : hl8 + Slice.len pay = ok totU)
    (hslot_op : icmp.Icmp.slot mem h.icmp = ok (some place, slot_back))
    (hnot_gt_pl : ¬ (totU > Slice.len place))
    (hmut0 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) place
        { «end» := totU } = ok (out0, back0))
    (hmut1 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out0
        { start := hl8 } = ok (s_pay, back1))
    (hcopy1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s_pay pay = ok s_pay1)
    (hmut2 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back1 s_pay1) { start := hl_u } = ok (s2, back2))
    (hiw : fictionet_proto_ip.icmp.write { checksum := 0#u16, message := .V4EchoReply request } s2 =
        ok (core.result.Result.Ok nw, s3))
    (hnw8 : nw.val = 8)
    (hmut3 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back2 s3) { start := hl_u } = ok (s5, back3))
    (hseal_s5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6))
    (hhdr_run : ∀ {α : Type} (cont : Slice U8 → Result α),
        writeRoutedEchoHdrK (back3 s6) hl_u i_c4 totU h.config.hop_limit from_ route cont = cont out18)
    (hpush : icmp.Icmp.push mem (slot_back (some (back0 out18))) totU hop = ok icmp') :
    v4.send_echo_with_route mem h from_ route request data = ok { h with icmp := icmp' } := by
  unfold v4.send_echo_with_route
  refine step_bind hi_c4 ?_
  refine step_bind hopt_len ?_
  refine step_bind hhl_u ?_
  refine step_bind hohop ?_
  have hmtu_cap' : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap := hmtu_cap
  cases hpm : h.payload_max with
  | mk p4 p6 =>
    rw [hpm] at hmtu_cap'
    dsimp only at hmtu_cap'
    refine step_bind (a := UScalar.cast .Usize p4) rfl ?_
    refine step_bind hmtu_cap' ?_
    refine step_bind hcap_op ?_
    refine step_bind hhl8 ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_lt_hl8)) ?_
    refine step_bind hi4 ?_
    refine step_bind hroomU ?_
    refine step_bind hpay_op ?_
    refine step_bind htotU ?_
    refine step_bind hslot_op ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_gt_pl)) ?_
    refine step_bind hmut0 ?_
    refine step_bind hmut1 ?_
    refine step_bind hcopy1 ?_
    refine step_bind hmut2 ?_
    refine step_bind hiw ?_
    refine step_bind (a := (true, s3)) (by
      change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
      rw [hnw8]; exact bind_ok true _) ?_
    refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
    refine step_bind hmut3 ?_
    refine step_bind hseal_s5 ?_
    have hstep := hhdr_run (fun out18' => do
      let i16 ← icmp.Icmp.push mem (slot_back (some (back0 out18'))) totU hop
      ok { h with icmp := i16, payload_max := (p4, p6) })
    refine Eq.trans hstep ?_
    refine step_bind hpush ?_
    rw [← hpm]

/-- What `v4.send_echo_with_route` queued: the frame `f` carrying the Echo Reply `out` with
data `pay_w` for the next hop `nh`, and the invariant after it, with its witnesses, by name. -/
structure RouteEchoQueued
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    (hdr_len room : Nat) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Type where
  nh : U32
  f : StackBoundary.Frame
  out : Ipv4Datagram
  pay_w : Bytes
  hop : hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = some nh
  fits : f.bytes.length ≤ c.mtu.val
  next_hop_eq : f.nextHop = natBytes 4 nh.val
  carries : Carries4 out f
  whole : Ipv4Whole out
  ihl_eq : out.header.ihl.toNat = hdr_len / 4
  tos_zero : out.header.tos.toNat = 0
  total_length_eq : out.header.totalLength.toNat = hdr_len + 8 + pay_w.length
  ttl_eq : out.header.ttl.toNat = c.hop_limit.val
  protocol_icmp : out.header.protocol.toNat = 1
  src_eq : out.header.src = from_.bv
  dst_eq : out.header.dst = route.dst.bv
  payload_encodes : Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv pay_w) out.payload
  data_fits : (if data.length ≤ room then pay_w = wire data.val
               else pay_w <+: wire data.val ∧ pay_w.length = room)
  route_option : (if route.opt_kind = 131#u8
       then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ out.header.options
  owed_ok : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f))

/-- What `v4.send_echo_with_route` does: an ICMPv4 Echo Reply to `route.dst` through the reversed
source route, with an IP header of `hdr_len` octets and at most `room` octets of data. -/
structure RouteEchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    (hdr_len room : Nat) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.send_echo_with_route mem s.host from_ route request data = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  outcome : (hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = none ∧ h' = s.host) ∨
   (s.host.icmp.len.val = s.host.icmp.count.val ∧ h' = s.host) ∨
   Nonempty (RouteEchoQueued mem c e4 e6 g4 g6 s q from_ route request data hdr_len room h')

theorem send_echo_with_route_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (from_ : U32) (route : v4.ReturnRoute)
    (hk_sr : route.opt_kind = 131#u8 ∨ route.opt_kind = 137#u8)
    (hcnt_pos : 1 ≤ route.count.val) (hcnt_le9 : route.count.val ≤ 9)
    (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8) :
    let hdr_len := 20 + (4 + route.count.val * 4)
    let room := c.mtu.val - hdr_len - 8
    ∃ h', RouteEchoPost mem c e4 e6 g4 g6 s q from_ route request data hdr_len room h' := by
  intro hdr_len room
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  obtain ⟨i_c4, hi_c4, hi_c4v⟩ := ok_of_spec (Usize.mul_spec (x := route.count) (y := 4#usize) (by scalar_tac))
  obtain ⟨opt_len, hopt_len, hopt_lenv⟩ := ok_of_spec (Usize.add_spec (x := 4#usize) (y := i_c4) (by scalar_tac))
  obtain ⟨hl_u, hhl_u, hhl_uv⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := opt_len) (by scalar_tac))
  have hhl_eq : hl_u.val = hdr_len := by dsimp only [hdr_len]; rw [hhl_uv, hopt_lenv, hi_c4v, hhdr4]; rfl
  obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
    (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ route.dst 0#u8)
  rw [hinv.cfgEq, hs4eq] at hohop_eq
  cases hhop_case : hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 with
  | none =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    refine ⟨s.host, {
      run := ?_,
      limit_last := rfl,
      now_kept := rfl,
      outcome := Or.inl ⟨hhop_case, rfl⟩ }⟩
    unfold v4.send_echo_with_route
    simp only [hi_c4, hopt_len, hhl_u, hohop, bind_ok]; rfl
  | some nh =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    have hpmax1 : (UScalar.cast .Usize s.host.payload_max.1 : Usize).val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, hinv.pmax.payload4]
      have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨mtu_cap, hmtu_cap, hmtu_capv⟩ := ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize s.host.payload_max.1) (y := v4.HEADER) (by scalar_tac))
    have hmtu_cap_eq : mtu_cap.val = c.mtu.val := by rw [hmtu_capv, hpmax1, hhdr4]; change c.mtu.val - 20 + 20 = c.mtu.val; omega
    let capU : Usize := if mtu_cap < s.host.icmp.size then mtu_cap else s.host.icmp.size
    have hcap_op : (if mtu_cap < s.host.icmp.size then ok mtu_cap else ok s.host.icmp.size) = ok capU := by
      dsimp only [capU]; split_ifs <;> rfl
    have hcap_eq : capU.val = c.mtu.val := by
      dsimp only [capU]; split_ifs with hlt
      · exact hmtu_cap_eq
      · have : s.host.icmp.size.val ≤ mtu_cap.val := by scalar_tac
        omega
    obtain ⟨hl8, hhl8, hhl8v⟩ := ok_of_spec (Usize.add_spec (x := hl_u) (y := 8#usize) (by scalar_tac))
    have hnot_lt_hl8 : ¬ (capU < hl8) := by
      show ¬ (capU.val < hl8.val); rw [hcap_eq, hhl8v, hhl_eq]; dsimp only [hdr_len]; change ¬ (c.mtu.val < (20 + (4 + route.count.val * 4)) + 8); omega
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.sub_spec (x := capU) (y := hl_u) (by rw [hcap_eq, hhl_eq]; dsimp only [hdr_len]; omega))
    obtain ⟨roomU, hroomU, hroomUv⟩ := ok_of_spec (Usize.sub_spec (x := i4) (y := 8#usize) (by rw [hi4v.1, hcap_eq, hhl_eq]; dsimp only [hdr_len]; change 8 ≤ c.mtu.val - (20 + (4 + route.count.val * 4)); omega))
    have hroom_eq : roomU.val = room := by dsimp only [room, hdr_len] at hhl_eq ⊢; rw [hroomUv.1, hi4v.1, hcap_eq, hhl_eq]; rfl
    obtain ⟨pay, hpay_op, hpay_le, hpay_rel⟩ :
        ∃ pay : Slice U8,
          (if Slice.len data > roomU then
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
           else ok data) = ok pay ∧
          pay.length ≤ room ∧
          (if data.length ≤ room then wire pay.val = wire data.val
           else wire pay.val <+: wire data.val ∧ pay.length = room) := by
      by_cases hgt : Slice.len data > roomU
      · have hgt' : room < data.length := by
          have : roomU.val < (Slice.len data).val := hgt
          simpa [Slice.len, Slice.length, hroom_eq] using this
        obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
              { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
          step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
        refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
        simp only [show ¬ data.length ≤ room by omega, ↓reduceIte]
        refine ⟨?_, by omega⟩
        rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
      · have hle' : data.length ≤ room := by
          have : ¬ (roomU.val < (Slice.len data).val) := hgt
          change ¬ roomU.val < data.length at this; omega
        exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
    obtain ⟨totU, htotU, htotUv⟩ := ok_of_spec (Usize.add_spec (x := hl8) (y := Slice.len pay) (by
      have hmtu_hi := (hostOf_mtu4_ge_576 hinv.cfgOk).2
      have hplen_val : (Slice.len pay).val = pay.length := rfl
      have : hl8.val + (Slice.len pay).val ≤ 65535 := by
        rw [hhl8v, hhl_eq, hplen_val]; dsimp only [room, hdr_len] at hpay_le ⊢; omega
      scalar_tac))
    have htot_eq : totU.val = hdr_len + 8 + pay.length := by
      rw [htotUv, hhl8v, hhl_eq]; rfl
    have htot_le_mtu : totU.val ≤ c.mtu.val := by rw [htot_eq]; dsimp only [room, hdr_len] at hpay_le ⊢; omega
    by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
    · obtain ⟨slot_back, hslot_op, hback_eq⟩ :=
        IpLayerQueue.slot_full mem s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
      refine ⟨s.host, {
        run := ?_,
        limit_last := rfl,
        now_kept := rfl,
        outcome := Or.inr (Or.inl ⟨hfull, rfl⟩) }⟩
      rw [send_echo_with_route_full_run mem s.host from_ route request data hi_c4 hopt_len hhl_u hohop
        hmtu_cap hcap_op hhl8 hnot_lt_hl8 hi4 hroomU hpay_op htotU hslot_op, hback_eq]
    · have hlt_cnt : s.host.icmp.len.val < s.host.icmp.count.val := by
        have := hinv.owed.len_le; omega
      obtain ⟨place, slot_back, hslotPost⟩ :=
        IpLayerQueue.slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_cnt
      have hslot_op := hslotPost.run; have hplen := hslotPost.slot_length
      have hback_all := hslotPost.write_back
      have hnot_gt_pl : ¬ (totU > Slice.len place) := by
        show ¬ (totU.val > place.length); omega
      obtain ⟨out0, back0, hmut0, hwin_out0⟩ := slice_to_mut_ok place { «end» := totU }
        (by dsimp only; scalar_tac)
      have hout0_len : out0.length = totU.val := hwin_out0.length_eq
      have hback0 : ∀ s', (back0 s').val = place.val.setSlice! 0 s'.val := hwin_out0.back_eq
      obtain ⟨s_pay, back1, hmut1, hwin_s_pay⟩ := slice_from_mut_ok out0 { start := hl8 }
        (by dsimp only; scalar_tac)
      have hs_pay_len : s_pay.length = out0.length - hl8.val := hwin_s_pay.length_eq
      have hback1 : ∀ s', (back1 s').val = out0.val.setSlice! hl8.val s'.val := hwin_s_pay.back_eq
      have hsp_eq_pay : s_pay.length = pay.length := by
        rw [hs_pay_len, hout0_len, htot_eq, hhl8v, hhl_eq]; omega
      obtain ⟨s_pay1, hcopy1, hs_pay1_v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s_pay pay ⦃ r => r.val = pay.val ⦄ by
        step as ⟨r, hr⟩; exact congrArg Slice.val hr)
      let out1 := back1 s_pay1
      have hout1_len : out1.length = totU.val := by
        show out1.val.length = totU.val; rw [hback1, List.length_setSlice!]; exact hout0_len
      have hout1_drop_hl8 : out1.val.drop hl8.val = pay.val := by
        rw [hback1, hs_pay1_v]
        have h1 : pay.val.length = totU.val - hl8.val := by simp [Slice.length] at htotUv ⊢; omega
        have h2 : out0.val.length = totU.val := hout0_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨s2, back2, hmut2, hwin_s2⟩ := slice_from_mut_ok out1 { start := hl_u }
        (by show hl_u.val ≤ out1.length; rw [hout1_len]; omega)
      have hs2_v : s2.val = out1.val.drop hl_u.val := hwin_s2.val_eq
      have hs2_len : s2.length = out1.length - hl_u.val := hwin_s2.length_eq
      have hback2 : ∀ s', (back2 s').val = out1.val.setSlice! hl_u.val s'.val := hwin_s2.back_eq
      have hs2_len_eq : s2.length = 8 + pay.length := by rw [hs2_len, hout1_len, htot_eq, hhl_eq]; omega
      have hs2_drop8 : s2.val.drop 8 = pay.val := by
        rw [hs2_v, List.drop_drop, show hl_u.val + 8 = hl8.val by omega, hout1_drop_hl8]
      obtain ⟨⟨r_w, s3⟩, hiw, hwrite_ok⟩ := ok_of_spec
        (IcmpWrite.write_ok_cases { checksum := 0#u16, message := .V4EchoReply request } s2)
      have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
        cases r_w with
        | Ok nw =>
          obtain ⟨_, _, _, hwr⟩ := IcmpWrite.written _ s2 hiw
          have hnf := hwr.length_eq_fields
          have hs3l := hwr.length_eq
          refine ⟨nw, rfl, ?_, hs3l⟩
          simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
        | Err err =>
          exfalso
          obtain ⟨o', ho'⟩ := v4_icmp_write_ok (.V4EchoReply request) s2 (by omega) trivial
          rw [ho'] at hiw
          have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
            simpa only [Result.ok.injEq] using hiw
          exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
      obtain ⟨nw, rfl, hnw8, hs3_len⟩ := hr_w_ok
      obtain ⟨ok_s, s6, hseal, _⟩ := IcmpChecksum.sealed4 s3
      have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := .V4EchoReply request } s2 trivial
      rw [hiw, bind_ok] at hws
      change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
      rw [hseal, bind_ok] at hws
      change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
      rw [WP.spec_ok] at hws
      obtain ⟨_, hlen6, _, henc_i⟩ := hws
      -- Match `s3` with `s5 = out2[hl_u..]`:
      let out2 := back2 s3
      have hout2_len : out2.length = totU.val := by
        show out2.val.length = totU.val; rw [hback2, List.length_setSlice!]; exact hout1_len
      obtain ⟨s5, back3, hmut3, hwin_s5⟩ := slice_from_mut_ok out2 { start := hl_u }
        (by show hl_u.val ≤ out2.length; rw [hout2_len]; omega)
      have hs5_v : s5.val = out2.val.drop hl_u.val := hwin_s5.val_eq
      have hback3 : ∀ s', (back3 s').val = out2.val.setSlice! hl_u.val s'.val := hwin_s5.back_eq
      have hs5_is_s3 : s5 = s3 := by
        apply Slice.ext s5 s3
        rw [hs5_v, hback2]
        have h1 : s3.val.length = totU.val - hl_u.val := by show s3.length = _; rw [hs3_len, hs2_len_eq]; omega
        have h2 : out1.val.length = totU.val := hout1_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      have hseal_s5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6) := by
        rw [hs5_is_s3]; exact hseal
      -- Now step through the IPv4 header + route option writes on `out3 = back3 s6`!
      let out3 := back3 s6
      have hout3_len : out3.length = totU.val := by
        show out3.val.length = totU.val; rw [hback3, List.length_setSlice!]; exact hout2_len
      have hout3_drop_hl : out3.val.drop hl_u.val = s6.val := by
        rw [hback3]
        have h1 : s6.val.length = totU.val - hl_u.val := by
          show s6.length = _; rw [hlen6, hs2_len_eq, htot_eq, hhl_eq]; omega
        have h2 : out2.val.length = totU.val := hout2_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨out18, dg, hhdr⟩ :=
        writeRoutedEchoHdr_spec out3 hl_u i_c4 totU s.host.config.hop_limit from_ route s6
          hk_sr hcnt_pos hcnt_le9 hi_c4 hi_c4v hhl_eq hout3_len
          (by rw [hlen6, hs2_len_eq, htot_eq, hhl_eq]; omega)
          (by have := (hostOf_mtu4_ge_576 hinv.cfgOk).2; omega) hout3_drop_hl
      have hlen18 := hhdr.bytes_length
      have henc4 := hhdr.encodes
      have hmean_f := hhdr.meaning
      have hihl4 := hhdr.header_ihl
      have htl4 := hhdr.header_total_length
      have htos4 := hhdr.header_tos
      have hdf4 := hhdr.header_df
      have hmf4 := hhdr.header_mf
      have hfo4 := hhdr.header_fragment_offset
      have httl4 := hhdr.header_ttl
      have hpr4 := hhdr.header_protocol
      have hsrc4 := hhdr.header_src
      have hdst4 := hhdr.header_dst
      have hpay4 := hhdr.payload
      have hopt_mem := hhdr.route_option
      have hb0_18 := hhdr.first_byte
      have hsrc_18 := hhdr.source_bytes
      have hdst_18 := hhdr.destination_bytes
      have htos_18 := hhdr.tos_byte
      -- Push onto `host.icmp`:
      let place1 := back0 out18
      have hplace1_len : place1.length = s.host.icmp.size.val := by
        show place1.val.length = _; rw [hback0, List.length_setSlice!]; exact hplen
      have hplace1_take : place1.val.take totU.val = out18.val := by
        rw [hback0]
        have hl18 : out18.val.length = totU.val := hlen18
        unfold List.setSlice!
        have hle_p : totU.val ≤ place.val.length := by show totU.val ≤ place.length; omega
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl18, Nat.min_eq_left hle_p]
        rw [List.take_append_of_le_length (by simp [hl18]), List.take_take, Nat.min_self,
          List.take_of_length_le (by rw [hl18])]
      obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
      obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn totU
        (.V4 (core.num.U32.to_be_bytes nh)) (by omega)
      have hrun_eq : v4.send_echo_with_route mem s.host from_ route request data =
          ok { s.host with icmp := icmp' } :=
        send_echo_with_route_push_run mem s.host from_ route request data hi_c4 hopt_len hhl_u hohop
          hmtu_cap hcap_op hhl8 hnot_lt_hl8 hi4 hroomU hpay_op htotU hslot_op hnot_gt_pl hmut0 hmut1
          hcopy1 hmut2 hiw hnw8 hmut3 hseal_s5 hhdr.writes hpush
      have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take totU.val), 0⟩ : StackBoundary.Frame) =
          ⟨natBytes 4 nh.val, wire out18.val, 0⟩ := by
        simp [addrOf, u32_to_be_bytes_wire, hplace1_take]
      rw [hf_eq] at howes'
      have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire pay.val := by
        rw [← List.map_drop, hs2_drop8]; rfl
      clear hmut0 hback0 hmut1 hback1 hcopy1 hmut2 hback2 hiw hseal hmut3 hback3 hseal_s5
        hhdr hpush hslot_op hback_all hplace1_len hplace1_take hf_eq hwrite_ok
        hs5_is_s3 hs5_v hs2_v hout1_drop_hl8 hs2_drop8 hsp_eq_pay hout3_drop_hl
      let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out18.val, 0⟩
      have hf_len : f.bytes.length = totU.val := by dsimp only [f]; rw [wire_length]; exact hlen18
      have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
        rintro ⟨_, h6⟩; rw [show byteAt f.bytes 0 = 64 + hl_u.val / 4 from hb0_18, hhl_eq] at h6
        dsimp only [hdr_len] at h6; omega
      have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 route.dst.val, 0⟩ := by
        simp [Whole.key4, f, hsrc_18, hdst_18, htos_18]
      have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
        unfold OwedFrameOk
        have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := decide_eq_false hnot6
        refine ⟨hf_len.le.trans htot_le_mtu, rfl,
          fun _ => ⟨⟨dg, hmean_f, hdf4, hmf4, hfo4⟩, by rw [show byteAt f.bytes 0 = 64 + hl_u.val / 4 from hb0_18]; exact echo_nibble4 _ _ (by rw [hhl_eq]) hcnt_le9⟩, fun st hst => ?_⟩
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
        have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ route.dst 0#u8
        rw [hhop_case] at hfh; exact hfh
      have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := icmp' } }
          (q.owe q.paths (some f)) :=
        { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
          pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
          groups4 := hinv.groups4, groups6 := hinv.groups6,
          last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
          reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
          owed := howes',
          icmpCountHalf := by rw [hcnt_eq']; exact hinv.icmpCountHalf,
          icmpSize := by rw [hsz_eq']; exact hinv.icmpSize,
          owedOk := by
            intro fr hfr
            simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
            rcases hfr with hm | rfl
            · exact hinv.owedOk fr hm
            · exact howed_f
          limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
          sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl hcnt_eq' rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
      have hx_enc : Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv (wire pay.val)) dg.payload := by
        rw [hpay4]
        have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
          BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
        simpa [wire, hd8, hbv16] using henc_i
      refine ⟨{ s.host with icmp := icmp' }, {
        run := hrun_eq,
        limit_last := rfl,
        now_kept := rfl,
        outcome := Or.inr (Or.inr ⟨{
          nh := nh, f := f, out := dg, pay_w := wire pay.val, hop := hhop_case, fits := hf_len.le.trans htot_le_mtu, next_hop_eq := rfl,
          carries := ⟨henc4, by rw [htos4]⟩, whole := ⟨hfo4, hmf4⟩,
          ihl_eq := by rw [hihl4, hhl_eq], tos_zero := htos4,
          total_length_eq := by rw [htl4, htot_eq, wire_length],
          ttl_eq := by rw [httl4, hinv.cfgEq], protocol_icmp := hpr4, src_eq := hsrc4,
          dst_eq := hdst4, payload_encodes := hx_enc,
          data_fits := by simpa [wire_length] using hpay_rel, route_option := hopt_mem,
          owed_ok := howed_f, inv := hinv' }⟩) }⟩

end IpLayerV4
