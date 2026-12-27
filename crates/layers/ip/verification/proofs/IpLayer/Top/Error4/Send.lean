import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Lemmas.Id4.Sends
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.SpecFields.Write4
import IpLayer.Lemmas.WireMut
import IpLayer.Top.Error4.Key
import IpLayer.Top.Routed.Frame

/-! # What `v4::send` sends, given the next hop

`v4_send_hop`: with the next hop `hop` of the host in hand, `v4.send` queues one ICMPv4 message to it, or
nothing when the message does not fit, there is no hop, or the queue is full. It reads no invariant, so it serves
a host with static routes and one without. The message draws an Identification (`Sent4.ids`). `Sent4.routed_inv` is the
invariant after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

/-- The frame `f` that `v4.send` owes for the message `meaning`, to the next hop `nh`: it carries the datagram
`out` with the whole quote `whole`, cut to `data` when the MTU is too small. -/
structure SentFrame4 (c : Config) (from_ to_ : U32) (meaning : Icmp4Message) (whole data : Slice U8) (nh : U32)
    (f : StackBoundary.Frame) (out : Ipv4Datagram) : Prop where
  next_hop : f.nextHop = natBytes 4 nh.val
  length_eq : f.bytes.length = 28 + data.length
  fits : f.bytes.length ≤ c.mtu.val
  tos : f.tos = 0
  carries : CarriesCut c.mtu.val whole out f
  unfragmented : Ipv4Whole out
  dont_fragment : out.header.df = false
  tos_zero : out.header.tos.toNat = 0
  ttl_eq : out.header.ttl.toNat = c.hop_limit.val
  protocol_icmp : out.header.protocol.toNat = 1
  src_eq : out.header.src = from_.bv
  dst_eq : out.header.dst = to_.bv
  payload_encodes : Icmp4Encodes meaning out.payload
  ihl_eq : out.header.ihl.toNat = 5
  total_length_eq : out.header.totalLength.toNat = 28 + whole.length

/-- It goes from `from_` to `to_`, and asks for no service. -/
theorem SentFrame4.key4 {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out) :
    Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, (0#u8 : U8).val⟩ := by
  rw [key4_of_carriesCut sent.carries]
  unfold key4Datagram
  rw [sent.src_eq, sent.dst_eq, sent.tos_zero]; rfl

theorem SentFrame4.version {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out) :
    byteAt f.bytes 0 / 16 = 4 := by
  obtain ⟨_, _, carries, _⟩ := sent.carries
  by_contra wrong
  exact carries.1.1 .badVersion ⟨by have := sent.length_eq; omega, wrong⟩

theorem SentFrame4.header4 {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out) :
    OwedHeader4 f.bytes := by
  obtain ⟨_, _, carries, same⟩ := sent.carries
  rcases same with rfl | ⟨_, _, _, header⟩
  · exact owedHeader4_of carries.1.fields.meaning sent.version sent.ihl_eq sent.unfragmented.2 sent.unfragmented.1
  · exact owedHeader4_of carries.1.fields.meaning sent.version (by rw [header]; exact sent.ihl_eq)
      (by rw [header]; exact sent.unfragmented.2) (by rw [header]; exact sent.unfragmented.1)

/-- Read when it leaves, the frame carries a datagram that is not atomic, with the Identification of `out`, from `from_`
to `to_`. -/
theorem SentFrame4.datagram {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out) :
    ∃ d, owedDatagram4 ipChoices f = some d ∧ ¬ Ipv4Atomic d ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.identification = out.header.identification ∧ Ipv4IdKey d = (from_.val, to_.val, 1) := by
  have version := sent.version
  obtain ⟨_, d, carries, same⟩ := sent.carries
  have header : d.header.ihl = out.header.ihl ∧ d.header.df = out.header.df ∧ d.header.mf = out.header.mf ∧
      d.header.fragmentOffset = out.header.fragmentOffset ∧ d.header.identification = out.header.identification ∧
      d.header.src = out.header.src ∧ d.header.dst = out.header.dst ∧ d.header.protocol = out.header.protocol := by
    rcases same with rfl | ⟨_, _, _, header⟩
    · simp
    · rw [header]; simp
  obtain ⟨ihl, df, mf, offset, id, src, dst, protocol⟩ := header
  have first := first_octet carries.1.fields.meaning version (by rw [ihl]; exact sent.ihl_eq)
  have whole_ : d.header.fragmentOffset.toNat = 0 := by rw [offset]; exact sent.unfragmented.1
  refine ⟨d, ?_, fun atomic => ?_, mf.trans sent.unfragmented.2, whole_, id, ?_⟩
  · have meaning : ipv4Meaning f.bytes false ipChoices.timestampOption = some d :=
      (ipv4Meaning_sending_eq_recv_no_opts f.bytes (by unfold v4HeaderLen v4Ihl; omega)).symm.trans
        carries.1.fields.meaning
    simp only [owedDatagram4, meaning, whole_, ↓reduceIte, decide_eq_true_eq]
    exact ite_eq_right fun six => by omega
  · exact Bool.noConfusion (atomic.1.symm.trans (df.trans sent.dont_fragment))
  · simp only [Ipv4IdKey, src, dst, protocol, sent.src_eq, sent.dst_eq, sent.protocol_icmp]
    rfl

/-- The datagram `out` from `from_` to `to_` drew its Identification from the counters of `host`, which left those of `h'`;
the counter could not begin anew while other messages waited. -/
def Drew (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (from_ to_ : U32) (out : Ipv4Datagram) : Prop :=
  ∃ (life : U64) (id : U16), 0 < life.val ∧ out.header.identification.toNat = id.val ∧
    IpLayerId4.Issue host.ident4 h'.ident4 ⟨from_, to_, 1#u8⟩ host.now life (host.icmp.len > 0#usize) id

/-- What `v4.send` leaves when the next hop is `hop`: the host `h'` and the frames `owe` it owes for it. -/
structure Sent4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owed : List StackBoundary.Frame) (from_ to_ : U32)
    (msg : fictionet_proto_ip.icmp.Message) (meaning : Icmp4Message) (whole data : Slice U8) (hop : Option U32)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send mem host (from_, to_) msg data = ok h'
  kept : h' = { host with icmp := h'.icmp, ident4 := h'.ident4 }
  owes : Owes mem h'.icmp (owed ++ owe)
  count : h'.icmp.count = host.icmp.count
  size : h'.icmp.size = host.icmp.size
  outcome :
    (owe = [] ∧ h'.ident4 = host.ident4 ∧
      (c.mtu.val < 28 + data.length ∨ hop = none ∨ host.icmp.len.val = host.icmp.count.val)) ∨
    ∃ nh f out, owe = [f] ∧ hop = some nh ∧ SentFrame4 c from_ to_ meaning whole data nh f out ∧ Drew host h' from_ to_ out

/-- `v4.send` for an Echo Reply, a Destination Unreachable and a Time Exceeded. -/
theorem v4_send_hop {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem) {c : Config}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (cfg : host.config = c)
    (hmtu_lo : 28 ≤ c.mtu.val) (hmtu_hi : c.mtu.val ≤ 65535) {owed : List StackBoundary.Frame}
    (owes : Owes mem host.icmp owed) (size : c.mtu.val ≤ host.icmp.size.val)
    (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) {whole data : Slice U8}
    (sent : QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire whole.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
            v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) {hop : Option U32}
    (next : Host.next_hop4_for mem host from_ to_ 0#u8 =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway))) :
    ∃ h' owe, Sent4 mem c host owed from_ to_ msg meaning whole data hop h' owe := by
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (show 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ by step as ⟨x, hx⟩; exact hx)
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  by_cases hgt_mtu : lenU > host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [cfg] at hgt_mtu; scalar_tac
    refine ⟨host, [], {
      run := by
        unfold v4.send; dsimp only
        refine step_bind hstep_len (step_bind hadd_len ?_)
        simp only [hgt_mtu, ↓reduceIte]
      kept := rfl
      owes := by simpa using owes
      count := rfl
      size := rfl
      outcome := Or.inl ⟨rfl, rfl, Or.inl hbig⟩ }⟩
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [cfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ host.icmp.size.val := Nat.le_trans hle_mtu size
    cases hhop : hop with
    | none =>
      refine ⟨host, [], {
        run := by
          unfold v4.send; dsimp only
          refine step_bind hstep_len (step_bind hadd_len ?_)
          simp only [hgt_mtu, ↓reduceIte]
          exact step_bind (by rw [next, hhop]) rfl
        kept := rfl
        owes := by simpa using owes
        count := rfl
        size := rfl
        outcome := Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩ }⟩
    | some nh =>
      obtain ⟨life, lifetime, alive⟩ := identification_lifetime_spec mem host
      by_cases hfull : host.icmp.len.val = host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ := slot_full mem host.icmp owed owes half hfull
        let h' := { host with icmp := back none }
        have hh'_eq : h' = host := by simp [h', hback_eq]
        refine ⟨h', [], {
          run := by
            unfold v4.send; dsimp only
            refine step_bind hstep_len (step_bind hadd_len ?_)
            simp only [hgt_mtu, ↓reduceIte]
            refine step_bind (by rw [next, hhop]) ?_
            exact step_bind lifetime (step_bind hslot rfl)
          kept := rfl
          owes := by rw [hh'_eq]; simpa using owes
          count := by rw [hh'_eq]
          size := by rw [hh'_eq]
          outcome := Or.inl ⟨rfl, rfl, Or.inr (Or.inr hfull)⟩ }⟩
      · have hlt_c : host.icmp.len.val < host.icmp.count.val := by have := owes.len_le; omega
        obtain ⟨place, back, hslotPost⟩ :=
          slot_push mem laws host.icmp owed owes half hlt_c
        have hslot := hslotPost.run; have hplen := hslotPost.slot_length; have hback_all := hslotPost.write_back
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [hlenU_val] using hfit_sz
        obtain ⟨out0, back0, hidx0, hwin_out0⟩ := slice_to_mut_ok place { «end» := lenU } (by dsimp only; scalar_tac)
        have hout0_len := hwin_out0.length_eq; have hback0 := hwin_out0.back_eq
        obtain ⟨s_d, back1, hidx1, hwin_s_d⟩ := slice_from_mut_ok out0 { start := 28#usize } (by dsimp only; scalar_tac)
        have hsd_len := hwin_s_d.length_eq; have hback1 := hwin_s_d.back_eq
        have hsd_eq_d : s_d.length = data.length := by
          have h28 : ({ start := 28#usize } : core.ops.range.RangeFrom Usize).start.val = 28 := rfl
          rw [hsd_len, h28, hout0_len, hlenU_val]; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, hlenU_val] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by simpa [Slice.length, hlenU_val] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨s2, back2, hidx2, hwin_s2⟩ := slice_from_mut_ok out1 { start := 20#usize } (by dsimp only; scalar_tac)
        have hs2_eq := hwin_s2.val_eq; have hs2_len := hwin_s2.length_eq; have hback2 := hwin_s2.back_eq
        have hs2_len_eq : s2.length = 8 + data.length := by
          have h20 : ({ start := 20#usize } : core.ops.range.RangeFrom Usize).start.val = 20 := rfl
          rw [hs2_len, h20, hout1_len]; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by rw [hs2_eq, List.drop_drop]; simpa using hout1_drop28
        obtain ⟨s3, hw_icmp⟩ := v4_icmp_write_ok msg s2 (by omega) (by
          cases msg with
          | V4EchoReply _ => trivial
          | V4DestinationUnreachable _ mtu =>
            cases mtu with
            | Unused => exact message.1
            | Mtu _ => exact message
          | V4TimeExceeded _ => exact message.1
          | _ => exact message)
        obtain ⟨_, _, _, hwr_i⟩ := IcmpWrite.written _ s2 hw_icmp
        have hlen3_s2 : s3.length = s2.length := hwr_i.length_eq
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨ok_s, s6, hseal, _⟩ := IcmpChecksum.sealed4 s3
        have hlen6 := (IpLayerTop.seal4_answers hseal).1.trans hlen3_s2
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨s5, back3, hidx3, hwin_s5⟩ := slice_from_mut_ok out2 { start := 20#usize } (by dsimp only; scalar_tac)
        have hs5_eq := hwin_s5.val_eq; have hback3 := hwin_s5.back_eq
        have hs5_is_s3 : s5 = s3 := by
          apply Slice.ext
          have h20 : ({ start := 20#usize } : core.ops.range.RangeFrom Usize).start.val = 20 := rfl
          rw [hs5_eq, h20, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hback2]]
          have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
          have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        have hseal5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6) := hs5_is_s3 ▸ hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hback3]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨id, ident4, take, issue⟩ :=
          IpLayerId4.take_issue host.ident4 ⟨from_, to_, 1#u8⟩ host.now life (host.icmp.len > 0#usize)
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := id, dont_fragment := false,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨out4, dg, hw4, hwr4⟩ := Ipv4Write.header_written out3 og4 (by omega) (by omega)
        obtain ⟨full, hmeaning, hhead, htotal, hcarry⟩ := IpLayerTop.sent_error_whole (by omega) sent message hquote_ok
          hs2_drop8 hs2_len_eq hw_icmp hseal hout3_drop20 hw4 hwr4.encodes
        let place1 := back0 out4
        have hplace1_len : place1.length = host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hwr4.length_eq.trans hout3_len
          unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hlen_le_pl]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, hplace1_take]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hwr4.length_eq.trans hout3_len
        refine ⟨{ host with icmp := icmp', ident4 }, [f], {
          run := ?_
          kept := rfl
          owes := howes'
          count := hcnt_eq'
          size := hsz_eq'
          outcome := .inr ⟨nh, f, full, rfl, rfl, {
            next_hop := rfl
            length_eq := hf_len
            fits := by omega
            tos := rfl
            carries := hcarry f ⟨hwr4.encodes, hwr4.tos_eq.symm⟩
            unfragmented := ⟨(congrArg (·.fragmentOffset.toNat) hhead).trans hwr4.offset_zero,
              (congrArg (·.mf) hhead).trans hwr4.mf_clear⟩
            dont_fragment := (congrArg (·.df) hhead).trans hwr4.df_eq
            tos_zero := (congrArg (·.tos.toNat) hhead).trans hwr4.tos_eq
            ttl_eq := (congrArg (·.ttl.toNat) hhead).trans hwr4.ttl_eq
            protocol_icmp := (congrArg (·.protocol.toNat) hhead).trans hwr4.protocol_eq
            src_eq := (congrArg (·.src) hhead).trans (BitVec.eq_of_toNat_eq hwr4.src_eq)
            dst_eq := (congrArg (·.dst) hhead).trans (BitVec.eq_of_toNat_eq hwr4.dst_eq)
            payload_encodes := hmeaning
            ihl_eq := (congrArg (·.ihl.toNat) hhead).trans hwr4.ihl_eq
            total_length_eq := htotal },
            life, id, by omega, (congrArg (·.identification.toNat) hhead).trans hwr4.identification_eq, issue⟩ }⟩
        unfold v4.send; dsimp only
        refine step_bind hstep_len ?_
        refine step_bind hadd_len ?_
        refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
        refine step_bind (by rw [next, hhop]) ?_
        refine step_bind lifetime ?_
        refine step_bind hslot ?_
        refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
        refine step_bind hidx0 ?_
        refine step_bind hidx1 ?_
        refine step_bind hcopy ?_
        refine step_bind (by rw [hhdr4]; exact hidx2) ?_
        refine step_bind hw_icmp ?_
        refine step_bind (a := (true, s3)) (by
          change (do let b1 ← (match (8#usize).val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
          exact bind_ok true _) ?_
        refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
        refine step_bind (by rw [hhdr4]; exact hidx3) ?_
        refine step_bind hseal5 ?_
        refine step_bind (by unfold v4.ICMP; exact take) ?_
        refine step_bind (by rw [cfg]; unfold v4.ICMP; exact hw4) ?_
        refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
        exact step_bind hpush rfl

/-- A frame `v4.send` owes has the length of its message, fits the MTU and asks for no service. -/
theorem Sent4.frame {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed owe : List StackBoundary.Frame} {from_ to_ : U32}
    {msg : fictionet_proto_ip.icmp.Message} {meaning : Icmp4Message} {whole data : Slice U8} {hop : Option U32}
    (sent : Sent4 mem c host owed from_ to_ msg meaning whole data hop h' owe) :
    owe.length ≤ 1 ∧ ∀ f ∈ owe, f.bytes.length = 28 + data.length ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
      (byteAt f.bytes 0 / 16 = 4 → OwedHeader4 f.bytes) := by
  rcases sent.outcome with ⟨rfl, _⟩ | ⟨_, f, _, rfl, _, frame, _⟩
  · simp
  · simpa using ⟨frame.length_eq, frame.fits, frame.tos, fun _ => frame.header4⟩

/-- `v4.send` keeps the counters, or draws the Identification of the message it queues. -/
theorem Sent4.ids {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed owe : List StackBoundary.Frame} {from_ to_ : U32}
    {msg : fictionet_proto_ip.icmp.Message} {meaning : Icmp4Message} {whole data : Slice U8} {hop : Option U32}
    (sent : Sent4 mem c host owed from_ to_ msg meaning whole data hop h' owe) (owes : Owes mem host.icmp owed)
    (keyed : host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key) (early : host.now.val < U64.max) :
    IpLayerId4.IdsOwe c owed (IpLayerId4.hostIds host) owe (IpLayerId4.hostIds h') := by
  have clock : h'.now = host.now := by rw [sent.kept]
  refine ⟨congrArg UScalar.val clock |>.ge, ?_⟩
  rcases sent.outcome with ⟨rfl, same, _⟩ | ⟨_, f, out, rfl, _, frame, life, id, alive, read, issue⟩
  · have idle := IpLayerId4.hostIds_idle same (congrArg UScalar.val clock).ge
    exact ⟨idle.left, .inl ⟨idle.counters, fun _ m => absurd m List.not_mem_nil⟩⟩
  · obtain ⟨d, is, nonAtomic, _, _, same, key⟩ := frame.datagram
    refine ⟨issue.left, .inr ⟨(congrArg UScalar.val clock).trans_lt early, f, d, rfl, is, ?_⟩⟩
    simpa only [IpLayerId4.hostIds, clock] using issue.drawn keyed key (by rw [same]; exact read) alive nonAtomic
      (IpLayerId4.waiting_told owes)

/-- The key of the counters stays. -/
theorem Sent4.key {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed owe : List StackBoundary.Frame} {from_ to_ : U32}
    {msg : fictionet_proto_ip.icmp.Message} {meaning : Icmp4Message} {whole data : Slice U8} {hop : Option U32}
    (sent : Sent4 mem c host owed from_ to_ msg meaning whole data hop h' owe) :
    h'.ident4.key = host.ident4.key := by
  rcases sent.outcome with ⟨_, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, issue⟩
  · rw [same]
  · exact issue.key

/-- `v4.send` puts at most one message in the queue. -/
theorem Sent4.len_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed owe : List StackBoundary.Frame} {from_ to_ : U32}
    {msg : fictionet_proto_ip.icmp.Message} {meaning : Icmp4Message} {whole data : Slice U8} {hop : Option U32}
    (sent : Sent4 mem c host owed from_ to_ msg meaning whole data hop h' owe) (owes : Owes mem host.icmp owed) :
    h'.icmp.len.val ≤ host.icmp.len.val + 1 := by
  have before := owes.frames_len
  have after := sent.owes.frames_len
  have few := sent.frame.1
  rw [List.length_append] at after
  omega

/-- With static routes, the host may owe more ICMP messages that fit its link, and draw their Identifications. -/
theorem RoutedInv.owing4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ident4 : id4.Identifications} {owe : List StackBoundary.Frame}
    (owes : Owes mem icmp (q.owed ++ owe)) (count : icmp.count = s.host.icmp.count) (size : icmp.size = s.host.icmp.size)
    (key : ident4.key = s.host.ident4.key)
    (wire : ∀ f ∈ owe, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ (byteAt f.bytes 0 / 16 = 4 → OwedHeader4 f.bytes)) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp, ident4 } } { q with owed := q.owed ++ owe } := by
  simpa [withOwed] using inv.owing (o := (s.host.limit, s.host.limit4, icmp, ident4)) (more := []) inv.limitLeNow owes count
    size key (by simpa using inv.limit) inv.limit4 wire

/-- `v4.send` keeps the invariant of a host with static routes. -/
theorem Sent4.routed_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owe : List StackBoundary.Frame} {from_ to_ : U32} {msg : fictionet_proto_ip.icmp.Message}
    {meaning : Icmp4Message} {whole data : Slice U8} {hop : Option U32}
    (sent : Sent4 mem c s.host q.owed from_ to_ msg meaning whole data hop h' owe)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } := by
  rw [sent.kept]
  exact inv.owing4 sent.owes sent.count sent.size sent.key fun f member => (sent.frame.2 f member).2

end IpLayerTop
