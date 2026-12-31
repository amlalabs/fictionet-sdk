import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Lemmas.Id4.Sends
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.SpecFields.Write4
import IpLayer.Lemmas.WireMut
import IpLayer.Top.Error4.Message
import IpLayer.Top.Routed.Frame

/-! # What `v4::send` sends, given the next hop

`v4_reply_to_hop`: `v4.reply_to` queues one ICMPv4 message to the next hop it is given, whole or to leave in fragments when it
is longer than its path. It queues nothing when the queue is full, or the message is longer than a place of the queue.
`v4_send_hop`: `v4.send` does so with the next hop `hop` of the host, and queues nothing when there is none. They read no
invariant, so they serve a host with static routes and one without. The message draws an Identification (`Sent4.ids`).
`Sent4.routed_inv` is the invariant after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by rw [hx, bind_ok, hf]

/-- The octets of `f` are the message `meaning` that `v4.send` writes, to the next hop `nh`: they carry the datagram
`out` with the whole quote `whole`, cut to `data` when the MTU is too small. -/
structure SentFrame4 (c : Config) (from_ to_ : U32) (meaning : Icmp4Message) (whole data : Slice U8) (nh : U32)
    (f : StackBoundary.Frame) (out : Ipv4Datagram) : Prop where
  next_hop : f.nextHop = natBytes 4 nh.val
  length_eq : f.bytes.length = 28 + data.length
  tos : f.tos = 0
  carries : CarriesCut c.mtu.val whole out f
  uncut : data = whole → Carries4 out f
  unfragmented : Ipv4Whole out
  dont_fragment : out.header.df = false
  tos_zero : out.header.tos.toNat = 0
  ttl_eq : out.header.ttl.toNat = c.hop_limit.val
  protocol_icmp : out.header.protocol.toNat = 1
  src_eq : out.header.src = from_.bv
  dst_eq : out.header.dst = to_.bv
  payload_encodes : Icmp4Encodes meaning out.payload
  own : OwnMessage4 out.payload
  ihl_eq : out.header.ihl.toNat = 5
  total_length_eq : out.header.totalLength.toNat = 28 + whole.length

/-- The way of a message from `from_` to `to_` that asks for no service. -/
abbrev wayBack4 (from_ to_ : U32) : PathKey := ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩

/-- The octets are a datagram from `from_` to `to_` with the Identification of `out`. -/
theorem SentFrame4.written {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out) :
    ∃ d, Written4 d f.bytes ∧ HostMessage f.bytes ∧ d.header.identification = out.header.identification ∧
      key4Datagram d = wayBack4 from_ to_ ∧ Ipv4IdKey d = (from_.val, to_.val, 1) := by
  obtain ⟨_, d, carries, same⟩ := sent.carries
  have header : d.header.ihl = out.header.ihl ∧ d.header.df = out.header.df ∧ d.header.mf = out.header.mf ∧
      d.header.fragmentOffset = out.header.fragmentOffset ∧ d.header.identification = out.header.identification ∧
      d.header.src = out.header.src ∧ d.header.dst = out.header.dst ∧ d.header.protocol = out.header.protocol ∧
      d.header.tos = out.header.tos := by
    rcases same with rfl | ⟨_, _, _, header⟩
    · simp
    · rw [header]; simp
  obtain ⟨ihl, df, mf, offset, id, src, dst, protocol, tos⟩ := header
  have version : byteAt f.bytes 0 / 16 = 4 := by
    by_contra wrong
    exact carries.1.1 .badVersion ⟨by have := sent.length_eq; omega, wrong⟩
  have written : Written4 d f.bytes := {
    encodes := carries.1
    first := first_octet carries.1.fields.meaning version (by rw [ihl]; exact sent.ihl_eq)
    df := df.trans sent.dont_fragment
    whole := ⟨by rw [offset]; exact sent.unfragmented.1, mf.trans sent.unfragmented.2⟩
    tos := tos.trans (BitVec.eq_of_toNat_eq sent.tos_zero) }
  have long : 8 ≤ d.payload.length := by
    have total := carries.1.fields.length_eq
    have length := sent.length_eq
    rw [(meaning4_reads carries.1.fields.meaning).2.2.2.2.2]
    simp only [payload4, slice, List.length_take, List.length_drop, v4Ihl, written.first]
    omega
  have own : OwnMessage4 d.payload := by
    rcases same with rfl | ⟨_, _, payload, _⟩
    · exact sent.own
    · rw [payload] at long ⊢
      refine sent.own.cut ?_
      simp only [withChecksum, overwrite, natBytes, List.length_append, List.length_take, List.length_drop, List.length_map,
        List.length_range, List.length_cons, List.length_nil] at long ⊢
      omega
  refine ⟨d, written, .icmp4 written (by rw [protocol]; exact sent.protocol_icmp) (by omega) own, id, ?_, ?_⟩
  · unfold key4Datagram
    rw [src, dst, tos, sent.src_eq, sent.dst_eq, sent.tos_zero]; rfl
  · simp only [Ipv4IdKey, src, dst, protocol, sent.src_eq, sent.dst_eq, sent.protocol_icmp]
    rfl

/-- The message `m` that `v4.send` owes, over a path that carries `most` octets after the header. It goes whole when it
fits, else in fragments of whole blocks of eight octets. -/
structure SentMessage4 (c : Config) (from_ to_ : U32) (meaning : Icmp4Message) (whole data : Slice U8) (most : Nat)
    (nh : U32) (m : OwedMessage) (out : Ipv4Datagram) : Prop where
  frame : SentFrame4 c from_ to_ meaning whole data nh m.toFrame out
  start : m.gone = 0
  piece : m.piece = if most < 8 + data.length then most / 8 * 8 else 0
  least : most < 8 + data.length → 48 ≤ most
  numbered : m.identification < 2 ^ 32

section Message

variable {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8} {most : Nat}
    {m : OwedMessage}
  {out : Ipv4Datagram}

theorem SentMessage4.four (sent : SentMessage4 c from_ to_ meaning whole data most nh m out) : m.nextHop.length =
    4 := by
  rw [show m.nextHop = _ from sent.frame.next_hop]; exact length_natBytes 4 _

theorem SentMessage4.sound (sent : SentMessage4 c from_ to_ meaning whole data most nh m out) : m.Sound := by
  obtain ⟨d, written, own, _⟩ := sent.frame.written
  have length : m.bytes.length = 28 + data.length := sent.frame.length_eq
  have piece := sent.piece
  have least := sent.least
  exact written.sound sent.four sent.start (by rw [piece]; split <;> omega) (by rw [piece]; split <;> omega)
    (by split at piece <;> omega) sent.numbered sent.frame.tos own

/-- Every frame goes from `from_` to `to_` by the next hop, and fits its path. -/
theorem SentMessage4.part (sent : SentMessage4 c from_ to_ meaning whole data most nh m out) :
    ∀ f ∈ m.frames, Part4 (wayBack4 from_ to_) (natBytes 4 nh.val) most f := by
  obtain ⟨d, written, _, _, key, _⟩ := sent.frame.written
  have length : m.bytes.length = 28 + data.length := sent.frame.length_eq
  have piece := sent.piece
  have least := sent.least
  rw [← key, ← show m.nextHop = _ from sent.frame.next_hop]
  exact written.part sent.sound sent.four sent.start sent.frame.tos (by split at piece <;> omega)
    (by split at piece <;> omega) (by split at piece <;> omega)

/-- The message carries the datagram with all of its data as the rules ask. -/
theorem SentMessage4.carries (sent : SentMessage4 c from_ to_ meaning whole whole most nh m out) (least : 48 ≤ most) :
    Carries4Reply (20 + most) out m.frames := by
  obtain ⟨d, written, _⟩ := sent.frame.written
  have length : m.bytes.length = 28 + whole.length := sent.frame.length_eq
  have piece := sent.piece
  cases Option.some.inj (written.encodes.fields.meaning.symm.trans (sent.frame.uncut rfl).1.fields.meaning)
  exact written.carries sent.sound sent.four sent.start sent.frame.tos (by omega) (by split at piece <;> omega)
    (by split at piece <;> omega) (by split at piece <;> omega)

end Message

/-- The datagram `out` from `from_` to `to_` drew its Identification from the counters of `host`, which left those of `h'`;
the counter could not begin anew while other messages waited. -/
def Drew (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (from_ to_ : U32) (out : Ipv4Datagram) : Prop :=
  ∃ (life : U64) (id : U16), 0 < life.val ∧ out.header.identification.toNat = id.val ∧
    IpLayerId4.Issue host.ident4 h'.ident4 ⟨from_, to_, 1#u8⟩ host.now life (host.icmp.len > 0#usize) id

/-- What `v4.send` leaves when the next hop is `hop` and the path carries `path` octets after the header: the host `h'` and
the frames `owe` it owes for the message. -/
structure Sent4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owed : List StackBoundary.Frame) (from_ to_ : U32)
    (meaning : Icmp4Message) (whole data : Slice U8) (path : Nat)
    (hop : Option U32) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : List StackBoundary.Frame) : Prop where
  kept : h' = { host with icmp := h'.icmp, ident4 := h'.ident4 }
  owes : Owes mem h'.icmp (owed ++ owe)
  count : h'.icmp.count = host.icmp.count
  most : h'.icmp.most = host.icmp.most
  size : h'.icmp.size = host.icmp.size
  within : 20 + path ≤ c.mtu.val
  outcome :
    (owe = [] ∧ h'.ident4 = host.ident4 ∧
      (hop = none ∨ host.icmp.len.val = host.icmp.count.val ∨ host.icmp.size.val < 28 + data.length)) ∨
    ∃ nh m out, owe = m.frames ∧ hop = some nh ∧ SentMessage4 c from_ to_ meaning whole data path nh m out ∧
      Drew host h' from_ to_ out

/-- `v4.reply_to` for the next hop `nh`, of an Echo Reply, a Destination Unreachable and a Time Exceeded. -/
theorem v4_reply_to_hop {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem) {c : Config}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (cfg : host.config = c)
    (hmtu_lo : 28 ≤ c.mtu.val) {owed : List StackBoundary.Frame}
    (owes : Owes mem host.icmp owed)
    (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) {whole data : Slice U8}
    (sent : QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : Says4 msg whole meaning) (quotable : Quotes4 msg whole)
    (short : 28 + data.length ≤ 65535) {most : U32} (path : Host.payload_max4 mem host to_ = ok most)
    (least : most.val < 8 + data.length → 48 ≤ most.val) (within : 20 + most.val ≤ c.mtu.val) (nh : U32) :
    ∃ h' owe, v4.reply_to mem host (from_, to_) (.V4 (core.num.U32.to_be_bytes nh)) msg data = ok h' ∧
      Sent4 mem c host owed from_ to_ meaning whole data most.val (some nh) h' owe := by
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (show 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ by step as ⟨x, hx⟩; exact hx)
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  obtain ⟨pay, hpay, hpay_val⟩ := ok_of_spec
    (show 8#usize + Slice.len data ⦃ x => x.val = 8 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  have hpath_val : (UScalar.cast .Usize most : Usize).val = most.val := U32.cast_Usize_val_eq most
  obtain ⟨piece, hpiece, hpiece_val⟩ : ∃ piece : Usize,
      (if pay > UScalar.cast .Usize most then (do
          let blocks ← (UScalar.cast .Usize most : Usize) / 8#usize
          blocks * 8#usize) else ok 0#usize) = ok piece ∧
        piece.val = if most.val < 8 + data.length then most.val / 8 * 8 else 0 := by
    by_cases long : most.val < 8 + data.length
    · obtain ⟨blocks, hblocks, hblocks_val⟩ := UScalar.div_spec (UScalar.cast .Usize most : Usize) (y := 8#usize)
        (by decide)
      obtain ⟨piece, hpiece, hpiece_val⟩ := ok_of_spec (UScalar.mul_spec (x := blocks) (y := 8#usize) (by
        have : (UScalar.cast .Usize most : Usize).val / (8#usize : Usize).val * 8 ≤ (UScalar.cast .Usize most : Usize).val :=
          Nat.div_mul_le_self _ _
        rw [hblocks_val]; scalar_tac))
      refine ⟨piece, (ite_eq_left (show (UScalar.cast .Usize most : Usize).val < pay.val by omega)).trans
        (by rw [hblocks, bind_ok, hpiece]), ?_⟩
      rw [ite_eq_left long, hpiece_val, hblocks_val, hpath_val]; rfl
    · exact ⟨0#usize, ite_eq_right (show ¬ (UScalar.cast .Usize most : Usize).val < pay.val by omega),
        by rw [ite_eq_right long]; rfl⟩
  -- What the call does before it asks for a place.
  have begins {r : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)} {f : Usize → Usize → Usize → _}
      (rest : f 28#usize lenU piece = r) :
      (do
        let i ← v4.HEADER + 8#usize
        let length ← i + Slice.len data
        let i2 ← Host.payload_max4 mem host to_
        let path ← lift (UScalar.cast .Usize i2)
        let i4 ← 8#usize + Slice.len data
        let piece ← if i4 > path then (do let i5 ← path / 8#usize; i5 * 8#usize) else ok 0#usize
        f i length piece) = r :=
    step_bind hstep_len (step_bind hadd_len (step_bind path (step_bind rfl (step_bind hpay (step_bind hpiece
      rest)))))
  obtain ⟨life, lifetime, alive⟩ := identification_lifetime_spec mem host
  by_cases hfull : host.icmp.len.val = host.icmp.count.val
  · obtain ⟨back, hslot, hback_eq⟩ := slot_full mem host.icmp owed owes half hfull
    exact ⟨{ host with icmp := back none }, [], by
        unfold v4.reply_to; dsimp only
        exact begins (step_bind lifetime (step_bind hslot rfl)), {
      kept := rfl
      owes := by simpa [hback_eq] using owes
      count := by simp [hback_eq]
      most := by simp [hback_eq]
      size := by simp [hback_eq]
      within
      outcome := .inl ⟨rfl, rfl, .inr (.inl hfull)⟩ }⟩
  · have hlt_c : host.icmp.len.val < host.icmp.count.val := by have := owes.len_le; omega
    obtain ⟨place, back, hslotPost⟩ := slot_push mem laws host.icmp owed owes half hlt_c
    have hslot := hslotPost.run; have hplen := hslotPost.slot_length; have hback_all := hslotPost.write_back
    have hplace_len : (Slice.len place).val = host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
    by_cases hbig : host.icmp.size.val < 28 + data.length
    · have same := hback_all place hplen
      exact ⟨{ host with icmp := back (some place) }, [], by
          unfold v4.reply_to; dsimp only
          exact begins (step_bind lifetime (step_bind hslot
            (ite_eq_left (show (Slice.len place).val < lenU.val by omega)))), {
        kept := rfl
        owes := by simpa using same.owes
        count := same.count_eq
        most := same.most_eq
        size := same.size_eq
        within
        outcome := .inl ⟨rfl, rfl, .inr (.inr hbig)⟩ }⟩
    · have hfit_sz : 28 + data.length ≤ host.icmp.size.val := Nat.le_of_not_lt hbig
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
      obtain ⟨full, hmeaning, hhead, htotal, hcarry⟩ := IpLayerTop.sent_error_whole (by omega) sent message quotable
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
      let hopU : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes nh)
      let m : OwedMessage := written place1 lenU hopU piece 0#u32
      have hm : m.toFrame = ⟨natBytes 4 nh.val, wire out4.val, 0⟩ := by
        simp [m, written, hopU, addrOf, u32_to_be_bytes_wire, hplace1_take]
      obtain ⟨hcarry, huncut⟩ := hcarry ⟨natBytes 4 nh.val, wire out4.val, 0⟩ ⟨hwr4.encodes, hwr4.tos_eq.symm⟩
      have message : SentMessage4 c from_ to_ meaning whole data most.val nh m full := {
        frame := by
          rw [hm]
          exact {
            next_hop := rfl
            length_eq := (wire_length _).trans (hwr4.length_eq.trans hout3_len)
            tos := rfl
            carries := hcarry
            uncut := huncut
            unfragmented := ⟨(congrArg (·.fragmentOffset.toNat) hhead).trans hwr4.offset_zero,
              (congrArg (·.mf) hhead).trans hwr4.mf_clear⟩
            dont_fragment := (congrArg (·.df) hhead).trans hwr4.df_eq
            tos_zero := (congrArg (·.tos.toNat) hhead).trans hwr4.tos_eq
            ttl_eq := (congrArg (·.ttl.toNat) hhead).trans hwr4.ttl_eq
            protocol_icmp := (congrArg (·.protocol.toNat) hhead).trans hwr4.protocol_eq
            src_eq := (congrArg (·.src) hhead).trans (BitVec.eq_of_toNat_eq hwr4.src_eq)
            dst_eq := (congrArg (·.dst) hhead).trans (BitVec.eq_of_toNat_eq hwr4.dst_eq)
            payload_encodes := hmeaning
            own := message.own hmeaning.2.1
            ihl_eq := (congrArg (·.ihl.toNat) hhead).trans hwr4.ihl_eq
            total_length_eq := htotal }
        start := rfl
        piece := hpiece_val
        least
        numbered := (by norm_num : 0 < 2 ^ 32) }
      obtain ⟨icmp', hpushed⟩ := (hback_all place1 hplace1_len).push_fragmented lenU hopU piece 0#u32
        (by simpa [hlenU_val] using hfit_sz) message.sound
      refine ⟨{ host with icmp := icmp', ident4 }, m.frames, ?_, {
        kept := rfl
        owes := hpushed.owes
        count := hpushed.count_eq
        most := hpushed.most_eq
        size := hpushed.size_eq
        within
        outcome := .inr ⟨nh, m, full, rfl, rfl, message,
          life, id, by omega, (congrArg (·.identification.toNat) hhead).trans hwr4.identification_eq, issue⟩ }⟩
      unfold v4.reply_to; dsimp only
      refine begins ?_
      refine step_bind lifetime ?_
      refine step_bind hslot ?_
      refine Eq.trans (ite_eq_right (show ¬ (Slice.len place).val < lenU.val by omega)) ?_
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
      exact step_bind hpushed.run rfl

/-- `v4.send` for an Echo Reply, a Destination Unreachable and a Time Exceeded. -/
theorem v4_send_hop {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem) {c : Config}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (cfg : host.config = c)
    (hmtu_lo : 28 ≤ c.mtu.val) {owed : List StackBoundary.Frame}
    (owes : Owes mem host.icmp owed)
    (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) {whole data : Slice U8}
    (sent : QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : Says4 msg whole meaning) (quotable : Quotes4 msg whole)
    (short : 28 + data.length ≤ 65535) {most : U32} (path : Host.payload_max4 mem host to_ = ok most)
    (least : most.val < 8 + data.length → 48 ≤ most.val) (within : 20 + most.val ≤ c.mtu.val) {hop : Option U32}
    (next : Host.next_hop4_for mem host from_ to_ 0#u8 =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway))) :
    ∃ h' owe, v4.send mem host (from_, to_) msg data = ok h' ∧
      Sent4 mem c host owed from_ to_ meaning whole data most.val hop h' owe := by
  unfold v4.send
  rw [Std.uncurry_apply_pair, next, bind_ok]
  cases hop with
  | none =>
    exact ⟨host, [], rfl, {
      kept := rfl
      owes := by simpa using owes
      count := rfl
      most := rfl
      size := rfl
      within
      outcome := .inl ⟨rfl, rfl, .inl rfl⟩ }⟩
  | some nh =>
    exact v4_reply_to_hop laws cfg hmtu_lo owes half from_ to_ msg sent meaning message quotable short path least within nh

section Sent

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
  {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed owe : List StackBoundary.Frame} {from_ to_ : U32}
  {meaning : Icmp4Message} {whole data : Slice U8} {most : Nat}
  {hop : Option U32}

/-- Every frame `v4.send` owes goes from `from_` to `to_` by the next hop, and fits its path. -/
theorem Sent4.part (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe) :
    ∀ f ∈ owe, ∃ nh, hop = some nh ∧ Part4 (wayBack4 from_ to_) (natBytes 4 nh.val) most f := by
  intro f there
  rcases sent.outcome with ⟨rfl, _⟩ | ⟨nh, _, _, rfl, found, message, _⟩
  · exact absurd there List.not_mem_nil
  · exact ⟨nh, found, message.part f there⟩

/-- A message that fits its path and a place of the queue goes whole. -/
theorem Sent4.one (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe)
    (fits : 8 + data.length ≤ most) (room : 28 + data.length ≤ host.icmp.size.val) :
    (owe = [] ∧ (hop = none ∨ host.icmp.len.val = host.icmp.count.val)) ∨
      ∃ nh f out, owe = [f] ∧ hop = some nh ∧ SentFrame4 c from_ to_ meaning whole data nh f out := by
  rcases sent.outcome with ⟨none_, _, lost | full | big⟩ | ⟨nh, m, out, rfl, found, message, _⟩
  · exact .inl ⟨none_, .inl lost⟩
  · exact .inl ⟨none_, .inr full⟩
  · omega
  · exact .inr ⟨nh, _, out, OwedMessage.frames_whole (message.piece.trans (ite_eq_right (by omega))), found,
      message.frame⟩

/-- `v4.send` keeps the counters, or draws the Identification of the message it queues. -/
theorem Sent4.ids (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe)
    (owes : Owes mem host.icmp owed) (keyed : host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key)
    (early : host.now.val < U64.max) :
    IpLayerId4.IdsOwe c owed (IpLayerId4.hostIds host) owe (IpLayerId4.hostIds h') := by
  have clock : h'.now = host.now := by rw [sent.kept]
  refine ⟨congrArg UScalar.val clock |>.ge, ?_⟩
  rcases sent.outcome with ⟨rfl, same, _⟩ | ⟨_, m, out, rfl, _, message, life, id, alive, read, issue⟩
  · have idle := IpLayerId4.hostIds_idle same (congrArg UScalar.val clock).ge
    exact ⟨idle.left, .inl ⟨idle.counters, fun _ m => absurd m List.not_mem_nil⟩⟩
  · obtain ⟨_, written, _, sameId, _, key⟩ := message.frame.written
    obtain ⟨f, more, d, frames, is, nonAtomic, sameId', key', others⟩ :=
      written.drawn message.sound message.four message.start
    refine ⟨issue.left, .inr ⟨(congrArg UScalar.val clock).trans_lt early, f, more, d, frames, is,
      (fun g there e is => by rw [others g there] at is; cases is), ?_⟩⟩
    simpa only [IpLayerId4.hostIds, clock] using issue.drawn keyed (key'.trans key)
        (by rw [sameId', sameId]; exact read)
      alive nonAtomic (IpLayerId4.waiting_told owes)

/-- The key of the counters stays. -/
theorem Sent4.key (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe) :
    h'.ident4.key = host.ident4.key := by
  rcases sent.outcome with ⟨_, same, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, issue⟩
  · rw [same]
  · exact issue.key

/-- `v4.send` puts at most one message in the queue. -/
theorem Sent4.len_le (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe)
    (owes : Owes mem host.icmp owed) : h'.icmp.len.val ≤ host.icmp.len.val + 1 := by
  have before := owes.messages
  have after := sent.owes.messages
  rw [List.filter_append, List.length_append] at after
  rcases sent.outcome with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _, message, _⟩
  · simp at after; omega
  · rw [message.sound.ends] at after; omega

/-- `v4.send` owes at most one message. -/
theorem Sent4.ends_le (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe) :
    (owe.filter endsMessage).length ≤ 1 := by
  rcases sent.outcome with ⟨rfl, _⟩ | ⟨_, _, _, rfl, _, message, _⟩
  · exact Nat.zero_le _
  · exact message.sound.ends.le

/-- What `v4.send` owes found a free place in the queue. -/
theorem Sent4.room (sent : Sent4 mem c host owed from_ to_ meaning whole data most hop h' owe)
    (owes : Owes mem host.icmp owed) (some_ : owe ≠ []) : host.icmp.len.val < host.icmp.count.val := by
  have before := owes.messages
  have after := sent.owes.messages
  have within := sent.owes.len_le
  have count := congrArg UScalar.val sent.count
  rw [List.filter_append, List.length_append] at after
  rcases sent.outcome with ⟨none_, _⟩ | ⟨_, _, _, rfl, _, message, _⟩
  · exact absurd none_ some_
  · rw [message.sound.ends] at after; omega

end Sent

/-- With static routes, the host may owe more ICMP messages that fit its link, and draw their Identifications. -/
theorem RoutedInv.owing4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ident4 : id4.Identifications} {owe : List StackBoundary.Frame}
    (owes : Owes mem icmp (q.owed ++ owe)) (count : icmp.count = s.host.icmp.count)
    (most : icmp.most = s.host.icmp.most) (size : icmp.size = s.host.icmp.size)
    (key : ident4.key = s.host.ident4.key)
    (wire : ∀ f ∈ owe, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ OwedHeader f.bytes)
    (places : State.taken { q with owed := q.owed ++ owe } ≤ q.slots) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp, ident4 } }
        { q with owed := q.owed ++ owe } := by
  simpa [withOwed] using inv.owing (o := (s.host.limit, s.host.limit4, icmp, ident4, s.host.ident6)) (more := [])
    inv.limitLeNow owes count most size key (by simpa using inv.limit) inv.limit4 inv.counts6 wire places

/-- `v4.send` keeps the invariant of a host with static routes. -/
theorem Sent4.routed_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {owe : List StackBoundary.Frame} {from_ to_ : U32}
    {meaning : Icmp4Message} {whole data : Slice U8} {most : Nat} {hop : Option U32}
    (sent : Sent4 mem c s.host q.owed from_ to_ meaning whole data most hop h' owe)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (room : owe = [] ∨ q.messages < q.ring) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } := by
  rw [sent.kept]
  exact inv.owing4 sent.owes sent.count sent.most sent.size sent.key (fun f member => by
    obtain ⟨_, _, part⟩ := sent.part f member
    exact ⟨part.length.trans sent.within, part.tos, part.header⟩)
    ((taken_sent sent.ends_le room).trans inv.waits)

end IpLayerTop
