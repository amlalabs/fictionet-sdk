import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Queue.LimitTake
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.Send.V6ReportParts

/-! # `v6.report` once the source of the message is chosen -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- `v6.report` once the message goes from the address `from_` held. -/
theorem report_from6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (gw : U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : IpLayerTop.RoutedConfigOk c e4 e6 g4 g6)
    {t : Nat} (checks : ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) host q now t)
    (howes : Owes mem host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hpath : e6.held ≠ [] → ∀ to_, ∃ path, Host.payload_max6 mem host to_ = ok path ∧ 1240 ≤ path.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (most : host.icmp.most.val ≤ host.icmp.count.val)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (source destination : U128)
    (hnh6 : Host.next_hop6 mem host source =
      ok ((hop6Of gw e6 source).map fun y => .V6 (core.num.U128.to_be_bytes y)))
    (hsrc_nz : source ≠ 0#u128) (hsrc_nl : source ≠ 1#u128) (hsrc_nm : multicast6 (natBytes 16 source.val) = false)
    (rep : v6.Report6) (place : rep.timeout = true → host.icmp.len.val < host.icmp.count.val)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr))
    (from_ : U128) (held : ∃ e ∈ e6.held, e.address = from_)
    (hfrom_uni : (nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst destination.bv → from_ = destination) :
    ∃ h' owe ring left drops, reportFrom6 mem host now inv0 inv1 inv2 rep source from_ = ok h' ∧
      ReportLeft6 mem (hostOf c e4 e6 g4 g6) host q now t rep.timeout h' owe ring left drops ∧
      Told6From mem (hostOf c e4 e6 g4 g6) e6 gw q.errors6 now rep (wire (inv0.val ++ inv1.val ++ inv2.val)) source
        destination host h' ring owe := by
  obtain ⟨ef, hef_mem, hef_eq⟩ := held
  have he6_ne : e6.held ≠ [] := fun hnil => by rw [hnil] at hef_mem; cases hef_mem
  cases hcase : hop6Of gw e6 source with
  | none =>
    rw [hcase, Option.map_none] at hnh6
    exact ⟨host, none, _, q, [], v6_step_bind hnh6 rfl, .unneeded howes hlim,
      .inr (.inl ⟨hcase, rfl, from_, ⟨ef, hef_mem, hef_eq⟩, hfrom_uni⟩)⟩
  | some nh =>
    have hsend6 := hnh6
    rw [hcase, Option.map_some] at hnh6
    obtain ⟨ring, left, drops, placed, room⟩ := report_room6 checks howes place
    have owes := room.owes
    have count := room.count
    have size := room.size
    let settled := { host with icmp := ring }
    have core := hostSameCore_with_icmp host ring count room.most
    have hcap : settled.icmp.count.val + settled.icmp.count.val ≤ Usize.max := by
      change ring.count.val + ring.count.val ≤ Usize.max
      rwa [count]
    have ran := (v6_step_bind hnh6 (room.run fun host =>
      reportPlaced6 mem now inv0 inv1 inv2 rep.error source from_ host) : reportFrom6 mem host now inv0 inv1 inv2 rep source from_ = _)
    cases placed with
    | false =>
      obtain ⟨plain, full, refused⟩ := room.full rfl
      exact ⟨settled, none, ring, left, drops, ran, { room.toReportRoom6 with
        core, last := le_max_left _ _, owes := by simpa using owes, size
        room := fun _ => .inl rfl, limit := by simpa using hlim },
        .inr (.inr (.inl ⟨plain, full, rfl, refused⟩))⟩
    | true =>
      have hasRoom : ring.len.val < ring.count.val := room.free most rfl
      obtain ⟨b_lim, lim', htakePost⟩ := limit_take_spec host.limit q.errors6 now hlim hmono
      have htake_ok := htakePost.run; have hlim_t := htakePost.allowed_true
      have hlim_f := htakePost.allowed_false
      have hlast_le := limit_take_last_le host.limit lim' now b_lim htake_ok
      cases hb : b_lim with
      | false =>
        rw [hb] at htake_ok
        obtain ⟨hlim_p, hnot_rl⟩ := hlim_f hb
        exact ⟨{ settled with limit := lim' }, none, ring, left, drops, ran.trans (v6_step_bind htake_ok rfl),
          { room.toReportRoom6 with
            core := { core with }, last := hlast_le, owes := by simpa using owes, size
            room := fun _ => .inl rfl, limit := by simpa using hlim_p },
          .inr (.inr (.inr hnot_rl))⟩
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
        have hcat_eq : wire (first.val ++ second.val ++ third.val) = (wire (inv0.val ++ inv1.val ++ inv2.val)).take 1232 := by
          rw [← wire_take, take_append3]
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
        obtain ⟨path, readPath, pathLo⟩ := hpath he6_ne source
        have settledPath : Host.payload_max6 mem { settled with limit := lim' } source = ok path := by
          change Host.payload_max6 mem { host with icmp := ring } source = ok path
          rw [IpLayerPmtu.payload_max6_with_icmp, readPath]
        obtain ⟨h', sent, hsend⟩ :=
          v6_send_spec_3 mem c (hop6Of gw e6 source) { settled with limit := lim' } left.owed hml hcfg owes hcap
            source from_ ((next_hop6_reads mem (b := host) (by constructor <;> rfl) _).trans hsend6)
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
        have hbody_eq : reportFrom6 mem host now inv0 inv1 inv2 rep source from_ = ok h' := by
          refine ran.trans (v6_step_bind htake_ok ?_)
          change (if true = true then _ else _) = _
          rw [v6_if_t rfl]
          have hi1 : Array.index_usize (Array.make 3#usize [inv0, inv1, inv2]) 1#usize = ok inv1 := rfl
          have hi2 : Array.index_usize (Array.make 3#usize [inv0, inv1, inv2]) 2#usize = ok inv2 := rfl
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
          have hdst_bv : BitVec.ofNat 128 (v6Dst f.bytes) = source.bv := by
            rw [hfdst]; exact BitVec.eq_of_toNat_eq (by simp)
          have hown_from : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast from_.bv := by
            show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 from_.val) = true
            rw [hostOf_own6]; simp only [List.any_eq_true, beq_iff_eq]
            exact ⟨ef, hef_mem, by rw [hef_eq]⟩
          have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6)) destination.bv
              (BitVec.ofNat 128 (v6Src f.bytes)) := by
            rw [hsrc_bv]
            refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
              fun hu => by rw [hfrom_uni hu],
              fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf]⟩⟩
          have hmay_send : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
            unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc, hpdst]
            have hdst_nm : v6IsMulticast source.val = false := by
              rw [multicast6_natBytes source.val (u128_lt _)] at hsrc_nm; exact hsrc_nm
            refine ⟨Or.inl hown_from,
              (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
              (by intro h; exact hsrc_nz (UScalar.eq_of_val_eq h)),
              (by rintro ⟨hm, _⟩; rw [show source.bv.toNat = source.val from rfl, hdst_nm] at hm; cases hm),
              fun _ => ⟨hf_nl, fun h => hsrc_nl (UScalar.eq_of_val_eq h),
                by rintro ⟨hm, _⟩; rw [show source.bv.toNat = source.val from rfl, hdst_nm] at hm; cases hm⟩⟩
          have hx_take : match rep.error with
              | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire (inv0.val ++ inv1.val ++ inv2.val)).take 1232)
              | .V6TimeExceeded code => x = .timeExceeded code.bv ((wire (inv0.val ++ inv1.val ++ inv2.val)).take 1232)
              | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire (inv0.val ++ inv1.val ++ inv2.val)).take 1232)
              | _ => False := by
            rcases hrep_msg with ⟨code, _, hre⟩ | ⟨code, _, hre⟩ | ⟨code, ptr, _, hre⟩ <;> simp only [hre, x, hcat_eq]
          exact ⟨h', some f, ring, left, drops, hbody_eq, { room.toReportRoom6 with
              core := { hcore' with
                icmp_count := hcnt'.trans count, icmp_most := hsend.icmp_most.trans room.most, ident6 := hident }
              last := hlim_eq' ▸ hlast_le, owes := howes', size := hsz'.trans size
              room := fun plain => .inr (room.room rfl plain)
              limit := by rw [hlim_eq']; simpa using hlim_app },
            hrl_app, hflen1280, le_trans hflen1280 hmtu6, hcase ▸ goes, hsrc_addr, pk, x, hx_take, fun cfg6 _ => henc_all cfg6,
            hmay_send, hpexts, hptail, by rw [hsrc_bv, hdst_bv]; exact henc_i⟩

end IpLayerV6
