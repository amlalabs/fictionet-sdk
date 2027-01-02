import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Queue.LimitTake
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.Send.V6ReportParts
import IpLayer.Top.Routed.FirstHop6

/-! # `v6.report` once the source of the message is chosen -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The ICMPv6 errors that the host sends. -/
def IsError6 (error : fictionet_proto_ip.icmp.Message) : Prop :=
  (∃ code : U8, code.val ≤ 6 ∧ error = .V6DestinationUnreachable code) ∨
  (∃ code : U8, code.val ≤ 1 ∧ error = .V6TimeExceeded code) ∨
  (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ error = .V6ParameterProblem code ptr)

/-- `v6.report` once the message goes from the address `from_` held. -/
theorem report_from6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : s.host.now = now) (inv0 inv1 inv2 : Slice U8) (source destination : U128)
    (hsrc_nz : source ≠ 0#u128) (hsrc_nl : source ≠ 1#u128) (hsrc_nm : multicast6 (natBytes 16 source.val) = false)
    (rep : v6.Report6) (place : rep.timeout = true → s.host.icmp.len.val < s.host.icmp.count.val) (hrep_msg : IsError6 rep.error)
    (from_ : U128) (held : ∃ e ∈ e6.held, e.address = from_)
    (hfrom_uni : (nodeAddresses (hostOf c e4 e6 g4 g6)).unicastDst destination.bv → from_ = destination) :
    ∃ h' ring left drops, reportFrom6 mem s.host now inv0 inv1 inv2 rep source from_ = ok h' ∧
      ((∃ owe, ReportLeft6 mem (hostOf c e4 e6 g4 g6) s.host q now now.val rep.timeout h' owe ring left drops ∧
        Told6From mem (hostOf c e4 e6 g4 g6) e6 (router6 c r6 source now) q.errors6 now rep (wire (inv0.val ++ inv1.val ++ inv2.val))
          source destination s.host h' ring owe) ∨
      (hop6Of (router6 c r6 source now) e6 source ≠ none ∧ ∃ no, MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now now.val
        rep.timeout (48 + min (inv0.length + inv1.length + inv2.length) 1232) h' no ring left drops)) := by
  obtain ⟨ef, hef_mem, hef_eq⟩ := held
  have he6_ne : e6.held ≠ [] := fun hnil => by rw [hnil] at hef_mem; cases hef_mem
  have hnh6 := inv.next_hop6 source
  rw [clock] at hnh6
  cases hcase : hop6Of (router6 c r6 source now) e6 source with
  | none =>
    rw [hcase, Option.map_none] at hnh6
    exact ⟨s.host, _, q, [], v6_step_bind hnh6 rfl, .inl ⟨none, .unneeded inv,
      .inr (.inl ⟨hcase, rfl, from_, ⟨ef, hef_mem, hef_eq⟩, hfrom_uni⟩)⟩⟩
  | some nh =>
    have hsend6 := hnh6
    rw [hcase, Option.map_some] at hnh6
    have hmtu6 := inv.cfgOk.mtu6 he6_ne
    obtain ⟨first, second, third, length, quoted, cuts⟩ := quoted6_reads inv0 inv1 inv2
    have hsum_1232 := quoted.short
    have octets := quoted.octets
    obtain ⟨ring, left, drops, room, placed⟩ := report_room6 inv clock hmtu6 place (len := length) (by omega)
    have ran {r} (told : reportTold6 mem now rep.timeout length (reportSent6 mem now rep.error source from_ first second third) s.host = r) :
        reportFrom6 mem s.host now inv0 inv1 inv2 rep source from_ = r :=
      v6_step_bind hnh6 ((v6_if_f (by simp)).trans ((cuts _).trans told))
    obtain ⟨plain, full, refused, run⟩ | @⟨_, ring', no, free, asked, run⟩ := placed
    · exact ⟨_, ring, left, drops, ran (run _), .inl ⟨none, { room with
        core := hostSameCore_refl _, last := le_max_left _ _
        owes := by simpa using (room.prefix_.routed_inv inv).owed
        room := fun _ => .inl rfl, limit := by simpa using inv.limit },
        .inr (.inr (.inl ⟨plain, full, rfl, refused⟩))⟩⟩
    cases asked with
    | @refused _ no same owes lost =>
      refine ⟨_, ring, left, drops, ran (run _), .inr ⟨by simp, no, { room with same := rfl, free, asked := ?_ }⟩⟩
      rw [← hsum_1232, ← Nat.add_assoc, ← Nat.add_assoc, ← octets]
      exact .refused same owes lost
    | room same hasRoom =>
      have ran := ran (run _)
      let settled := { s.host with icmp := ring' }
      have core : HostSameCore mem { s.host with icmp := ring } settled := hostSameCore_with_icmp _ ring' same
      obtain ⟨b_lim, lim', htakePost⟩ := limit_take_spec s.host.limit q.errors6 now inv.limit
        (Nat.div_le_div_right (clock ▸ inv.limitLeNow))
      have htake_ok := htakePost.run
      have hlast_le := limit_take_last_le s.host.limit lim' now b_lim htake_ok
      cases b_lim with
      | false =>
        obtain ⟨hlim_p, hnot_rl⟩ := htakePost.allowed_false rfl
        exact ⟨{ settled with limit := lim' }, ring, left, drops, ran.trans (v6_step_bind htake_ok rfl), .inl ⟨none,
          { room with
            core := { core with }, last := hlast_le, owes := by simpa using hasRoom.owes
            room := fun _ => .inl rfl, limit := by simpa using hlim_p },
          .inr (.inr (.inr hnot_rl))⟩⟩
      | true =>
        obtain ⟨hlim_app, hrl_app⟩ := htakePost.allowed_true rfl
        have hcat_eq := quoted.quote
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
        obtain ⟨path, readPath, pathLo⟩ := path6_least inv.pmtu inv.pmax hmtu6 source
        obtain ⟨h', sent, hsend⟩ :=
          v6_send_spec_3 mem c (hop6Of (router6 c r6 source now) e6 source) { settled with limit := lim' } left.owed inv.memLaws
            inv.cfgEq first second third (octets ▸ hasRoom) source from_
            ((next_hop6_reads mem (b := s.host) (by constructor <;> rfl) _).trans hsend6)
            rep.error x (by omega) (((IpLayerPmtu.payload_max6_with_icmp mem s.host ring' source).trans readPath :) :
              Host.payload_max6 mem { settled with limit := lim' } source = ok path) (by omega) hmsg_ok fun _ _ _ => by omega
        obtain ⟨hident, hframes⟩ := hsend.whole (by omega)
        have hcore' := hsend.core
        have hlim_eq' := hsend.limit
        have howes' := hsend.owes
        rw [hframes] at howes'
        have hpost := hsend.outcome
        have hbody_eq := ran.trans (v6_step_bind htake_ok hsend.send_ok)
        cases sent with
        | none => rw [hcase] at hpost; cases hpost.2
        | some m =>
          let f := m.toFrame
          have hsent := hpost.frame
          have hflen1280 : f.bytes.length ≤ 1280 := by rw [hsent.length_eq]; omega
          have hfsrc := hsent.src_eq
          have goes := hsent.goes; have hfdst := goes.destination
          obtain ⟨pk, hsentp⟩ := hsent.packet
          have henc_all := hsentp.encodes; have hpsrc := hsentp.src_eq; have hpdst := hsentp.dst_eq
          have hpexts := hsentp.exts; have hptail := hsentp.tail; have henc_i := hsentp.body_encodes
          obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := inv.cfgOk.addrs6_ok ef hef_mem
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
          exact ⟨h', ring, left, drops, hbody_eq, .inl ⟨some f, { room with
              core := { hcore' with sameQueue := same.trans hcore'.sameQueue, ident6 := hident }
              last := hlim_eq' ▸ hlast_le, owes := howes'
              room := fun plain => .inr (free plain)
              limit := by rw [hlim_eq']; simpa using hlim_app },
            hrl_app, hflen1280, le_trans hflen1280 hmtu6, hcase ▸ goes, hsrc_addr, pk, x, hx_take, fun cfg6 _ => henc_all cfg6,
            hmay_send, hpexts, hptail, by rw [hsrc_bv, hdst_bv]; exact henc_i⟩⟩

end IpLayerV6
