import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeRefusedV4Unaddressed
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Step.V4.Refused

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact native transport refusal at low IPv4 MTU, with the packet and
any ICMP reply recorded in the host transition. -/
structure NativeV4RefusedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : IpHostEV4 R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
    (.handBack4 now.val (wire p.val) (castOf cast)
      (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
    { q with owed := q.owed ++ owe }
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

/-- Unconditional native `v4.refused` on `IpNativeEvolvedInv` with arbitrary live static
routes `r4`/`r6`. Because `HandBack4` is independent of next-hop selection, every
refusal step is a plain `.normal (.handBack4 ...)` step with zero route caveats. -/
theorem native_v4_refused_of_lt_576
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (low : c.mtu.val < 576)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h' owe, NativeV4RefusedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h' owe := by
  have cfg576 := hinv.cfgOk.liftConfigOk_576 low
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hnone : ∀ (h' : IpHostEV4 R MB),
      v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h' →
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q →
      h'.limit.last = s.host.limit.last → h'.now = s.host.now →
      ∃ h'' owe, NativeV4RefusedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h'' owe := fun h' hr hi hl hn =>
    ⟨h', [], { run := hr, step := ⟨Or.inl rfl, by simp⟩, inv := by simpa using hi, limit_last := hl, now_kept := hn }⟩
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none => exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]) hinv rfl rfl
  | some h =>
    obtain ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    by_cases hp1 : h.protocol = 1#u8
    · exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]; simp [hicmp_n, hp1]) hinv rfl rfl
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨dslice, hdslice, hdslice_eq, hdslice_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl⟩
      exact ⟨hsl, by simp [Slice.length, hsl, List.slice, show h.total_len.val ≤ p.val.length from by
        have := hwf.fields.total_le_len; rw [hlen] at this; rw [htl]; simpa [Slice.length] using this]⟩)
    have hdslice_w : wire dslice.val = datagram4 (wire p.val) := by
      rw [hdslice_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    let codeU : U8 := match why with | .Protocol => 2#u8 | .Port => 3#u8
    have href_step : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why =
        v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) := by
      unfold v4.refused; rw [hot, bind_ok]; dsimp only
      simp only [hicmp_n, hp1, ↓reduceIte, bind_ok, hdslice]; cases why <;> simp [codeU, bind_ok]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_none_taken (StackEffect.Tx.ipMem R MB) rfl cfg576 s.host rfl hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6
        hinv.groups4Len hinv.groups4Take h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 g4 g6 cfg576 (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ y => y.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    obtain ⟨s28, hs28, hs28v⟩ := ok_of_spec (show h.source >>> 28#i32 ⦃ y => y.val = h.source.val / 2 ^ 28 ⦄ by
      step as ⟨y, hy, _⟩; rw [hy, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 h.source ac cast = ok (mayReport4Bool ac cast s24 s28) := by
      unfold v4.may_report4 mayReport4Bool; cases ac <;> cases cast <;> simp [hs24, hs28, bind_ok]
    by_cases hmay : mayReport4Bool ac cast s24 s28 = false
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay]; rfl) hinv rfl rfl
    have hmay_t : mayReport4Bool ac cast s24 s28 = true := Bool.eq_true_of_not_eq_false hmay
    obtain ⟨hac_ours, hcast_nb, hs24_nz, hs28_n15⟩ := mayReport4Bool_elim ac cast s24 s28 hmay_t
    have hs_nz24 : h.source.val / 2 ^ 24 ≠ 0 := by rw [← hs24v]; exact fun e => hs24_nz (UScalar.eq_of_val_eq e)
    obtain ⟨addressed576, hloc_d, _⟩ := haddr_iff.2.1.mp hac_ours
    have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf cast) :=
      (hostOf_with_mtu_addressed4 c 576#usize e4 e6 g4 g6 (wire p.val) (castOf cast)).mp addressed576
    by_cases hfo_nz : h.fragment_offset != 0#u16
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]; simp only [↓reduceIte, hfo_nz]) hinv rfl rfl
    have hfo_w : v4FragmentOffset (wire p.val) = 0 := by
      have : h.fragment_offset.val = 0 := by simpa [bne] using hfo_nz
      rw [← hfo, this]
    obtain ⟨allowed, lim4', hlim4_ok, htok4'⟩ := limit_take_ok s.host.limit4 now hinv.limit4
    let host1 := { s.host with limit4 := lim4' }
    have hinv1 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } q :=
      { hinv with pmax := hinv.pmax.frame rfl rfl rfl
                  routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
                  limit4 := htok4' }
    have hhl60 : h.header_len.val ≤ 60 := by
      rw [hhl]; unfold v4HeaderLen; have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
      omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ y => y.val = h.header_len.val + 8 ⦄ by
      step as ⟨y, hy⟩; exact hy)
    let qlen : Usize := if Slice.len dslice < i1 then Slice.len dslice else i1
    have hqlen_eq : (if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1) = ok qlen := by
      dsimp only [qlen]; split_ifs <;> rfl
    have hqlen_val : qlen.val = min dslice.length (h.header_len.val + 8) := by
      dsimp only [qlen]; split_ifs with hlt
      · have h1 : dslice.length < i1.val := hlt; rw [hi1v] at h1; show dslice.length = _; omega
      · have h1 : ¬ dslice.length < i1.val := hlt; rw [hi1v] at h1 ⊢; omega
    obtain ⟨hop, hhop⟩ : ∃ hop, Host.next_hop4_for (StackEffect.Tx.ipMem R MB) s.host h.destination h.source 0#u8 =
        ok hop := (hinv.next_hop4_lookup h.destination h.source 0#u8 s.host.now
      (own_source4_of_held hinv.addr4 hloc_d)).elim fun _ found => ⟨_, next_hop4_for_of_at found.2⟩
    obtain ⟨room, hroom, hroom_val⟩ := ok_of_spec (show v4.HEADER + 8#usize ⦃ n => n.val = 28 ⦄ by
      rw [show v4.HEADER = 20#usize by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl]
      step as ⟨n, hn⟩; exact hn)
    obtain ⟨size, hsize, _⟩ := ok_of_spec (Usize.add_spec (x := room) (y := qlen) (by
      have : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
      omega))
    have hrep_lim : v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) = ok s.host ∨
        v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) =
        if allowed then do
          let i1 ← h.header_len + 8#usize
          let quoted ← if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := quoted }
          v4.send (StackEffect.Tx.ipMem R MB) host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1
        else ok host1 := by
      generalize run : v4.report (StackEffect.Tx.ipMem R MB) s.host now cast h dslice
        (.V4DestinationUnreachable codeU .Unused) = result
      unfold v4.report at run
      rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t, ite_eq_left rfl, ite_eq_right hfo_nz,
        ite_eq_right (by rw [hicmp_n]; exact hp1)] at run
      dsimp only at run
      rw [hi1, bind_ok, hqlen_eq, bind_ok, hroom, bind_ok, hsize, bind_ok] at run
      by_cases big : size > s.host.config.mtu
      · rw [ite_eq_left big] at run
        exact Or.inl run.symm
      rw [ite_eq_right big, hhop, bind_ok] at run
      cases hop with
      | none => exact Or.inl run.symm
      | some _ =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
        by_cases full : s.host.icmp.len >= s.host.icmp.count
        · rw [ite_eq_left full] at run
          exact Or.inl run.symm
        · rw [ite_eq_right full, hlim4_ok, bind_ok] at run
          rw [hi1, bind_ok, hqlen_eq, bind_ok]
          exact Or.inr run.symm
    rcases hrep_lim with silent | hrep_lim
    · exact hnone s.host (href_step.trans silent) hinv rfl rfl
    cases allowed with
    | false => exact hnone host1 (by rw [href_step, hrep_lim]; rfl) hinv1 rfl rfl
    | true =>
      obtain ⟨s1, hs1, hs1_eq, hs1_len⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := qlen } ⦃ sl =>
            sl.val = dslice.val.slice 0 qlen.val ∧ sl.length = qlen.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs1_qok : (wire s1.val).length ≥ 20 ∧ v4Version (wire s1.val) = 4 ∧
          v4Ihl (wire s1.val) ≥ 5 ∧ (wire s1.val).length ≥ v4HeaderLen (wire s1.val) := by
        have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
          rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
        have hhl_le_q : v4HeaderLen (wire p.val) ≤ qlen.val := by
          have h1 : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
          rw [hqlen_val, hdslice_len, hhl, htl]; exact Nat.le_min.mpr ⟨h1, by omega⟩
        have hlen_s1 : (wire s1.val).length = qlen.val := by rw [wire_length]; exact hs1_len
        have h20_q : 20 ≤ qlen.val := by have := hwf.2.2.1; unfold v4HeaderLen at hhl_le_q; omega
        have hb0 : byteAt (wire s1.val) 0 = byteAt (wire p.val) 0 := by
          rw [hs1_take]; unfold datagram4 byteAt
          have htl_pos : 0 < v4TotalLength (wire p.val) := by
            have := hwf.2.2.1; have := hwf.fields.header_le_total; unfold v4HeaderLen at *; omega
          simp [show 0 < qlen.val by omega, htl_pos]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact hwf.2.1
        · unfold v4Ihl; rw [hb0]; exact hwf.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_s1]; exact hhl_le_q
      obtain ⟨h', owe, hsend⟩ := native_v4_icmp_send_spec hinv1 h.destination h.source
        (.V4DestinationUnreachable codeU .Unused) s1
        (.destinationUnreachable codeU.bv none (wire s1.val))
        (by exact ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩)
        hs1_qok (by
          have h96 : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
          rw [hs1_len, hqlen_val]; omega)
        (own_source4_of_held hinv1.addr4 hloc_d)
      have href_final : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h' := by
        rw [href_step, hrep_lim]; simp only [↓reduceIte, hi1, bind_ok, hqlen_eq, hs1]; exact hsend.run
      have hlim_last : h'.limit.last = s.host.limit.last := by rw [hsend.limit_eq]
      have hnow_kept : h'.now = s.host.now := by rw [hsend.now_eq]
      have hsendInv := hsend.inv
      rcases hsend.outcome with ⟨rfl, _⟩ |
        ⟨_, f, out, rfl, _, _, _, _, hcar, hwhole_o, _, httl_o, hpr_o, hsrc_bv, hdst_bv, hx_o, _, _⟩
      · exact hnone h' href_final (by simpa using hsendInv) hlim_last hnow_kept
      · have h20w : 20 ≤ (wire p.val).length := hwf.1
        have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
          have h4 : (destination4 (wire p.val)).length = 4 := by
            unfold destination4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (destination4 (wire p.val)) h4]; apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
            rw [hdst]; unfold destination4 v4Dst be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
        have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
          have h4 : (source4 (wire p.val)).length = 4 := by
            unfold source4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (source4 (wire p.val)) h4]; apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
            rw [hsrc]; unfold source4 v4Src be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
        have hdg := datagram4_header_eq (wire p.val) hwf
        have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
          V4HeaderTrustedFields.spec
            { len_ge_20 := hdg.well_formed.fields.len_ge_20, version_4 := hdg.well_formed.fields.version_4
              ihl_ge_5 := hdg.well_formed.fields.ihl_ge_5
              len_ge_header := by have := hdg.well_formed.fields.header_le_total; have := hdg.well_formed.fields.total_le_len; unfold v4HeaderLen; omega
              checksum_ok := hdg.well_formed.fields.checksum_ok }
        have haddr_d : Addressed4 (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val)) (castOf cast) := by
          unfold Addressed4 at haddr ⊢; rw [hdg.source_bytes, hdg.destination_bytes]; exact haddr
        obtain ⟨d_orig, hdm_d, hacc_d⟩ := hostDelivery4_accept (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val))
          (castOf cast) hdg.well_formed haddr_d (hdg.clean hclean)
        simp only [Ipv4HostDelivery, ↓reduceIte] at hacc_d
        have hfo_orig : d_orig.header.fragmentOffset = 0 := by
          unfold ipv4Meaning at hdm_d; dsimp only at hdm_d
          split at hdm_d
          · split at hdm_d
            · cases hdm_d; exact BitVec.eq_of_toNat_eq (by simp [hdg.fragment_offset, hfo_w])
            · cases hdm_d
          · cases hdm_d
        obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts { c with mtu := 576#usize } e4 e6 g4 g6 cfg576 h.destination hloc_d
        have hvs := Addressed4.valid_source haddr
        rw [hsrc_nb, validSource4_hostOf_iff] at hvs
        have hdst_b_f : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
            ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩ := by
          unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
          simp only [Bool.false_eq_true, false_and, or_false, hdst_b_f, hdg.protocol, hdg.fragment_offset, hfo_w, hdg.src, hdg.dst]
          have hdst_bv : (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat = h.destination.val := by
            rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]
          have hsrc_bv : (BitVec.ofNat 32 (v4Src (wire p.val))).toNat = h.source.val := by
            rw [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
          rintro (⟨h1, _, _⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
          · exact hp1v h1
          · cases hbc
          · unfold v4IsMulticast at hmc; rw [hdst_bv] at hmc; omega
          · unfold v4IsLimitedBroadcast at hlim; rw [hdst_bv] at hlim; exact hnb_d (Or.inl hlim)
          · unfold v4IsThisNetwork at h0d; rw [hdst_bv] at h0d; omega
          · cases cast <;> simp [castOf] at hlb hcast_nb
          · exact hfnz rfl
          · unfold v4IsThisNetwork at h0s; rw [hsrc_bv] at h0s; omega
          · unfold v4IsLoopback at h127s; rw [hsrc_bv] at h127s; exact hvs (Or.inr (Or.inl h127s))
          · rw [hsrc_bv, broadcast4_hostOf_iff] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims; exact hvs (Or.inl (Or.inr (by omega)))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (Or.inl (by omega)))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces
            exact hs28_n15 (UScalar.eq_of_val_eq (by rw [hs28v, hces.1]; rfl))
        have hsrc_o : out.header.src.toNat = h.destination.val := by
          rw [hsrc_bv, UScalar.bv_toNat]
        have hdst_o : out.header.dst.toNat = h.source.val := by
          rw [hdst_bv, UScalar.bv_toNat]
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true
          rw [hsrc_o, local4_hostOf_iff]; exact hloc_d
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 (wire p.val)))) := by
          rw [hdg.dst]
          show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat) = true
          rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination), broadcast4_hostOf_iff]
          intro h1; exact hnb_d (Or.inr (Or.inr h1))
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out :=
          Ipv4HostMaySendFields.spec
            { ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
              source_ok := Or.inl ⟨hown_src,
                by unfold v4IsThisNetwork; rw [hsrc_o]; omega,
                by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
                by show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 out.header.src.toNat) = true
                   rw [hsrc_o, broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
                by unfold v4IsMulticast; rw [hsrc_o]; omega⟩
              dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_o]; omega
              loopback_off_network := fun _ =>
                ⟨by unfold v4IsLoopback; rw [hsrc_o]; omega,
                 by unfold v4IsLoopback; rw [hdst_o]; intro h1; exact hvs (Or.inr (Or.inl h1))⟩
              link_broadcast_ok := fun h => by cases h }
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) :=
          BitVec.eq_of_toNat_eq (by rw [hdst_o, hdg.src, BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
        have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := by
          have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
            rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
          refine ⟨by rw [hs1_take]; exact List.take_prefix _ _, ?_⟩
          rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len, hqlen_val,
            hdg.length_eq, hdg.header_len, hhl, hdslice_len, htl]
        have hcar_reply : Whole.Carries4Reply
            (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram out))) out [f] :=
          Or.inl ⟨f, rfl, hcar, by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (Whole.key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
              hostOf, RfcFormIpReading.ipHostOf, min_self]
            exact (hsendInv.owedWire f (by simp)).1⟩
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hdg.protocol]; exact hp1v, by simp [errorContext4, hdg.protocol], wire s1.val, rfl⟩
          exact ⟨h', [f], {
            run := href_final
            step := ⟨Or.inr ⟨out, _, hcar_reply, ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src,
              hmay_send, hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩⟩, rfl⟩
            inv := hsendInv, limit_last := hlim_last, now_kept := hnow_kept }⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          exact ⟨h', [f], {
            run := href_final
            step := ⟨Or.inr ⟨out, _, hcar_reply, ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src,
              hmay_send, hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩⟩, rfl⟩
            inv := hsendInv, limit_last := hlim_last, now_kept := hnow_kept }⟩

private theorem ipNativeEvolvedAt_refused_v4_datagram_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (which : Refused)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (nonempty : 0 < dg.packet.length) (version : byteAt (wire dg.packet.val) 0 / 16 = 4)
    (hrefOf : refusal_of why = ok (some (dg, which)))
    (hAbv : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
      [.handBack (wire dg.packet.val) (IpLayerV4.castOf dg.link)
        (match which with | .Protocol => .noTransport | .Port => .noPort)])
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let mem := ipMem R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val mem s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  obtain ⟨host', owe, refused⟩ := native_v4_refused_of_lt_576 (plain4 := plain4) hinvT
    (show c.mtu.val < 576 by rwa [hMtu]) eff dg.link dg.packet which
  let s' := { s with host := host' }
  let q0 := { st.q with owed := st.q.owed ++ owe }
  let st0 := { st with q := q0 }
  have clock : s'.host.now.val = eff.val := by
    change host'.now.val = eff.val
    rw [refused.now_kept]
  have inv' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q0 := refused.inv
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    inv'.age_step eff.val (by change st.q.aged ≤ eff.val; rw [atSt.aged]; exact heff_ge)
      (by rw [clock])
  obtain ⟨b0, ver, nonEmptyRun, first, shift, verVal⟩ := ip_refused_version_ev dg.packet nonempty
  have ipv4 : ver ≠ 6#u8 := by
    intro ipv6
    rw [version, ipv6] at verVal
    cases verVal
  have hRefRun : (ipTakes R MB).refused s now why = ok s' :=
    ip_refused_step_ev s now eff _ host' why dg which b0 ver hrefOf htick_ok nonEmptyRun first shift
      (by simp only [ipv4, ↓reduceIte]; exact refused.run)
  let hb : HandBack := match which with | .Protocol => .noTransport | .Port => .noPort
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evr : IpEvolvedEv := .normal (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb owe)
  have handBack : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.handBack4 eff.val (wire dg.packet.val) (castOf dg.link) hb owe) q0 := by
    cases which <;> exact refused.step
  have hRunsR : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [evr]) st0 := atSt.snoc_normal handBack (by simp [Whole.Ev.Reconfig])
  have hHost0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv'.six (inv'.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv'.loopback inv'.timeout4
  have hRunsA : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [evr, eva]) { st with q := qa } := by
    rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp]
    exact .snoc hRunsR (IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) (by
      change Whole.Step (st0.hostConfig c₀) ipChoices q0 _ qa
      rw [hHost0]; exact hStepA))
  have hRunInitR : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [evr, eva]) { st with q := qa } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsA
  have hKeptR : Kept r RfcFormIpReading.ipReading (l ++ [evr, eva]) (h ++ [.above (.refusal why)]) :=
    kept_native_evolved_append hRunInitR atSt.kept
      (by simp [ipEvolvedBelow, eva, evr, Whole.whole, Machines.Rfc.ofSteps, tookBelow])
      (by rw [hAbv]; simp [ipEvolvedAbove, eva, evr, Whole.whole, Machines.Rfc.ofSteps, hb]; cases which <;> rfl)
      (by simp [ipEvolvedUp, eva, evr, Whole.whole, Machines.Rfc.ofSteps, ups])
      (by simp [ipEvolvedDown, eva, evr, Whole.whole, Machines.Rfc.ofSteps, downs])
  have hAtR : r.At (r.clock l now) [evr, eva] := by
    intro x hx tx htx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (change some eff.val = some tx at htx; injection htx with htx; omega)
  exact ⟨s', [evr, eva], hRefRun,
    ⟨c, e4, e6, r4, r6, { st with q := qa }, { atSt with
      places := atSt.places.kept (by keeps_places)
      runs := hRunsA, inv := hInvA, v6_entries := by rw [hShapeA]; exact atSt.v6_entries, kept := hKeptR
      now_eq := by
        rw [clock]
        rw [show l ++ [evr, eva] = (l ++ [evr]) ++ [eva] by simp, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ eff.val rfl, latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq]; omega
      aged := by rw [hShapeA]; exact clock.symm }⟩, hAtR,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunInitR hInvA.heldNone (fun f hf => by rw [← hMtu]; exact hInvA.owedWire f hf) hAtR⟩

/-- Refusing an IPv4 result at low MTU preserves the exact native callback
and its timed hand-back, including any ICMP reply. -/
theorem ipNativeEvolvedRel_refused_v4_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s'' es',
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  rcases hbu with rfl | ⟨pr, dg, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Transport pr dg =>
      obtain ⟨nonempty, version⟩ := htr pr dg rfl
      exact ipNativeEvolvedAt_refused_v4_datagram_of_lt_576 (plain4 := plain4) now dg .Protocol
        (.Neither (.Upward (.Transport pr dg))) atSt hlt nonempty version rfl
        (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
    | Error pr er =>
      let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf er)
      have hRuns' := atSt.snoc_normal (q' := st.q) (ev := ev') rfl (by intro hr; cases hr)
      have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal ev']) st :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
      have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [.normal ev'])
          (h ++ [.above (.refusal (.Neither (.Upward (.Error pr er))))]) :=
        kept_native_evolved_append hRunInit' atSt.kept
          (by simp [ipEvolvedBelow, ev', Whole.whole, Machines.Rfc.ofSteps, tookBelow])
          (by simp [ipEvolvedAbove, ev', Whole.whole, Machines.Rfc.ofSteps, tookAbove, RfcFormIpReading.ipReading])
          (by simp [ipEvolvedUp, ev', Whole.whole, Machines.Rfc.ofSteps, ups])
          (by simp [ipEvolvedDown, ev', Whole.whole, Machines.Rfc.ofSteps, downs])
      have hAt' : r.At (r.clock l now) [.normal ev'] := fun x hx _ ht' => by
        simp only [List.mem_singleton] at hx; subst hx; cases ht'
      have hRefRun : (ipTakes R MB).refused s now (.Neither (.Upward (.Error pr er))) = ok s := by
        dsimp only [ipTakes]
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        simp [refusal_of]
      exact ⟨s, [.normal ev'], hRefRun, ⟨c, e4, e6, r4, r6, st, { atSt with
        runs := hRuns', kept := hKept'
        now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
        hAt', ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          hRunInit' atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt'⟩
  · obtain ⟨nonempty, version⟩ := htr pr dg rfl
    exact ipNativeEvolvedAt_refused_v4_datagram_of_lt_576 (plain4 := plain4) now dg .Port (.Refused ⟨dg⟩) atSt hlt
      nonempty version rfl
      (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

#print axioms native_v4_refused_of_lt_576
#print axioms ipNativeEvolvedRel_refused_v4_of_lt_576

end StackGlue.Poll
