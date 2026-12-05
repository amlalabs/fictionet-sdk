import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.V4.Refused
import IpLayer.Lemmas.SpecFields.MaySend

/-! # IP layer proofs: V4 Refused

This file: `v4_refused_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `v4.refused` does with the datagram `p` a transport handed back: the host `h'` after
it, refining `handBack4` at `t` owing the frames `owe`. -/
structure V4RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (owe : List StackBoundary.Frame) : Prop where
  run : v4.refused mem s.host now cast p why = ok h'
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.handBack4 t (wire p.val) (castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
        { q with owed := q.owed ++ owe }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

/-- Unconditional IPv4 transport refusal refinement (`v4.refused`): refines
`Whole.Step.handBack4` (`HandBack4` with `Icmp4ErrorResponse`), preserving
`IpInv` and leaving `host.limit` / `q.errors6` completely untouched. -/
theorem v4_refused_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused) :
    ∃ h' owe, V4RefusedPost mem c e4 e6 g4 g6 s q now t cast p why h' owe := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  let hb : Whole.HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hnone : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb),
      v4.refused mem s.host now cast p why = ok h' →
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q →
      h'.limit.last = s.host.limit.last → h'.now = s.host.now →
      ∃ h'' owe, V4RefusedPost mem c e4 e6 g4 g6 s q now t cast p why h'' owe := by
    intro h' heq hinv' hlim' hnow'
    refine ⟨h', [], {
      run := heq,
      step := ⟨Or.inl rfl, rfl⟩,
      inv := ?_,
      limit_last := hlim',
      now_kept := hnow' }⟩
    have : { q with owed := q.owed ++ [] } = q := by cases q; simp
    rw [this]; exact hinv'
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none =>
    exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]) hinv rfl rfl
  | some h =>
    obtain ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    by_cases hp1 : h.protocol = 1#u8
    · exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]; simp [hicmp_n, hp1]) hinv rfl rfl
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨dslice, hdslice, hdslice_eq, hdslice_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl⟩
      exact ⟨hsl, by simp [Slice.length, hsl, List.slice, show h.total_len.val ≤ p.val.length from by
        have := hwf.fields.total_le_len; rw [hlen] at this; rw [htl]; simpa [Slice.length] using this]⟩)
    have hdslice_w : wire dslice.val = datagram4 (wire p.val) := by
      rw [hdslice_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    let codeU : U8 := match why with | .Protocol => 2#u8 | .Port => 3#u8
    have href_step : v4.refused mem s.host now cast p why =
        v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) := by
      unfold v4.refused
      rw [hot, bind_ok]; dsimp only
      simp only [hicmp_n, hp1, ↓reduceIte, bind_ok, hdslice]
      cases why <;> simp [codeU, bind_ok]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4.1 hinv.groups4.2 (by rw [hinv.cfgEq]; exact hinv.defaults.1) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, _, _⟩ := haddr_iff
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 h.source ac cast = ok (mayReport4Bool ac cast s24) := by
      unfold v4.may_report4 mayReport4Bool
      cases ac <;> cases cast <;> simp [hs24, bind_ok]
    by_cases hmay : mayReport4Bool ac cast s24 = false
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay]; rfl) hinv rfl rfl
    have hmay_t : mayReport4Bool ac cast s24 = true := Bool.eq_true_of_not_eq_false hmay
    obtain ⟨hac_ours, hcast_nb, hs24_nz⟩ := mayReport4Bool_elim ac cast s24 hmay_t
    have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs24_nz (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
    obtain ⟨haddr, hloc_d, _⟩ := hours.mp hac_ours
    by_cases hfo_nz : h.fragment_offset != 0#u16
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]; simp only [bind_ok, ↓reduceIte, hfo_nz]) hinv rfl rfl
    have hfo0 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by simpa using hfo_nz)
    have hfo_w : v4FragmentOffset (wire p.val) = 0 := by rw [← hfo, hfo0]; rfl
    -- Run `icmp.Limit.take s.host.limit4 now` (leaves `s.host.limit` and `q.errors6` untouched!):
    obtain ⟨allowed, lim4', hlim4_ok, htok4'⟩ := limit_take_ok s.host.limit4 now hinv.limit4
    let host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with limit4 := lim4' }
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir,
        last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
        owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
        owedOk := hinv.owedOk, limit := hinv.limit, limit4 := htok4',
        limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
    have hrep_lim : v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) =
        if allowed then do
          let i1 ← h.header_len + 8#usize
          let quoted ← if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := quoted }
          v4.send mem host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1
        else ok host1 := by
      unfold v4.report
      rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]
      simp only [bind_ok, ↓reduceIte, hfo_nz, hicmp_n, hp1, hlim4_ok]
      rfl
    cases allowed with
    | false =>
      exact hnone host1 (by rw [href_step, hrep_lim]; rfl) hinv1 rfl rfl
    | true =>
      have hhl60 : h.header_len.val ≤ 60 := by
        rw [hhl]; unfold v4HeaderLen
        have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ x => x.val = h.header_len.val + 8 ⦄ by
        step as ⟨x, hx⟩; exact hx)
      let qlen : Usize := if Slice.len dslice < i1 then Slice.len dslice else i1
      have hqlen_eq : (if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1) = ok qlen := by
        dsimp only [qlen]; split_ifs <;> rfl
      have hqlen_val : qlen.val = min dslice.length (h.header_len.val + 8) := by
        dsimp only [qlen]; split_ifs with hlt
        · have h1 : dslice.length < i1.val := hlt
          have h2 : (Slice.len dslice).val = dslice.length := rfl
          rw [hi1v] at h1; rw [h2]; omega
        · have h1 : ¬ dslice.length < i1.val := hlt
          rw [hi1v] at h1 ⊢; omega
      have hqlen_le : qlen.val ≤ dslice.length := by rw [hqlen_val]; exact Nat.min_le_left _ _
      obtain ⟨s1, hs1, hs1_eq, hs1_len⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice
            { «end» := qlen } ⦃ sl =>
            sl.val = dslice.val.slice 0 qlen.val ∧ sl.length = qlen.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs1_le68 : s1.length ≤ 68 := by rw [hs1_len, hqlen_val]; omega
      have hs1_qok : (wire s1.val).length ≥ 20 ∧ v4Version (wire s1.val) = 4 ∧
          v4Ihl (wire s1.val) ≥ 5 ∧ (wire s1.val).length ≥ v4HeaderLen (wire s1.val) := by
        have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
          rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
        have hhl_le_q : v4HeaderLen (wire p.val) ≤ qlen.val := by
          have h1 : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
          rw [hqlen_val, hdslice_len, hhl, htl]; exact Nat.le_min.mpr ⟨h1, by omega⟩
        have hlen_s1 : (wire s1.val).length = qlen.val := by rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len]
        have h20_q : 20 ≤ qlen.val := by have := hwf.2.2.1; unfold v4HeaderLen at hhl_le_q; omega
        have hb0 : byteAt (wire s1.val) 0 = byteAt (wire p.val) 0 := by
          rw [hs1_take]; unfold datagram4 byteAt
          have htl_pos : 0 < v4TotalLength (wire p.val) := by have := hwf.2.2.1; have := hwf.fields.header_le_total; unfold v4HeaderLen at *; omega
          simp [List.getElem?_take, show 0 < qlen.val by omega, htl_pos]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact hwf.2.1
        · unfold v4Ihl; rw [hb0]; exact hwf.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_s1]; exact hhl_le_q
      obtain ⟨h', hsend⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 { s with host := host1 } q hinv1 h.destination h.source
          (.V4DestinationUnreachable codeU .Unused) s1
          (.destinationUnreachable codeU.bv none (wire s1.val))
          ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ hs1_qok (by
            have h96 : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
            omega)
      have hv4s := hsend.run
      have hlim' := hsend.limit
      have hnow' := hsend.now
      have hsend_res := hsend.outcome
      have hv4s' : v4.send mem host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1 = ok h' := hv4s
      have href_final : v4.refused mem s.host now cast p why = ok h' := by
        rw [href_step, hrep_lim]
        simp only [↓reduceIte, hi1, bind_ok, hqlen_eq, hs1, hv4s']
      rcases hsend_res with ⟨_, hinv'⟩ |
        ⟨nh, f, out, hle_mtu_s, _, _, hcar, hwhole_o, _, _, _, _, _, _, _, httl_o, hpr_o, hsrc_o, hdst_o, _, hx_o,
         _, hf_len_s, _, howed_f, hinv'⟩
      · exact hnone h' href_final hinv' (congrArg icmp.Limit.last hlim') hnow'
      · -- Frame `f` queued! Prove `HandBack4` (`Icmp4ErrorResponse`)!
        have h20w : 20 ≤ (wire p.val).length := hwf.1
        have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
          have h4 : (destination4 (wire p.val)).length = 4 := by
            unfold destination4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (destination4 (wire p.val)) h4]
          apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
            rw [hdst]; unfold destination4 v4Dst be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
        have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
          have h4 : (source4 (wire p.val)).length = 4 := by
            unfold source4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (source4 (wire p.val)) h4]
          apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
            rw [hsrc]; unfold source4 v4Src be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
        have hdg :=
          datagram4_header_eq (wire p.val) hwf
        have hd_len := hdg.length_eq
        have hwf_d := hdg.well_formed
        have hcl_d := hdg.clean
        have hhl_d := hdg.header_len
        have htl_d := hdg.total_len
        have hpr_d := hdg.protocol
        have hfo_d := hdg.fragment_offset
        have hsrc_d := hdg.src
        have hdst_d := hdg.dst
        have hsrc4_d := hdg.source_bytes
        have hdst4_d := hdg.destination_bytes
        have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
          V4HeaderTrustedFields.spec
            { len_ge_20 := hwf_d.fields.len_ge_20, version_4 := hwf_d.fields.version_4,
              ihl_ge_5 := hwf_d.fields.ihl_ge_5,
              len_ge_header := (by
                have := hwf_d.fields.header_le_total; have := hwf_d.fields.total_le_len
                unfold v4HeaderLen; omega),
              checksum_ok := hwf_d.fields.checksum_ok }
        have haddr_d : Addressed4 (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val)) (castOf cast) := by
          unfold Addressed4 at haddr ⊢; rw [hsrc4_d, hdst4_d]; exact haddr
        obtain ⟨d_orig, hdm_d, hacc_d⟩ := hostDelivery4_accept (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val))
          (castOf cast) hwf_d haddr_d (hcl_d hclean)
        simp only [Ipv4HostDelivery, ↓reduceIte] at hacc_d
        have hfo_orig : d_orig.header.fragmentOffset = 0 := by
          unfold ipv4Meaning at hdm_d; dsimp only at hdm_d
          split at hdm_d
          · split at hdm_d
            · cases hdm_d; exact BitVec.eq_of_toNat_eq (by simp [hfo_d, hfo_w])
            · cases hdm_d
          · cases hdm_d
        obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk h.destination hloc_d
        have hvs := haddr.2.1
        rw [hsrc_nb, validSource4_hostOf_iff] at hvs
        have hdst_b_f : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
            ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩ := by
          unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
          simp only [Bool.false_eq_true, false_and, or_false, hdst_b_f, hpr_d, hfo_d, hfo_w, hsrc_d, hdst_d]
          have hdst_bv : (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat = h.destination.val := by
            rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]
          have hsrc_bv : (BitVec.ofNat 32 (v4Src (wire p.val))).toNat = h.source.val := by
            rw [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
          rintro (⟨h1, _, _⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
          · exact hp1v h1
          · cases hbc
          · unfold v4IsMulticast at hmc; rw [hdst_bv] at hmc; omega
          · unfold v4IsLimitedBroadcast at hlim; rw [hdst_bv] at hlim
            exact hnb_d (Or.inl hlim)
          · unfold v4IsThisNetwork at h0d; rw [hdst_bv] at h0d; omega
          · cases cast <;> simp [castOf] at hlb hcast_nb
          · exact hfnz rfl
          · unfold v4IsThisNetwork at h0s; rw [hsrc_bv] at h0s; omega
          · unfold v4IsLoopback at h127s; rw [hsrc_bv] at h127s; exact hvs (Or.inr (Or.inl h127s))
          · rw [hsrc_bv, broadcast4_hostOf_iff] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims
            exact hvs (Or.inl (by omega))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (by omega))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces; exact hvs (Or.inl (by omega))
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          rw [hsrc_o]
          show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
          rw [local4_hostOf_iff]; exact hloc_d
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 (wire p.val)))) := by
          rw [hdst_d]
          show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat) = true
          rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination), broadcast4_hostOf_iff]
          intro h1; exact hnb_d (Or.inr (Or.inr h1))
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out := by
          refine Ipv4HostMaySendFields.spec
              { ttl_ne := (by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega),
                source_ok := Or.inl ⟨hown_src,
              by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
              by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
              by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                 rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
              by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
                dest_not_this_network := (by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega),
                loopback_off_network := (fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
              by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127
                 intro h1; exact hvs (Or.inr (Or.inl h1))⟩),
                link_broadcast_ok := (fun h => by cases h) }
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) := by
          rw [hdst_o, hsrc_d]; exact BitVec.eq_of_toNat_eq (by
            simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
        have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := by
          have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
            rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
          refine ⟨by rw [hs1_take]; exact List.take_prefix _ _, ?_⟩
          rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len, hqlen_val,
            hd_len, hhl_d, hhl, hdslice_len, htl]
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hpr_d]; exact hp1v,
              by simp [errorContext4, hpr_d], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .protocolUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], {
            run := href_final,
            step := ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            inv := hinv',
            limit_last := congrArg icmp.Limit.last hlim',
            now_kept := hnow' }⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .portUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], {
            run := href_final,
            step := ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            inv := hinv',
            limit_last := congrArg icmp.Limit.last hlim',
            now_kept := hnow' }⟩

end IpLayerV4
