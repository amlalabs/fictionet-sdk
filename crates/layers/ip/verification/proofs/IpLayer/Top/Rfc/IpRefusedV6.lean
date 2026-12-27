import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Top.Rfc.IpRelClose
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Id4.SixOwes

/-! # Datagrams the IP layer refuses (`Ip.refused`, IPv4 and IPv6)

This file: `RefusedPost`, `ip_refused_v4`, `ip_refused_v6`, and the helpers they use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `Ip.refused` helpers (for IPv4 and IPv6 upward records) -/

/-- `Ip.refused` reads the version of the refused packet `pkt`: not empty, first octet `b0`, its upper four
bits `ver`, the packet's IP version. -/
structure RefusedVersion (pkt : Slice U8) (b0 ver : U8) : Prop where
  not_empty : core.slice.Slice.is_empty pkt = ok false
  first_eq : Slice.index_usize pkt 0#usize = ok b0
  shift_eq : (b0 >>> 4#i32) = ok ver
  ver_val : ver.val = byteAt (wire pkt.val) 0 / 16

theorem ip_refused_version (pkt : Slice U8) (hne : 0 < pkt.length) :
    ∃ (b0 ver : U8), RefusedVersion pkt b0 ver := by
  have hempty : core.slice.Slice.is_empty pkt = ok false := by
    unfold core.slice.Slice.is_empty
    have h0 : pkt.length ≠ 0 := by omega
    simp [h0]
  obtain ⟨b0, hb0_ok, hb0_eq⟩ := slice_idx_ok pkt 0#usize 0 rfl hne
  obtain ⟨ver, hver_ok, hver_val, _⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  refine ⟨b0, ver, { not_empty := hempty, first_eq := hb0_ok, shift_eq := hver_ok, ver_val := ?_ }⟩
  rw [hver_val, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (4#i32).toNat = 16 by decide]
  have hba0 : byteAt (wire pkt.val) 0 = b0.val := by
    have hlt0 : 0 < pkt.val.length := by simpa [Slice.length] using hne
    unfold byteAt wire
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt0]
    simp only [Option.map_some, Option.getD_some, hb0_eq, UInt8.toNat_ofBitVec, UScalar.bv_toNat]
  rw [hba0]

/-- An ICMP error the layer above hands back changes nothing. -/
theorem refused_error (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (protocol : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem s now (.Neither (.Upward (.Error protocol e))) = ok s := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
  simp only [refusal_of, bind_ok]

theorem ip_refused_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h_tick h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (b0 ver : U8)
    (href : refusal_of why = ok (some (d, which)))
    (htick : Host.tick mem s.host now = ok (eff, h_tick))
    (hempty : core.slice.Slice.is_empty d.packet = ok false)
    (hb0 : Slice.index_usize d.packet 0#usize = ok b0)
    (hver : (b0 >>> 4#i32) = ok ver)
    (hcall : (if ver = 6#u8 then v6.refused mem h_tick eff d.link d.packet which
              else v4.refused mem h_tick eff d.link d.packet which) = ok h') :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem s now why = ok { s with host := h' } := by
  have hspec : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem s now why ⦃ res => res = { s with host := h' } ⦄ := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    have hr : refusal_of why ⦃ o => o = some (d, which) ⦄ := by rw [href]; simp
    have ht : Host.tick mem s.host now ⦃ p => p = (eff, h_tick) ⦄ := by rw [htick]; simp
    have he : core.slice.Slice.is_empty d.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
    have hb : Slice.index_usize d.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
    have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
    step with hr as ⟨o, ho⟩; subst ho
    step with ht as ⟨now1, h1, h1e, h2e⟩; subst h1e; subst h2e
    step with he as ⟨b, hb_eq⟩; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with hb as ⟨i, hi_eq⟩; subst hi_eq
    step with hv as ⟨v, hv_eq⟩; subst hv_eq
    split_ifs at hcall ⊢
    · have hc : v6.refused mem h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
    · have hc : v4.refused mem h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
  obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
  exact hres

/-- `Ip.refused` takes the upper layer's refusal `why` of a record handed up, giving `s''`, related after
the events `es'` at the call's time, on time. -/
structure RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es' : List Whole.Ev) : Prop where
  refused_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    mem s now why = ok s''
  rel : IpRelCore mem H c e4 e6 g4 g6 ct s'' (l ++ es') (h ++ [.above (.refusal why)])
  at_clock : (Whole.wholeAnyIds4 H ipChoices).At
    ((Whole.wholeAnyIds4 H ipChoices).clock l now) es'
  on_time : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es'
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)

theorem ip_refused_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' := by
  obtain ⟨q, hrq⟩ := hrel
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          rfl
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host) (.still rfl)
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_c : s.host.now.val = r.latest (l ++ [ev']) := by
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr hclk_eq.symm)
        exact ⟨s, es_c,
          { refused_eq := refused_error .., rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
    | Transport pr d =>
        obtain ⟨hpos, hv4⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
        have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
        have htick_eq := htickPost.host_eq
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
        obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet hpos
        have hempty := hrv.not_empty
        have hb0_ok := hrv.first_eq
        have hver_ok := hrv.shift_eq
        have hver_val := hrv.ver_val
        have hver_ne6 : ver ≠ 6#u8 := by
          have h6v : (6#u8).val = 6 := rfl
          intro h6; rw [h6, h6v] at hver_val; omega
        obtain ⟨h', owe, hrefused⟩ :=
          v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
            eff (r.clock l now) d.link d.packet .Protocol
        have hrf_ok := hrefused.run
        have hstep := hrefused.step
        have hinv' := hrefused.inv
        have hnow' := hrefused.now_kept
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
        let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noTransport owe
        let q' : Whole.State := { q with owed := q.owed ++ owe }
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host)
          (hrefused.ids.after (IpLayerId4.hostIds_idle rfl heff_ge))
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
        have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ [ev']) := by
          show h'.now.val = r.latest (l ++ [ev'])
          rw [hnow', latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk]
          change eff.val = max s.host.now.val (max (min now.val (U64.max - 1)) s.host.now.val); omega
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', List.mem_singleton_self _, rfl⟩
            (latest_le_clock r l now)))
        exact ⟨{ s with host := h' }, es_c,
          { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
  · obtain ⟨hpos, hv4⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
    have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
    have htick_eq := htickPost.host_eq
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
    obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet hpos
    have hempty := hrv.not_empty
    have hb0_ok := hrv.first_eq
    have hver_ok := hrv.shift_eq
    have hver_val := hrv.ver_val
    have hver_ne6 : ver ≠ 6#u8 := by
      have h6v : (6#u8).val = 6 := rfl
      intro h6; rw [h6, h6v] at hver_val; omega
    obtain ⟨h', owe, hrefused⟩ :=
      v4_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q hinv_t
        eff (r.clock l now) d.link d.packet .Port
    have hrf_ok := hrefused.run
    have hstep := hrefused.step
    have hinv' := hrefused.inv
    have hnow' := hrefused.now_kept
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_ne6, ↓reduceIte, hrf_ok])
    let ev' : Whole.Ev := .handBack4 (r.clock l now) (wire d.packet.val) (castOf d.link) .noPort owe
    let q' : Whole.State := { q with owed := q.owed ++ owe }
    obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host)
      (hrefused.ids.after (IpLayerId4.hostIds_idle rfl heff_ge))
    have hrun' := hrun'C.runs
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hat_ev : r.At (r.clock l now) [ev'] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
    have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ [ev']) := by
      show h'.now.val = r.latest (l ++ [ev'])
      rw [hnow', latest_append, latest_singleton_some _ _ (r.clock l now) rfl, ← hnow_eq, hclk]
      change eff.val = max s.host.now.val (max (min now.val (U64.max - 1)) s.host.now.val); omega
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
      (fun k r hm _ => hinv.sound k r hm)
      { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
      (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', List.mem_singleton_self _, rfl⟩
        (latest_le_clock r l now)))
    exact ⟨{ s with host := h' }, es_c,
      { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩

theorem ip_refused_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (hrel : IpRelCore mem H c e4 e6 g4 g6 ct s l h)
    (htr : ∀ pr d, u = .Upward (.Transport pr d) →
      40 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 6 ∧
      (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr.val pos) ∧
      limit6 (wire d.packet.val) ≤ U32.max)
    (herr_now : ∀ pr e, u = .Upward (.Error pr e) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u) :
    ∃ s'' es', RefusedPost mem H c e4 e6 g4 g6 ct s l h now why s'' es' := by
  obtain ⟨q, hrq⟩ := hrel
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  set r := Whole.wholeAnyIds4 H ipChoices
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
  rcases hbu with rfl | ⟨pr, d, rfl, rfl⟩
  · rcases hupward with ⟨up, rfl⟩
    cases up with
    | Error pr e =>
        have hle := herr_now pr e rfl
        have hclk_eq : r.clock l now = s.host.now.val := by rw [hclk]; omega
        let ev' : Whole.Ev := .errorBack pr.val (RfcFormIpReading.ipErrorOf e)
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev' q :=
          rfl
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host) (.still rfl)
        have hrun' := hrun'C.runs
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Error pr e))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at ht'
        have hnow_c : s.host.now.val = r.latest (l ++ [ev']) := by
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq, Nat.max_zero]
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr hclk_eq.symm)
        exact ⟨s, es_c,
          { refused_eq := refused_error .., rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
    | Transport pr d =>
        obtain ⟨h40, hv6, hacc, -⟩ := htr pr d rfl
        obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
        have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
        have htick_eq := htickPost.host_eq
        subst htick_eq
        have heff_ge : s.host.now.val ≤ eff.val := by omega
        have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
        obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet (by omega)
        have hempty := hrv.not_empty
        have hb0_ok := hrv.first_eq
        have hver_ok := hrv.shift_eq
        have hver_val := hrv.ver_val
        have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
        obtain ⟨h', owe, q', hrf⟩ :=
          v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
            d.link d.packet .Protocol hinv_t rfl ⟨pr.val, hacc⟩
        have hrf_full :
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s now (.Neither (.Upward (.Transport pr d))) = ok { s with host := h' } :=
          ip_refused_step mem s now eff _ h' _ d .Protocol b0 ver rfl htick_ok hempty hb0_ok hver_ok
            (by simp only [hver_eq6, ↓reduceIte, hrf.refused_ok])
        let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noTransport owe
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hrf.step (by not_reconfig) (by not_sets_host)
          (.six hrf.step trivial (IpLayerId4.hostIds_idle hrf.core.ident4 (by rw [hrf.core.now_eq]; exact heff_ge)))
        have hrun' := hrun'C.runs
        have hinv6' := reasmV6Inv_of_step hrf.step (by nofun) (by nofun) hinv6
        have hkept' := kept_step (xs := [.above (.refusal (.Neither (.Upward (.Transport pr d))))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        have hnow' : h'.now.val = eff.val := by
          have := hrf.core.now_eq; rw [this]
        have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
        have hat_ev : r.At (r.clock l now) [ev'] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          simp only [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
        have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ [ev']) := by
          show h'.now.val = r.latest (l ++ [ev'])
          rw [hnow', latest_append, latest_singleton_some _ _ eff.val rfl, ← hnow_eq]
          omega
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hrf.inv, v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
          (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', List.mem_singleton_self _, (by rw [← heff_clk]; rfl)⟩
            (latest_le_clock r l now)))
        exact ⟨{ s with host := h' }, es_c,
          { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩
  · obtain ⟨h40, hv6, hacc, -⟩ := htr pr d rfl
    obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
    have htick_ok := htickPost.run; have heff_v := htickPost.eff_val
    have htick_eq := htickPost.host_eq
    subst htick_eq
    have heff_ge : s.host.now.val ≤ eff.val := by omega
    have hinv_t := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
    obtain ⟨b0, ver, hrv⟩ := ip_refused_version d.packet (by omega)
    have hempty := hrv.not_empty
    have hb0_ok := hrv.first_eq
    have hver_ok := hrv.shift_eq
    have hver_val := hrv.ver_val
    have hver_eq6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hver_val, hv6]; rfl)
    obtain ⟨h', owe, q', hrf⟩ :=
      v6_refused_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q eff
        d.link d.packet .Port hinv_t rfl ⟨pr.val, hacc⟩
    have hrf_full :
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now (.Refused ⟨d⟩) = ok { s with host := h' } :=
      ip_refused_step mem s now eff _ h' _ d .Port b0 ver rfl htick_ok hempty hb0_ok hver_ok
        (by simp only [hver_eq6, ↓reduceIte, hrf.refused_ok])
    let ev' : Whole.Ev := .handBack6 eff.val (wire d.packet.val) (castOf d.link) .noPort owe
    obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hrf.step (by not_reconfig) (by not_sets_host)
          (.six hrf.step trivial (IpLayerId4.hostIds_idle hrf.core.ident4 (by rw [hrf.core.now_eq]; exact heff_ge)))
    have hrun' := hrun'C.runs
    have hinv6' := reasmV6Inv_of_step hrf.step (by nofun) (by nofun) hinv6
    have hkept' := kept_step (xs := [.above (.refusal (.Refused ⟨d⟩))]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_wire, ipCastOf_eq])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    have hnow' : h'.now.val = eff.val := by
      have := hrf.core.now_eq; rw [this]
    have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
    have hat_ev : r.At (r.clock l now) [ev'] := by
      intro x hx t' ht'
      simp only [List.mem_singleton] at hx; subst hx
      simp only [r, ev', Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
    have hnow_c : ({ s with host := h' }).host.now.val = r.latest (l ++ [ev']) := by
      show h'.now.val = r.latest (l ++ [ev'])
      rw [hnow', latest_append, latest_singleton_some _ _ eff.val rfl, ← hnow_eq]
      omega
    obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := { s with host := h' }) hrun
      (fun k r hm _ => hinv.sound k r hm)
      { runs := hrun'C, host := hrun'CH, inv := hrf.inv, v6_entries := hinv6', kept := hkept', now_eq := hnow_c } hat_ev
      (Or.inr (now_of_timed hnow_c hat_ev ⟨ev', List.mem_singleton_self _, (by rw [← heff_clk]; rfl)⟩
        (latest_le_clock r l now)))
    exact ⟨{ s with host := h' }, es_c,
      { refused_eq := hrf_full, rel := ⟨q_c, hrel_c⟩, at_clock := hat_c, on_time := hon_c }⟩

end IpLayerTop
