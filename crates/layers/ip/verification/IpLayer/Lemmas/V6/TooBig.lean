import Ipv6Upper
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Inv.IpInv.FrameTactic

/-! # Transport-validated IPv6 Path MTU updates (`Host::too_big6`, RFC 8201 4)

* `hostSameCore_pmtu`, `pathsInv_with_pmtu`: frame helpers for IPv6 Path MTU fields.
* `host_too_big6_spec`: for a transport-validated Packet Too Big reporting `mtu`
  for `dst` at `h.now` with `1280 ≤ mtu`, `Host.too_big6` preserves `Pmtu6View`
  and `TableOk`, updates the bucket with `⟨mtu, h.now⟩` only when `mtu` is
  strictly below the current active estimate (leaving equal or higher reports
  and their timestamps untouched), and never increases `Host.payload_max6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `HostSameCore` holds with the Path MTU entries put back. -/
theorem hostSameCore_pmtu
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (hs : HostSameCore h1 h2) :
    HostSameCore h1 { h2 with pmtu6 := h1.pmtu6, has_pmtu6 := h1.has_pmtu6 } :=
  { hs with pmtu6 := rfl, has_pmtu6 := rfl }

/-- `PathsInv` holds of the records the entries stand for, whatever they are,
while they are within their bounds. -/
theorem pathsInv_with_pmtu {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {t : List Pmtu6} (ok : IpLayerPmtu.TableOk c.mtu.val t) :
    PathsInv c redir { st with paths := IpLayerPmtu.pmtuPaths t } :=
  ⟨hp.1, IpLayerPmtu.shape_of_table ok, hp.2.2.1, hp.2.2.2⟩

/-- `Host.too_big6` for a transport-validated destination `dst` and `mtu ≥ 1280`
at `h.now` preserves `Pmtu6View` and `TableOk`, lowers the bucket only when
`mtu` is strictly below the current unexpired estimate (treating expired slots
as the link MTU and leaving equal or higher reports untouched), and never
increases the user-visible `Host.payload_max6` limit for `dst`. -/
theorem host_too_big6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U128) (mtu : U32)
    (hmtu : h.config.mtu.val < 2 ^ 32)
    (hmtu6Le : IpLayerPmtu.hostMtu6 h ≤ h.config.mtu.val)
    (hge : 1280 ≤ mtu.val)
    (hexp : 0 < h.config.path_mtu_expiry_ms.2.val)
    (entries : Slice Pmtu6) (view : IpLayerPmtu.Pmtu6View mem h entries)
    (tableOk : IpLayerPmtu.TableOk h.config.mtu.val (entries.val.take h.path_mtu_entries.2.val)) :
    ∃ out updated,
      Host.too_big6 mem h h.now dst mtu = ok out ∧
      out = { h with pmtu6 := out.pmtu6, has_pmtu6 := out.has_pmtu6 } ∧
      IpLayerPmtu.Pmtu6View mem out updated ∧
      IpLayerPmtu.TableOk h.config.mtu.val (updated.val.take h.path_mtu_entries.2.val) ∧
      (0 < h.path_mtu_entries.2.val → mtu.val < IpLayerPmtu.activeEstimate6 h entries h.now dst →
        out.has_pmtu6 = true ∧
        updated.val.take h.path_mtu_entries.2.val =
          (entries.val.take h.path_mtu_entries.2.val).set
            (dst.val % h.path_mtu_entries.2.val) ⟨mtu, h.now⟩) ∧
      (∀ j : Nat, j ≠ dst.val % h.path_mtu_entries.2.val →
        IpLayerPmtu.slot (updated.val.take h.path_mtu_entries.2.val) j =
          IpLayerPmtu.slot (entries.val.take h.path_mtu_entries.2.val) j) ∧
      (h.path_mtu_entries.2.val = 0 ∨ IpLayerPmtu.activeEstimate6 h entries h.now dst ≤ mtu.val →
        out = h ∧ updated = entries) ∧
      (∃ pBefore pAfter : U32,
        Host.payload_max6 mem h dst = ok pBefore ∧
        Host.payload_max6 mem out dst = ok pAfter ∧
        pAfter.val ≤ pBefore.val) := by
  obtain ⟨pBefore, hpb_run, hpb_val⟩ := IpLayerPmtu.payload_max6_native mem h entries view dst
  by_cases disabled : h.path_mtu_entries.2.val = 0
  · exact ⟨h, entries, IpLayerPmtu.too_big6_disabled mem h h.now dst mtu disabled,
      rfl, view, tableOk, fun hpos => by omega, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      pBefore, pBefore, hpb_run, hpb_run, Nat.le_refl _⟩
  · have active : 0 < h.path_mtu_entries.2.val := Nat.pos_of_ne_zero disabled
    obtain ⟨out, updated, post⟩ :=
      IpLayerPmtu.too_big6_spec mem laws h h.now dst mtu hmtu active entries view
    have hcountSame : out.path_mtu_entries.2 = h.path_mtu_entries.2 := by rw [post.frame]
    have hnowSame : out.now = h.now := by rw [post.frame]
    have hexpSame : out.config.path_mtu_expiry_ms.2 = h.config.path_mtu_expiry_ms.2 := by rw [post.frame]
    have hpaySame : out.payload_max.2 = h.payload_max.2 := by rw [post.frame]
    obtain ⟨pAfter, hpa_run, hpa_val⟩ :=
      IpLayerPmtu.payload_max6_native mem out updated post.view dst
    by_cases hlt : mtu.val < IpLayerPmtu.activeEstimate6 h entries h.now dst
    · obtain ⟨hhas, htbl⟩ := post.lowered hlt
      have hidx_lt : dst.val % h.path_mtu_entries.2.val <
          (entries.val.take h.path_mtu_entries.2.val).length := by
        rw [List.length_take_of_le view.fits]
        exact Nat.mod_lt _ active
      have hestLe : IpLayerPmtu.activeEstimate6 h entries h.now dst ≤ h.config.mtu.val := by
        unfold IpLayerPmtu.activeEstimate6
        dsimp only
        split
        · rename_i hlive
          exact (tableOk _ (IpLayerPmtu.slot_mem hidx_lt) hlive.1).2
        · exact hmtu6Le
      have htableOk' : IpLayerPmtu.TableOk h.config.mtu.val (updated.val.take h.path_mtu_entries.2.val) := by
        rw [htbl]
        intro e he hne
        rcases List.mem_or_eq_of_mem_set he with hprev | rfl
        · exact tableOk e hprev hne
        · exact ⟨Nat.le_trans (Nat.min_le_right _ _) hge, Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hestLe)⟩
      have hle_pay : pAfter.val ≤ pBefore.val := by
        rw [hcountSame, hnowSame, hexpSame, hpaySame, htbl,
          IpLayerPmtu.slot_set_self _ hidx_lt ⟨mtu, h.now⟩] at hpa_val
        have hholdsAfter : IpLayerPmtu.holds6Spec ⟨mtu, h.now⟩ h.now h.config.path_mtu_expiry_ms.2 :=
          ⟨by dsimp only; omega, by simp [hexp]⟩
        rw [ite_eq_left hholdsAfter] at hpa_val
        dsimp only at hpa_val
        rw [hpa_val, hpb_val]
        by_cases hlive : IpLayerPmtu.holds6Spec
            (IpLayerPmtu.slot (entries.val.take h.path_mtu_entries.2.val)
              (dst.val % h.path_mtu_entries.2.val)) h.now h.config.path_mtu_expiry_ms.2
        · rw [ite_eq_left hlive]
          have hlt' : mtu.val < (IpLayerPmtu.slot (entries.val.take h.path_mtu_entries.2.val)
              (dst.val % h.path_mtu_entries.2.val)).mtu.val := by
            unfold IpLayerPmtu.activeEstimate6 at hlt
            simpa [hlive] using hlt
          omega
        · rw [ite_eq_right hlive]
          exact Nat.min_le_right _ _
      refine ⟨out, updated, post.run, post.frame, post.view, htableOk',
        fun _ _ => ⟨hhas, htbl⟩, post.other_slots,
        fun hdisj => by rcases hdisj with hz | hge' <;> omega,
        pBefore, pAfter, hpb_run, hpa_run, hle_pay⟩
    · have hgeEst : IpLayerPmtu.activeEstimate6 h entries h.now dst ≤ mtu.val := Nat.le_of_not_gt hlt
      obtain ⟨hout, _⟩ := post.unchanged hgeEst
      have hrun := post.run
      rw [hout] at hrun
      exact ⟨h, entries, hrun, rfl, view, tableOk,
        fun _ hlt' => absurd hlt' hlt, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
        pBefore, pBefore, hpb_run, hpb_run, Nat.le_refl _⟩

end IpLayerV6
