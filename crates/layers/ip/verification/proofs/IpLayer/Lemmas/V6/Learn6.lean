import IpLayer.Lemmas.V6.TooBig
import IpLayer.Inv.IpInv

/-! # Learning the IPv6 path size from a transport or from an Echo Reply quote -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerPathReport

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Forgetting expired IPv6 records keeps the table's bounds. -/
theorem tableOk_held6 {mtu now : Nat} {expiry : U64} {t : List Pmtu6}
    (ok : IpLayerPmtu.TableOk mtu t) : IpLayerPmtu.TableOk mtu (IpLayerPmtu.held6 now expiry t) := by
  intro e he hne
  simp only [IpLayerPmtu.held6, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  split at hne
  · rw [ite_eq_left (by assumption)]
    exact ok x hx hne
  · exact absurd rfl hne

/-- A record that holds at `now` written into a table, read at `now`, is the written record. -/
theorem held6_set {now : Nat} {expiry : U64} (t : List Pmtu6) (i : Nat) (x : Pmtu6)
    (hx : x.mtu.val ≠ 0 ∧ now - x.too_big_at.val < expiry.val) :
    IpLayerPmtu.held6 now expiry (t.set i x) = (IpLayerPmtu.held6 now expiry t).set i x := by
  simp only [IpLayerPmtu.held6, List.map_set, ite_eq_left hx]

/-- The two path tables still agree. No route or other host field changes. -/
def Learned6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (next : HostPaths) : Prop :=
  out = { h with pmtu6 := out.pmtu6, has_pmtu6 := out.has_pmtu6 } ∧
  next = { q.paths with paths := next.paths } ∧
  IpLayerPmtu.PmtuShape h.config.mtu.val next.paths ∧
  Pmtu6Related mem out q.pmtu6Slots h.config.mtu.val q.aged next.paths

/-- The report is for an IPv6 destination. Only a decrease writes an entry. -/
theorem learn6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (cfg : HostConfig)
    (laws : MemLaws mem) (aged : q.aged = h.now.val)
    (cache : Pmtu6Related mem h q.pmtu6Slots h.config.mtu.val q.aged q.paths.paths)
    (hmtuHi : h.config.mtu.val ≤ 65535) (hexp6 : 0 < h.config.path_mtu_expiry_ms.2.val)
    (hdisc : cfg.discover6 = true) (hpath : cfg.pmtuPath6 = Whole.pmtuPath6For q.pmtu6Slots)
    (floor : min h.config.mtu.val 1280 ≤ cfg.mtu6) (bounded : cfg.mtu6 ≤ h.config.mtu.val)
    (positive : 0 < cfg.mtu6) (hmtu6 : cfg.mtu6 = IpLayerPmtu.hostMtu6 h)
    (k : PathKey) (dst : U128) (hk6 : k.ipv6 = true) (hkd : k.destination = natBytes 16 dst.val)
    (mtu : U32) (hge_v : 1280 ≤ mtu.val) :
    ∃ out next, Host.too_big6 mem h h.now dst mtu = ok out ∧ Learned6 mem h q out next ∧
      if mtu.val < q.paths.estimate cfg k then
        cachedTooBig6 q.pmtu6Slots cfg q.paths h.now.val k mtu.val true next
      else next = q.paths := by
  have orig := cache
  obtain ⟨entries, view, sameCount, records, bounds⟩ := cache
  rw [sameCount, aged] at records
  rw [sameCount] at bounds
  set count := h.path_mtu_entries.2.val with hcount
  set expiry := h.config.path_mtu_expiry_ms.2 with hexpiry
  set tbl := entries.val.take count with htbl
  set tH := IpLayerPmtu.held6 h.now.val expiry tbl with htH
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths tH := records
  have hlenTbl : tbl.length = count := by
    rw [htbl, List.length_take, Nat.min_eq_left view.fits]
  have size' : tH.length = q.pmtu6Slots := by
    rw [htH, IpLayerPmtu.held6_length, hlenTbl, sameCount]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := h.path_mtu_entries.2.hBounds
    rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  have hslotOf : IpLayerPmtu.slotOf q.pmtu6Slots k.destination = dst.val % count := by
    rw [hkd, IpLayerPmtu.slotOf_natBytes _ _ (by have := dst.hmax; simpa using this), sameCount]
  -- The path's estimate is the native active estimate.
  have hest : 0 < count → q.paths.estimate cfg k = IpLayerPmtu.activeEstimate6 h entries h.now dst := by
    intro hpos
    have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hpos
    rw [(IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1, hslotOf]
    have hsl := IpLayerPmtu.slot_held6 h.now expiry tbl (dst.val % count)
    change IpLayerPmtu.slot tH (dst.val % count) = _ at hsl
    rw [hsl]
    unfold IpLayerPmtu.activeEstimate6
    dsimp only
    by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot tbl (dst.val % count)) h.now expiry
    · simp only [holds, ↓reduceIte, holds.1]
      exact (ite_eq_left holds).symm
    · simp only [holds, ↓reduceIte]
      refine Eq.trans ?_ (ite_eq_right holds).symm
      simpa [IpLayerPmtu.none6] using hmtu6

  have hmtu32 : h.config.mtu.val < 2 ^ 32 := by omega
  obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, -, hkeep, -⟩ :=
    host_too_big6_spec mem laws h dst mtu hmtu32 (hmtu6 ▸ bounded) hge_v hexp6 entries view bounds
  by_cases hlt : 0 < count ∧ mtu.val < IpLayerPmtu.activeEstimate6 h entries h.now dst
  · obtain ⟨_, htake⟩ := hlow hlt.1 hlt.2
    obtain ⟨p6, b6, rfl⟩ : ∃ p b, out = { h with pmtu6 := p, has_pmtu6 := b } := ⟨_, _, hframe⟩
    let x : Pmtu6 := ⟨mtu, h.now⟩
    have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hlt.1
    have hestLt : mtu.val < q.paths.estimate cfg k := by rw [hest hlt.1]; exact hlt.2
    have hE := (IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1
    obtain ⟨hrecv, hok'⟩ := IpLayerPmtu.too_big6_received_effective cfg hpath hdisc floor bounded
      positive size' hpos' width records' (tableOk_held6 bounds) hk6 h.now mtu hge_v mtu
      (by rw [← hE]; omega) true
    let P : HostPaths :=
      { q.paths with paths := IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) }
    have hx : x.mtu.val ≠ 0 ∧ h.now.val - x.too_big_at.val < expiry.val :=
      ⟨by show mtu.val ≠ 0; omega, by show h.now.val - h.now.val < expiry.val; omega⟩
    refine ⟨_, P, htb_run, ⟨rfl, rfl, IpLayerPmtu.shape_of_table hok', updated, view', sameCount, ?_, ?_⟩, ?_⟩
    · show IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) =
        IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged expiry (updated.val.take q.pmtu6Slots))
      rw [hslotOf, sameCount, htake, aged, held6_set _ _ _ hx]
    · rw [sameCount]; exact tbl'
    · rw [ite_eq_left hestLt, cachedTooBig6, ite_eq_right (by omega)]
      exact hrecv
  · have disj : count = 0 ∨ IpLayerPmtu.activeEstimate6 h entries h.now dst ≤ mtu.val := by
      by_cases hz : count = 0
      · exact .inl hz
      · exact .inr (Nat.le_of_not_gt (fun lt => hlt ⟨Nat.pos_of_ne_zero hz, lt⟩))
    obtain ⟨hout, -⟩ := hkeep disj
    rw [hout] at htb_run
    have shape := IpLayerPmtu.shape_of_table (tableOk_held6 (now := h.now.val) (expiry := expiry) bounds)
    refine ⟨h, q.paths, htb_run, ⟨rfl, rfl, by rw [records]; exact shape, orig⟩, ?_⟩
    split
    · unfold cachedTooBig6
      rw [ite_eq_left (by rw [sameCount]; by_contra nz; rename_i lt; rw [hest (Nat.pos_of_ne_zero nz)] at lt; exact hlt ⟨Nat.pos_of_ne_zero nz, lt⟩)]
    · rfl

/-- A cache update preserves the host invariant. -/
theorem Learned6.inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {paths : HostPaths}
    (learned : Learned6 mem s.host q out paths) (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 { s with host := out } { q with paths } := by
    obtain ⟨frame, same, shape, cache⟩ := learned
    obtain ⟨p6, b6, rfl⟩ : ∃ p b, out = { s.host with pmtu6 := p, has_pmtu6 := b } := ⟨_, _, frame⟩
    obtain ⟨es, rfl⟩ : ∃ es, paths = { q.paths with paths := es } := ⟨_, same⟩
    rw [hinv.cfgEq] at shape cache
    refine IpInvFrame.inv_frame hinv [.pmtu6, .hasPmtu6] [.paths] (by ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case paths =>
      obtain ⟨failed, _, routes, redirect⟩ := hinv.paths
      exact ⟨failed, shape, routes, redirect⟩
    case pmtu => exact cache

end IpLayerPathReport
