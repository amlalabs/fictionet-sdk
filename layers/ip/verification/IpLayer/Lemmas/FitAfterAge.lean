import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # A frame that fits its path still fits once the estimates are aged

`Whole.Ev.age` only forgets learned IPv6 estimates, so the estimate of a path
afterwards is the one before or the path's first-hop MTU: a frame within
both the link MTU and the path's send limit before is within them after
(`fit_after_age`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Slot `i` of the entries `t` as they stand at a time `now` given as a number. -/
theorem slot_held6_nat (now : Nat) (expiry : U64) (t : List Pmtu6) (i : Nat) :
    IpLayerPmtu.slot (IpLayerPmtu.held6 now expiry t) i =
      if (IpLayerPmtu.slot t i).mtu.val ≠ 0 ∧ now - (IpLayerPmtu.slot t i).too_big_at.val < expiry.val
      then IpLayerPmtu.slot t i else IpLayerPmtu.none6 := by
  unfold IpLayerPmtu.slot IpLayerPmtu.held6
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[i]? with
  | none => simp [IpLayerPmtu.none6]
  | some e => simp only [Option.map_some, Option.getD_some]

/-- **A frame that fits its path fits it after the estimates are aged.** Two states `q` and `qa`
related to the same host, `qa` aged no earlier and differing from `q` in its paths only in the
records: an IPv6 path's limit in `qa` is the one in `q` or the first-hop MTU. -/
theorem fit_after_age
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q qa : Whole.State}
    (hinvA : IpInv mem c e4 e6 g4 g6 s q) (hinvB : IpInv mem c e4 e6 g4 g6 s qa)
    (hab : q.aged ≤ qa.aged)
    (hcfg : qa.cfg6 (hostOf c e4 e6 g4 g6) = q.cfg6 (hostOf c e4 e6 g4 g6))
    (hrest : qa.paths = { q.paths with paths := qa.paths.paths })
    (hslots : qa.pmtu6Slots = q.pmtu6Slots)
    {k : PathKey} (hk : k.ipv6 = true) {n : Nat}
    (hfit : n ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k)) :
    n ≤ min (qa.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (qa.paths.sendLimit (qa.cfg6 (hostOf c e4 e6 g4 g6)) k) := by
  rw [hcfg]
  obtain ⟨eA, viewA, cntA, recA, -⟩ := hinvA.pmtu
  obtain ⟨eB, viewB, cntB, recB, -⟩ := hinvB.pmtu
  have heq : eB = eA := by
    have h2 := viewB.read
    rw [viewA.read] at h2
    rw [Result.ok.injEq] at h2
    exact h2.symm
  subst heq
  rw [hslots] at recB
  set tbl := eB.val.take q.pmtu6Slots with htbl
  by_cases hpos : q.pmtu6Slots = 0
  · have hnil : tbl = [] := by rw [htbl, hpos, List.take_zero]
    have hA : q.paths.paths = [] := by
      rw [recA, hnil]
      simp [IpLayerPmtu.held6, IpLayerPmtu.pmtuPaths, IpLayerPmtu.pmtuPathsFrom]
    have hB : qa.paths.paths = [] := by
      rw [recB, hnil]
      simp [IpLayerPmtu.held6, IpLayerPmtu.pmtuPaths, IpLayerPmtu.pmtuPathsFrom]
    have hsame : qa.paths = q.paths :=
      calc qa.paths = { q.paths with paths := qa.paths.paths } := hrest
        _ = { q.paths with paths := q.paths.paths } := by rw [hB, hA]
        _ = q.paths := rfl
    rw [hsame]
    exact hfit
  · have hposQ : 0 < q.pmtu6Slots := Nat.pos_of_ne_zero hpos
    have hlenT : tbl.length = q.pmtu6Slots := by
      rw [htbl, List.length_take, cntA, Nat.min_eq_left viewA.fits]
    have width : q.pmtu6Slots ≤ 256 ^ 16 := by
      have hv := s.host.path_mtu_entries.2.hBounds
      rw [cntA]
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
    have hpath := cfg6_pmtuPath6 c e4 e6 g4 g6 q
    have hdisc : (q.cfg6 (hostOf c e4 e6 g4 g6)).discover6 = true := rfl
    have sizeA : (IpLayerPmtu.held6 q.aged s.host.config.path_mtu_expiry_ms.2 tbl).length = q.pmtu6Slots := by
      rw [IpLayerPmtu.held6_length, hlenT]
    have sizeB : (IpLayerPmtu.held6 qa.aged s.host.config.path_mtu_expiry_ms.2 tbl).length = q.pmtu6Slots := by
      rw [IpLayerPmtu.held6_length, hlenT]
    obtain ⟨estA, slA⟩ := IpLayerPmtu.estimate_entry _ hpath hdisc sizeA hposQ width recA hk
    obtain ⟨estB, slB⟩ := IpLayerPmtu.estimate_entry _ hpath hdisc sizeB hposQ width recB hk
    rw [slA, estA, slot_held6_nat] at hfit
    rw [slB, estB, slot_held6_nat]
    generalize IpLayerPmtu.slot tbl (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) = x at hfit ⊢
    simp only [IpLayerPmtu.none6] at hfit ⊢
    split_ifs at hfit ⊢ <;> first | omega | (simp_all <;> omega)
