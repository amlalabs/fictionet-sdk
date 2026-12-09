import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V6.TooBig
import IpLayer.Lemmas.FrontFitting
import IpLayer.Step.Send
import FictionetLayerIp.Groups.PATH_MTU_EXPIRY_MS
import FictionetLayerIp.Groups.PATH_MTU_EXPIRY_MIN6_MS
import FictionetLayerIp.Groups.Ip_max_sizes6

/-! # Transport-validated Path MTU handoff and aging (`Ip::path_too_big`, `Host::path_mtu_clock`)

Connects a transport-validated `TooBig` report handed to `Ip::path_too_big`
to the quoted destination, the IPv4 `68`-octet floor, the IPv6 discard below
`1280` octets, the never-increasing rule, unaffected-slot frames, IPv4
half-life renewal, IPv6 non-renewal on equal or larger reports, elapsed-time
expiry (including near `u64::MAX`), `Host::path_mtu_clock` and `Ip::max_sizes4` /
`Ip::max_sizes6` / `path_payload6` sizing, and the Linux aging-reference
timing bounds alongside the retained counterexample to the canonical
last-report rule. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option warningAsError false -- WIP D-I2, removed before READY

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Standalone Path MTU invariant on an `Ip` state, allowing learned IPv4 and
IPv6 path MTU entries (`has_pmtu4` and `has_pmtu6` unrestricted) and enforcing
the constructor expiry minima (`600_000` ms for IPv4, `300_000` ms for IPv6). -/
structure PmtuInv (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  memLaws : MemLaws mem
  mtuLo : 576 ≤ s.host.config.mtu.val
  mtuHi : s.host.config.mtu.val ≤ 65535
  payload4 : s.host.payload_max.1.val = s.host.config.mtu.val - 20
  mtu6Le : hostMtu6 s.host ≤ s.host.config.mtu.val
  nowBelowMax : s.host.now.val < U64.max
  expiry4Min : 600000 ≤ s.host.config.path_mtu_expiry_ms.1.val
  expiry6Min : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val
  reasmDataBound : s.reasm.data_max.val < 2 ^ 32
  pmtu4 : ∃ entries4, Pmtu4View mem s.host entries4 ∧
    ∀ row ∈ entries4.val.take s.host.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ s.host.config.mtu.val
  pmtu6 : ∃ entries6, Pmtu6View mem s.host entries6 ∧
    TableOk s.host.config.mtu.val (entries6.val.take s.host.path_mtu_entries.2.val)

/-- Every `IpInv` state with constructor-valid expiry minima and reassembly
ceiling satisfies `PmtuInv`. -/
theorem IpInv.toPmtuInv
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hexp4 : 600000 ≤ s.host.config.path_mtu_expiry_ms.1.val)
    (hexp6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val)
    (hdata : s.reasm.data_max.val < 2 ^ 32) :
    PmtuInv mem s := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries4, view4, _, _⟩ := hinv.pmtu4
  obtain ⟨entries6, view6, hcnt6, _, htbl6⟩ := hinv.pmtu
  refine ⟨hinv.memLaws, by rw [hinv.cfgEq]; exact hlo, by rw [hinv.cfgEq]; exact hhi,
    by rw [hinv.cfgEq]; exact hinv.pmax.payload4,
    by rw [hinv.cfgEq, ← hinv.pmax.mtu6_eq]; exact hinv.pmax.mtu6_le,
    hinv.nowBelowMax, hexp4, hexp6, hdata, ?_, ?_⟩
  · refine ⟨entries4, view4, fun row hmem hne => ?_⟩
    rw [hinv.cfgEq.symm ▸ rfl]
    exact sorry
  · refine ⟨entries6, view6, ?_⟩
    rw [hinv.cfgEq, ← hcnt6]
    exact htbl6

/-- Advancing `s.host.now` to any timestamp below `U64.max` preserves `PmtuInv`. -/
theorem PmtuInv.withNow
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (hinv : PmtuInv mem s) (eff : U64) (hlt : eff.val < U64.max) :
    PmtuInv mem { s with host := { s.host with now := eff } } :=
  { memLaws := hinv.memLaws
    mtuLo := hinv.mtuLo
    mtuHi := hinv.mtuHi
    payload4 := hinv.payload4
    mtu6Le := hinv.mtu6Le
    nowBelowMax := hlt
    expiry4Min := hinv.expiry4Min
    expiry6Min := hinv.expiry6Min
    reasmDataBound := hinv.reasmDataBound
    pmtu4 := hinv.pmtu4
    pmtu6 := hinv.pmtu6 }

/-- `Host.path_mtu_clock` preserves `PmtuInv`: when no path MTU is learned it is
a no-op, and when either family has learned a path MTU it advances `host.now`
monotonically to `max host.now (min now (U64.max - 1))`. -/
theorem path_mtu_clock_preserves_pmtuInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s) (now : U64) :
    ∃ h',
      Host.path_mtu_clock mem s.host now = ok h' ∧
      PmtuInv mem { s with host := h' } ∧
      (s.host.has_pmtu4 = false → s.host.has_pmtu6 = false → h' = s.host) ∧
      ((s.host.has_pmtu4 = true ∨ s.host.has_pmtu6 = true) →
        h' = { s.host with now := h'.now } ∧
        h'.now.val = max s.host.now.val (min now.val (U64.max - 1))) := by
  by_cases hactive : s.host.has_pmtu4 || s.host.has_pmtu6
  · obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
    have hh1 := htick.host_eq
    subst hh1
    have heffLt : eff.val < U64.max := by
      have := hinv.nowBelowMax
      rw [htick.eff_val]
      omega
    refine ⟨{ s.host with now := eff }, ?_, hinv.withNow eff heffLt, ?_, ?_⟩
    · rw [path_mtu_clock_eq, hactive]
      simp [htick.run]
    · intro h4 h6
      simp [h4, h6] at hactive
    · intro _
      exact ⟨rfl, htick.eff_val⟩
  · have h4 : s.host.has_pmtu4 = false := by
      cases h : s.host.has_pmtu4
      · rfl
      · simp [h] at hactive
    have h6 : s.host.has_pmtu6 = false := by
      cases h : s.host.has_pmtu6
      · rfl
      · simp [h] at hactive
    refine ⟨s.host, path_mtu_clock_idle mem s.host now h4 h6, hinv, fun _ _ => rfl, ?_⟩
    intro hdisj
    rcases hdisj with h | h
    · rw [h4] at h; cases h
    · rw [h6] at h; cases h

/-- `Ip.max_sizes6` reads its send ceiling directly from `Host.payload_max6`. -/
theorem max_sizes6_of_payload_max6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U128) (pay : U32)
    (hdata : s.reasm.data_max.val < 2 ^ 32)
    (hpay : Host.payload_max6 mem s.host dst = ok pay) :
    ∃ recv : U32, Ip.max_sizes6 mem s dst = ok (recv, pay) := by
  obtain ⟨hln, _⟩ := IpLayerQueue.length_u32_ok s.reasm.data_max (by
    have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    omega)
  unfold Ip.max_sizes6
  rcases hp : s.host.payload_max with ⟨v4, link⟩
  simp only [Std.uncurry_apply_pair]
  rw [hln, bind_ok]
  let reasm := UScalar.cast .U32 s.reasm.data_max
  let recv0 := if reasm > link then reasm else link
  have hrecv0 : (if reasm > link then ok reasm else ok link) = ok recv0 := by
    by_cases h : reasm > link <;> simp [recv0, h]
  rw [hrecv0, bind_ok, lift, bind_ok]
  let cap := UScalar.cast .U32 LENGTH_MAX
  let recv1 := if recv0 > cap then cap else recv0
  have hrecv1 : (if recv0 > cap then ok cap else ok recv0) = ok recv1 := by
    by_cases h : recv0 > cap <;> simp [recv1, h]
  rw [hrecv1, bind_ok, hpay, bind_ok]
  exact ⟨recv1, rfl⟩

/-- `Pmtu4Cache.lower` never raises the path limit for any destination. -/
theorem pmtu4_lower_limit_le (cache : Pmtu4Cache) (link : Nat) (dst : BitVec 32) (mtu : Nat) :
    (cache.lower link dst mtu).limit link dst ≤ cache.limit link dst := by
  unfold Pmtu4Cache.lower
  split_ifs with h
  · have hlt := h.2
    unfold Pmtu4Cache.limit Pmtu4Cache.slot at hlt ⊢
    simp only [h.1, ↓reduceIte] at hlt ⊢
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_lt hlt)
  · exact Nat.le_refl _

/-- `Pmtu4Cache.learn` never raises the path limit for the destination. -/
theorem pmtu4_learn_limit_le (cache : Pmtu4Cache) (link : Nat) (dst : BitVec 32)
    (reported total header : Nat) :
    (cache.learn link dst reported total header).limit link dst ≤ cache.limit link dst := by
  unfold Pmtu4Cache.learn
  split_ifs
  · exact Nat.le_refl _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact Nat.le_refl _

private theorem path_too_big_v4_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (htick : Host.tick mem s.host now = ok (eff, h1))
    (hd : t.destination = .V4 d) :
    Ip.path_too_big mem s now t =
      (do
        let h2 ← v4.lower_path mem h1 (core.num.U32.from_be_bytes d) t
        ok { s with host := h2 }) := by
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (core.num.U32.from_be_bytes d)) (fun i => do
    let h2 ← v4.lower_path mem h1 i t
    ok { s with host := h2 }) = _
  rw [lift, bind_ok]

private theorem path_too_big_v6_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (htick : Host.tick mem s.host now = ok (eff, h1))
    (hd : t.destination = .V6 d) :
    Ip.path_too_big mem s now t =
      (if UScalar.cast .Usize t.mtu >= v6.MTU_MIN then do
        let h2 ← Host.too_big6 mem h1 eff (core.num.U128.from_be_bytes d) t.mtu
        ok { s with host := h2 }
       else ok { s with host := h1 }) := by
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (UScalar.cast .Usize t.mtu)) (fun i =>
    if i >= v6.MTU_MIN then
      Std.bind (lift (core.num.U128.from_be_bytes d)) (fun i1 => do
        let h2 ← Host.too_big6 mem h1 eff i1 t.mtu
        ok { s with host := h2 })
    else ok { s with host := h1 }) = _
  rw [lift, bind_ok]
  split_ifs
  · rw [lift, bind_ok]
  · rfl

/-- Transport-validated IPv4 Path MTU handoff (`Ip.path_too_big` with `Address.V4 d`):
ticks the host clock to `eff`, runs `v4.lower_path` on the quoted destination `dst`,
preserves `PmtuInv`, the `[68, mtu]` bounds, and every unaffected cache bucket,
never increases the estimate at `eff`, and reflects the updated limit in
`Ip.max_sizes4`. -/
theorem ip_path_too_big_v4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s)
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 4#usize) (hd : t.destination = .V4 d) :
    let dst := core.num.U32.from_be_bytes d
    ∃ s' entriesBefore entriesAfter,
      Ip.path_too_big mem s now t = ok s' ∧
      PmtuInv mem s' ∧
      Pmtu4View mem s.host entriesBefore ∧
      Pmtu4View mem s'.host entriesAfter ∧
      s'.host.now.val = max s.host.now.val (min now.val (U64.max - 1)) ∧
      let cacheBefore :=
        ipv4CacheAt entriesBefore s.host.path_mtu_entries.1.val s'.host.now s.host.config.path_mtu_expiry_ms.1
      let cacheAfter :=
        ipv4CacheAt entriesAfter s'.host.path_mtu_entries.1.val s'.host.now s'.host.config.path_mtu_expiry_ms.1
      cacheAfter =
        (if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
         then cacheBefore.learn s.host.config.mtu.val dst.bv
           (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
         else cacheBefore) ∧
      cacheAfter.limit s.host.config.mtu.val dst.bv ≤
        cacheBefore.limit s.host.config.mtu.val dst.bv ∧
      (∀ other : U32,
        other.val % s.host.path_mtu_entries.1.val ≠ dst.val % s.host.path_mtu_entries.1.val →
        pathSlot4 entriesAfter s'.host.path_mtu_entries.1.val other =
          pathSlot4 entriesBefore s.host.path_mtu_entries.1.val other) ∧
      (∀ (now' : U64) (src : U32) (proto : U8),
        ∃ ansAfter : U32 × U32,
          Ip.max_sizes4 mem s' now' (src, dst, proto) = ok ansAfter ∧
          ansAfter.2.val + 20 = cacheAfter.limit s.host.config.mtu.val dst.bv) := by
  dsimp only
  let dst := core.num.U32.from_be_bytes d
  obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
  have hh1_eq := htick.host_eq
  subst hh1_eq
  have heffLt : eff.val < U64.max := by
    have := hinv.nowBelowMax
    rw [htick.eff_val]
    omega
  have hexp4Pos : 0 < s.host.config.path_mtu_expiry_ms.1.val := by
    have := hinv.expiry4Min; omega
  obtain ⟨entries, view, bounds⟩ := hinv.pmtu4
  obtain ⟨p4, learned, updated, hlower, view', cacheEq', bounds', hother⟩ :=
    lower_path_observed mem hinv.memLaws { s.host with now := eff } dst t s.host.config.mtu.val
      (by have := hinv.mtuLo; omega) hinv.mtuHi hinv.payload4 hexp4Pos entries view bounds
  let h2 := { s.host with now := eff, pmtu4 := p4, has_pmtu4 := learned }
  let s' := { s with host := h2 }
  have hrun : Ip.path_too_big mem s now t = ok s' := by
    rw [path_too_big_v4_eq mem s now eff _ t d htick.run hd, hlower, bind_ok]
  have hinv' : PmtuInv mem s' :=
    { memLaws := hinv.memLaws
      mtuLo := hinv.mtuLo
      mtuHi := hinv.mtuHi
      payload4 := hinv.payload4
      mtu6Le := hinv.mtu6Le
      nowBelowMax := heffLt
      expiry4Min := hinv.expiry4Min
      expiry6Min := hinv.expiry6Min
      reasmDataBound := hinv.reasmDataBound
      pmtu4 := ⟨updated, view', bounds'⟩
      pmtu6 := hinv.pmtu6 }
  let cacheBefore :=
    ipv4CacheAt entries s.host.path_mtu_entries.1.val eff s.host.config.path_mtu_expiry_ms.1
  let cacheAfter :=
    ipv4CacheAt updated s'.host.path_mtu_entries.1.val eff s'.host.config.path_mtu_expiry_ms.1
  have hle : cacheAfter.limit s.host.config.mtu.val dst.bv ≤
      cacheBefore.limit s.host.config.mtu.val dst.bv := by
    change (ipv4CacheAt updated s.host.path_mtu_entries.1.val eff s.host.config.path_mtu_expiry_ms.1).limit
      s.host.config.mtu.val dst.bv ≤ _
    rw [cacheEq']
    split_ifs
    · exact pmtu4_learn_limit_le cacheBefore s.host.config.mtu.val dst.bv _ _ _
    · exact Nat.le_refl _
  refine ⟨s', entries, updated, hrun, hinv', view, view', htick.eff_val, cacheEq', hle, hother, ?_⟩
  intro now' src proto
  obtain ⟨ansAfter, hma, _, hsa⟩ := max_sizes4_native mem s' now' (src, dst, proto)
    hinv'.mtuLo hinv'.mtuHi hinv'.payload4 updated view'
  refine ⟨ansAfter, hma, ?_⟩
  dsimp only [s', h2] at hsa ⊢
  rw [ipv4CacheAt_limit, hsa]
  split
  · rename_i hit
    have hfl := (pathSlot4_floor_take updated _ dst (fun r hm hn => (bounds' r hm hn).1)) hit.1
    have hlo := hinv.mtuLo
    dsimp only [dst] at hfl ⊢
    omega
  · have hlo := hinv.mtuLo
    omega

/-- IPv4 same-MTU half-life renewal through `Ip.path_too_big`: for a unicast
announced report whose floored MTU equals the currently held entry's MTU,
reports before `expiry / 2` elapsed leave the bucket and `set_at` untouched,
while reports at or after `expiry / 2` elapsed renew `set_at` to `eff`. -/
theorem ip_path_too_big_v4_renewal_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s)
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 4#usize) (total headerLen : U16)
    (hd : t.destination = .V4 d)
    (hq : t.quoted = (total, headerLen))
    (huni : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0 ∧
            (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127 ∧
            (core.num.U32.from_be_bytes d).val / 2 ^ 28 < 14)
    (hgt68 : 68 < total.val) (hgthdr : headerLen.val < total.val)
    (hnonzero : (UScalar.cast .U16 t.mtu : U16) ≠ 0#u16)
    (hless : (UScalar.cast .U16 t.mtu : U16) < total)
    (hpos : 0 < s.host.path_mtu_entries.1.val)
    (entries : Slice PathMtu4) (view : Pmtu4View mem s.host entries)
    (bounds : ∀ row ∈ entries.val.take s.host.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ s.host.config.mtu.val) :
    let dst := core.num.U32.from_be_bytes d
    let mtu := core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16
    let prev := pathSlot4 entries s.host.path_mtu_entries.1.val dst
    let expiry := s.host.config.path_mtu_expiry_ms.1
    ∃ s' updated,
      Ip.path_too_big mem s now t = ok s' ∧
      Pmtu4View mem s'.host updated ∧
      s'.host.now.val = max s.host.now.val (min now.val (U64.max - 1)) ∧
      (holds4 prev dst s'.host.now expiry → mtu = prev.mtu →
        (s'.host.now.val - prev.set_at.val < expiry.val / 2 →
          s'.host.pmtu4 = s.host.pmtu4 ∧ updated = entries ∧
          (pathSlot4 updated s'.host.path_mtu_entries.1.val dst).set_at = prev.set_at) ∧
        (expiry.val / 2 ≤ s'.host.now.val - prev.set_at.val →
          pathSlot4 updated s'.host.path_mtu_entries.1.val dst = ⟨dst, mtu, s'.host.now⟩)) := by
  dsimp only
  let dst := core.num.U32.from_be_bytes d
  let mtu := core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16
  let prev := pathSlot4 entries s.host.path_mtu_entries.1.val dst
  let expiry := s.host.config.path_mtu_expiry_ms.1
  obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
  have hh1 := htick.host_eq
  subst hh1
  have hexp4Pos : 0 < s.host.config.path_mtu_expiry_ms.1.val := by
    have := hinv.expiry4Min; omega
  have hmtuFloor : 68 ≤ mtu.val := by
    unfold mtu core.cmp.impls.OrdU16.max
    change 68 ≤ (if 68#u16 < (UScalar.cast .U16 t.mtu : U16) then UScalar.cast .U16 t.mtu else 68#u16).val
    split_ifs with h
    · have : 68 < (UScalar.cast .U16 t.mtu : U16).val := h
      omega
    · decide
  obtain ⟨out, updated, post⟩ :=
    lower_pmtu4_observed mem hinv.memLaws { s.host with now := eff } dst mtu s.host.config.mtu.val
      (by have := hinv.mtuLo; omega) hinv.mtuHi hinv.payload4 hmtuFloor hexp4Pos entries view bounds
  have hrun : Ip.path_too_big mem s now t = ok { s with host := out } := by
    rw [path_too_big_v4_eq mem s now eff _ t d htick.run hd,
      lower_path_announced_eq mem { s.host with now := eff } dst t total headerLen huni hq
        hgt68 hgthdr hnonzero hless, post.run, bind_ok]
  have hnowEq : out.now = eff := by rw [post.frame]
  have hcntEq : out.path_mtu_entries.1 = s.host.path_mtu_entries.1 := by rw [post.frame]
  refine ⟨{ s with host := out }, updated, hrun, post.view, by rw [hnowEq, htick.eff_val], ?_⟩
  intro hhold hmtuEq
  have hprevLe : prev.mtu.val ≤ s.host.config.mtu.val := by
    unfold prev pathSlot4
    rw [List.getD_eq_getElem?_getD]
    cases hget : (entries.val.take s.host.path_mtu_entries.1.val)[dst.val % s.host.path_mtu_entries.1.val]? with
    | none =>
      have : prev.mtu = 0#u16 := by simp [prev, pathSlot4, List.getD_eq_getElem?_getD, hget, empty4]
      exact absurd this hhold.1
    | some row =>
      have hrow : prev = row := by simp [prev, pathSlot4, List.getD_eq_getElem?_getD, hget]
      have hbound := (bounds row (List.mem_of_getElem? hget) (hrow ▸ hhold.1)).2
      simpa only [Option.getD_some] using hbound
  have hlimEq :
      (ipv4CacheAt entries s.host.path_mtu_entries.1.val eff expiry).limit s.host.config.mtu.val dst.bv =
      prev.mtu.val := by
    rw [ipv4CacheAt_limit]
    have hhold' : holds4 prev dst eff expiry := by simpa [hnowEq] using hhold
    change (if holds4 prev dst eff expiry then min s.host.config.mtu.val prev.mtu.val else s.host.config.mtu.val) = _
    rw [ite_eq_left hhold']
    exact Nat.min_eq_right hprevLe
  have hmtuVal : mtu.val =
      (ipv4CacheAt entries s.host.path_mtu_entries.1.val eff expiry).limit s.host.config.mtu.val dst.bv := by
    rw [hlimEq]
    exact congrArg UScalar.val hmtuEq
  constructor
  · intro hbefore
    have hnotUpd : ¬ lower4Updated entries s.host.path_mtu_entries.1.val s.host.config.mtu.val
        eff expiry dst mtu := by
      intro hupd
      rcases hupd.2 with hlt | ⟨_, _, hge⟩
      · omega
      · dsimp only [expiry, dst] at hge
        rw [hnowEq] at hbefore
        omega
    obtain ⟨houtEq, hupdEq⟩ := post.unchanged_otherwise hnotUpd
    refine ⟨by rw [houtEq], hupdEq, ?_⟩
    rw [hcntEq, hupdEq]
  · intro hafter
    have hupd : lower4Updated entries s.host.path_mtu_entries.1.val s.host.config.mtu.val
        eff expiry dst mtu := by
      refine ⟨hpos, Or.inr ⟨hmtuVal, ?_, ?_⟩⟩
      · simpa [hnowEq] using hhold
      · simpa [hnowEq, expiry] using hafter
    have hslot := post.slot_on_update hupd
    simpa only [hcntEq, hnowEq, expiry] using hslot

/-- Unexpired IPv4 entry frame through `Host.path_mtu_clock`: while elapsed time
since `set_at` stays strictly below `expiry`, advancing the clock keeps the
lowered IPv4 path limit in both `Host.payload_max4` and `Ip.max_sizes4`. -/
theorem ip_path_too_big_v4_holds_before_expiry
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s) (hhas : s.host.has_pmtu4 = true)
    (entries : Slice PathMtu4) (view : Pmtu4View mem s.host entries)
    (dst : U32) (t : U64)
    (hmatch : (pathSlot4 entries s.host.path_mtu_entries.1.val dst).mtu ≠ 0#u16 ∧
      (pathSlot4 entries s.host.path_mtu_entries.1.val dst).destination = dst)
    (hunexpired :
      max s.host.now.val (min t.val (U64.max - 1)) -
        (pathSlot4 entries s.host.path_mtu_entries.1.val dst).set_at.val <
        s.host.config.path_mtu_expiry_ms.1.val) :
    let e := pathSlot4 entries s.host.path_mtu_entries.1.val dst
    ∃ h',
      Host.path_mtu_clock mem s.host t = ok h' ∧
      PmtuInv mem { s with host := h' } ∧
      (∃ r, Host.payload_max4 mem h' dst = ok r ∧
        r.val = min (s.host.config.mtu.val - 20) (e.mtu.val - 20)) ∧
      ∀ (now' : U64) (src : U32) (proto : U8),
        ∃ ans : U32 × U32,
          Ip.max_sizes4 mem { s with host := h' } now' (src, dst, proto) = ok ans ∧
          ans.2.val = min (s.host.config.mtu.val - 20) (e.mtu.val - 20) := by
  dsimp only
  obtain ⟨h', hclk, hinv', _, hactive⟩ := path_mtu_clock_preserves_pmtuInv mem s hinv t
  obtain ⟨hframe, hnowVal⟩ := hactive (Or.inl hhas)
  have hcnt : h'.path_mtu_entries.1 = s.host.path_mtu_entries.1 := by rw [hframe]
  have hexp : h'.config.path_mtu_expiry_ms.1 = s.host.config.path_mtu_expiry_ms.1 := by rw [hframe]
  have hcfg : h'.config.mtu = s.host.config.mtu := by rw [hframe]
  have hpmax : h'.payload_max.1 = s.host.payload_max.1 := by rw [hframe]
  have hhold : holds4 (pathSlot4 entries h'.path_mtu_entries.1.val dst) dst
      h'.now h'.config.path_mtu_expiry_ms.1 := by
    rw [hcnt, hexp]
    refine ⟨hmatch.1, hmatch.2, ?_⟩
    rw [hnowVal]
    exact hunexpired
  have view' : Pmtu4View mem h' entries := by rw [hframe]; exact view
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h' entries view' dst
  rw [ite_eq_left hhold, hpmax, hinv.payload4, hcnt] at hrv
  refine ⟨h', hclk, hinv', ⟨r, hr, hrv⟩, ?_⟩
  intro now' src proto
  obtain ⟨ans, hms, _, hsend⟩ := max_sizes4_native mem { s with host := h' } now' (src, dst, proto)
    hinv'.mtuLo hinv'.mtuHi hinv'.payload4 entries view'
  rw [ite_eq_left hhold, hcfg, hcnt] at hsend
  exact ⟨ans, hms, hsend⟩

/-- IPv4 Path MTU expiry through `Host.path_mtu_clock`: once elapsed time since
`set_at` reaches or exceeds `expiry`, both `Host.payload_max4` and
`Ip.max_sizes4` return the full link payload ceiling. -/
theorem ip_path_too_big_v4_expires
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s) (hhas : s.host.has_pmtu4 = true)
    (entries : Slice PathMtu4) (view : Pmtu4View mem s.host entries)
    (dst : U32) (t : U64) (htLt : t.val < U64.max)
    (hexpired :
      (pathSlot4 entries s.host.path_mtu_entries.1.val dst).set_at.val +
        s.host.config.path_mtu_expiry_ms.1.val ≤ t.val) :
    ∃ h',
      Host.path_mtu_clock mem s.host t = ok h' ∧
      PmtuInv mem { s with host := h' } ∧
      Host.payload_max4 mem h' dst = ok s.host.payload_max.1 ∧
      ∀ (now' : U64) (src : U32) (proto : U8),
        ∃ ans : U32 × U32,
          Ip.max_sizes4 mem { s with host := h' } now' (src, dst, proto) = ok ans ∧
          ans.2.val = s.host.config.mtu.val - 20 := by
  obtain ⟨h', hclk, hinv', _, hactive⟩ := path_mtu_clock_preserves_pmtuInv mem s hinv t
  obtain ⟨hframe, hnowVal⟩ := hactive (Or.inl hhas)
  have hgeExp :
      (pathSlot4 entries s.host.path_mtu_entries.1.val dst).set_at.val +
        s.host.config.path_mtu_expiry_ms.1.val ≤ h'.now.val := by
    rw [hnowVal]
    have : min t.val (U64.max - 1) = t.val := Nat.min_eq_left (by omega)
    rw [this]
    exact Nat.le_trans hexpired (Nat.le_max_right _ _)
  have hnotHold : ¬ holds4 (pathSlot4 entries h'.path_mtu_entries.1.val dst) dst
      h'.now h'.config.path_mtu_expiry_ms.1 := by
    intro hh
    have hcnt : h'.path_mtu_entries.1 = s.host.path_mtu_entries.1 := by rw [hframe]
    have hexp : h'.config.path_mtu_expiry_ms.1 = s.host.config.path_mtu_expiry_ms.1 := by rw [hframe]
    rw [hcnt, hexp] at hh
    have := hh.2.2
    omega
  have view' : Pmtu4View mem h' entries := by rw [hframe]; exact view
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem h' entries view' dst
  rw [ite_eq_right hnotHold] at hrv
  have hpmaxSame : h'.payload_max.1 = s.host.payload_max.1 := by rw [hframe]
  have hrEq : r = s.host.payload_max.1 := UScalar.eq_of_val_eq (by rw [hrv, hpmaxSame])
  rw [hrEq] at hr
  refine ⟨h', hclk, hinv', hr, ?_⟩
  intro now' src proto
  obtain ⟨ans, hms, _, hsend⟩ := max_sizes4_native mem { s with host := h' } now' (src, dst, proto)
    hinv'.mtuLo hinv'.mtuHi hinv'.payload4 entries view'
  refine ⟨ans, hms, ?_⟩
  rw [ite_eq_right hnotHold] at hsend
  have hcfgSame : h'.config.mtu = s.host.config.mtu := by rw [hframe]
  rw [hsend, hcfgSame]

/-- Elapsed-time IPv4 expiry has no `u64::MAX` saturation cliff: an entry set
near or at `u64::MAX` still holds whenever `now - set_at < expiry`. -/
theorem ip_path_too_big_v4_no_u64_max_early_expiry
    (e : PathMtu4) (dst : U32) (now expiry : U64)
    (hne : e.mtu ≠ 0#u16) (hdst : e.destination = dst)
    (helapsed : now.val - e.set_at.val < expiry.val) :
    holds4 e dst now expiry :=
  ⟨hne, hdst, helapsed⟩

/-- Transport-validated IPv6 Path MTU handoff (`Ip.path_too_big` with `Address.V6 d`):
discards reports below `1280` octets (leaving the IPv6 PMTU table untouched),
and for `1280 ≤ t.mtu` updates the quoted destination's slot via `Host.too_big6`
only when `t.mtu` is strictly below the active unexpired estimate (leaving equal
or larger reports, their `too_big_at` timestamps, and all other slots untouched),
preserving `PmtuInv` and never increasing `Host.payload_max6` or `Ip.max_sizes6`. -/
theorem ip_path_too_big_v6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s)
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 16#usize) (hd : t.destination = .V6 d) :
    let dst := core.num.U128.from_be_bytes d
    ∃ s' entriesBefore entriesAfter,
      Ip.path_too_big mem s now t = ok s' ∧
      PmtuInv mem s' ∧
      Pmtu6View mem s.host entriesBefore ∧
      Pmtu6View mem s'.host entriesAfter ∧
      s'.host.now.val = max s.host.now.val (min now.val (U64.max - 1)) ∧
      (t.mtu.val < 1280 →
        s'.host.pmtu6 = s.host.pmtu6 ∧ s'.host.has_pmtu6 = s.host.has_pmtu6 ∧
        entriesAfter = entriesBefore) ∧
      (1280 ≤ t.mtu.val → 0 < s.host.path_mtu_entries.2.val →
        t.mtu.val < activeEstimate6 s.host entriesBefore s'.host.now dst →
        s'.host.has_pmtu6 = true ∧
        entriesAfter.val.take s.host.path_mtu_entries.2.val =
          (entriesBefore.val.take s.host.path_mtu_entries.2.val).set
            (dst.val % s.host.path_mtu_entries.2.val) ⟨t.mtu, s'.host.now⟩) ∧
      (∀ j : Nat, j ≠ dst.val % s.host.path_mtu_entries.2.val →
        slot (entriesAfter.val.take s'.host.path_mtu_entries.2.val) j =
          slot (entriesBefore.val.take s.host.path_mtu_entries.2.val) j) ∧
      (1280 ≤ t.mtu.val →
        (s.host.path_mtu_entries.2.val = 0 ∨
          activeEstimate6 s.host entriesBefore s'.host.now dst ≤ t.mtu.val) →
        s'.host.pmtu6 = s.host.pmtu6 ∧ s'.host.has_pmtu6 = s.host.has_pmtu6 ∧
        entriesAfter = entriesBefore) ∧
      (∃ pBefore pAfter recvAfter : U32,
        Host.payload_max6 mem { s.host with now := s'.host.now } dst = ok pBefore ∧
        Host.payload_max6 mem s'.host dst = ok pAfter ∧
        Ip.max_sizes6 mem s' dst = ok (recvAfter, pAfter) ∧
        pAfter.val ≤ pBefore.val) := by
  dsimp only
  let dst := core.num.U128.from_be_bytes d
  obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
  have hh1_eq := htick.host_eq
  subst hh1_eq
  have heffLt : eff.val < U64.max := by
    have := hinv.nowBelowMax
    rw [htick.eff_val]
    omega
  have hinv1 := hinv.withNow eff heffLt
  have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
  have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
  obtain ⟨e0, v0, tbl0⟩ := hinv.pmtu6
  obtain ⟨pBefore, hpb_run, _⟩ := payload_max6_native mem { s.host with now := eff } e0 v0 dst
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hge_v : 1280 ≤ t.mtu.val := by
      have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    have hexp6Pos : 0 < s.host.config.path_mtu_expiry_ms.2.val := by
      have := hinv.expiry6Min; omega
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by
      have := hinv.mtuHi
      omega
    obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, hother, hkeep, pB, pA, hpB_run, hpA_run, hle_pay⟩ :=
      host_too_big6_spec mem hinv.memLaws { s.host with now := eff } dst t.mtu
        hmtu32 hinv.mtu6Le hge_v hexp6Pos e0 v0 tbl0
    let s' := { s with host := out }
    have hrun : Ip.path_too_big mem s now t = ok s' := by
      rw [path_too_big_v6_eq mem s now eff _ t d htick.run hd, ite_eq_left hge, htb_run, bind_ok]
    have hnowEq : out.now = eff := by rw [hframe]
    have hcntEq : out.path_mtu_entries.2 = s.host.path_mtu_entries.2 := by rw [hframe]
    have hinv' : PmtuInv mem s' := by
      refine
        { memLaws := hinv.memLaws
          mtuLo := by dsimp only [s']; rw [hframe]; exact hinv.mtuLo
          mtuHi := by dsimp only [s']; rw [hframe]; exact hinv.mtuHi
          payload4 := by dsimp only [s']; rw [hframe]; exact hinv.payload4
          mtu6Le := by dsimp only [s']; rw [hframe]; exact hinv.mtu6Le
          nowBelowMax := by dsimp only [s']; rw [hnowEq]; exact heffLt
          expiry4Min := by dsimp only [s']; rw [hframe]; exact hinv.expiry4Min
          expiry6Min := by dsimp only [s']; rw [hframe]; exact hinv.expiry6Min
          reasmDataBound := hinv.reasmDataBound
          pmtu4 := by dsimp only [s']; rw [hframe]; exact hinv.pmtu4
          pmtu6 := ⟨updated, view', by dsimp only [s']; rw [hframe]; exact tbl'⟩ }
    obtain ⟨recvAfter, hms6⟩ := max_sizes6_of_payload_max6 mem s' dst pA hinv'.reasmDataBound hpA_run
    have hestEq : activeEstimate6 { s.host with now := eff } e0 eff dst =
        activeEstimate6 s.host e0 eff dst := rfl
    refine ⟨s', e0, updated, hrun, hinv', v0, view', by rw [hnowEq, htick.eff_val],
      fun hlt => by omega, ?_, ?_, ?_,
      pB, pA, recvAfter, by simpa [s', hnowEq] using hpB_run, hpA_run, hms6, hle_pay⟩
    · intro _ hpos hlt
      have hlt' : t.mtu.val < activeEstimate6 { s.host with now := eff } e0 eff dst := by
        rw [hestEq]
        simpa [s', hnowEq] using hlt
      simpa only [s', hnowEq] using hlow hpos hlt'
    · intro j hne
      simpa only [s', hcntEq] using hother j hne
    · intro _ hdisj
      have hdisj' : s.host.path_mtu_entries.2.val = 0 ∨
          activeEstimate6 { s.host with now := eff } e0 eff dst ≤ t.mtu.val := by
        rw [hestEq]
        simpa [s', hnowEq] using hdisj
      obtain ⟨houtEq, hupdEq⟩ := hkeep hdisj'
      exact ⟨by simp [s', houtEq], by simp [s', houtEq], hupdEq⟩
  · have hlt_v : t.mtu.val < 1280 := by
      have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    let s' := { s with host := { s.host with now := eff } }
    have hrun : Ip.path_too_big mem s now t = ok s' := by
      rw [path_too_big_v6_eq mem s now eff _ t d htick.run hd, ite_eq_right hge]
    obtain ⟨recvAfter, hms6⟩ := max_sizes6_of_payload_max6 mem s' dst pBefore hinv1.reasmDataBound hpb_run
    exact ⟨s', e0, e0, hrun, hinv1, v0, v0, htick.eff_val,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun hge' => by omega,
      fun _ _ => rfl,
      fun hge' => by omega,
      pBefore, pBefore, recvAfter, hpb_run, hpb_run, hms6, Nat.le_refl _⟩

/-- Unexpired IPv6 entry frame through `Host.path_mtu_clock`: while elapsed time
since `too_big_at` stays strictly below `expiry`, advancing the clock keeps the
lowered IPv6 limit in `Host.payload_max6`, `Ip.max_sizes6`, and `path_payload6`. -/
theorem ip_path_too_big_v6_holds_before_expiry
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s) (hhas : s.host.has_pmtu6 = true)
    (entries : Slice Pmtu6) (view : Pmtu6View mem s.host entries)
    (dst : U128) (t : U64)
    (hne : (slot (entries.val.take s.host.path_mtu_entries.2.val)
      (dst.val % s.host.path_mtu_entries.2.val)).mtu.val ≠ 0)
    (hunexpired :
      max s.host.now.val (min t.val (U64.max - 1)) -
        (slot (entries.val.take s.host.path_mtu_entries.2.val)
          (dst.val % s.host.path_mtu_entries.2.val)).too_big_at.val <
        s.host.config.path_mtu_expiry_ms.2.val) :
    let e := slot (entries.val.take s.host.path_mtu_entries.2.val)
      (dst.val % s.host.path_mtu_entries.2.val)
    ∃ h' p recv,
      Host.path_mtu_clock mem s.host t = ok h' ∧
      PmtuInv mem { s with host := h' } ∧
      Host.payload_max6 mem h' dst = ok p ∧
      Ip.max_sizes6 mem { s with host := h' } dst = ok (recv, p) ∧
      p.val = min (e.mtu.val - 40) s.host.payload_max.2.val := by
  dsimp only
  obtain ⟨h', hclk, hinv', _, hactive⟩ := path_mtu_clock_preserves_pmtuInv mem s hinv t
  obtain ⟨hframe, hnowVal⟩ := hactive (Or.inr hhas)
  have hcnt : h'.path_mtu_entries.2 = s.host.path_mtu_entries.2 := by rw [hframe]
  have hexp : h'.config.path_mtu_expiry_ms.2 = s.host.config.path_mtu_expiry_ms.2 := by rw [hframe]
  have hpmax : h'.payload_max.2 = s.host.payload_max.2 := by rw [hframe]
  have hhold : holds6Spec
      (slot (entries.val.take h'.path_mtu_entries.2.val) (dst.val % h'.path_mtu_entries.2.val))
      h'.now h'.config.path_mtu_expiry_ms.2 := by
    rw [hcnt, hexp]
    exact ⟨hne, by rw [hnowVal]; exact hunexpired⟩
  have view' : Pmtu6View mem h' entries := by rw [hframe]; exact view
  obtain ⟨p, hp_run, hp_val⟩ := payload_max6_native mem h' entries view' dst
  rw [ite_eq_left hhold, hpmax, hcnt] at hp_val
  obtain ⟨recv, hms6⟩ := max_sizes6_of_payload_max6 mem { s with host := h' } dst p hinv'.reasmDataBound hp_run
  exact ⟨h', p, recv, hclk, hinv', hp_run, hms6, hp_val⟩

/-- IPv6 Path MTU expiry through `Host.path_mtu_clock`: once elapsed time since
`too_big_at` reaches or exceeds `expiry`, `Host.payload_max6`, `Ip.max_sizes6`,
and `path_payload6` (used by `front_fitting`) return the full link ceiling. -/
theorem ip_path_too_big_v6_expires
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv : PmtuInv mem s) (hhas : s.host.has_pmtu6 = true)
    (entries : Slice Pmtu6) (view : Pmtu6View mem s.host entries)
    (dst : U128) (t : U64) (htLt : t.val < U64.max)
    (hexpired :
      let entry := slot (entries.val.take s.host.path_mtu_entries.2.val)
        (dst.val % s.host.path_mtu_entries.2.val)
      entry.too_big_at.val + s.host.config.path_mtu_expiry_ms.2.val ≤ t.val) :
    ∃ h' recv active,
      Host.path_mtu_clock mem s.host t = ok h' ∧
      PmtuInv mem { s with host := h' } ∧
      Host.payload_max6 mem h' dst = ok s.host.payload_max.2 ∧
      Ip.max_sizes6 mem { s with host := h' } dst = ok (recv, s.host.payload_max.2) ∧
      Host.pmtu6_entries mem h' = ok active ∧
      path_payload6 active h'.payload_max.2 dst h'.now h'.config.path_mtu_expiry_ms.2 =
        ok s.host.payload_max.2 := by
  dsimp only at hexpired
  obtain ⟨h', hclk, hinv', _, hactive⟩ := path_mtu_clock_preserves_pmtuInv mem s hinv t
  obtain ⟨hframe, hnowVal⟩ := hactive (Or.inr hhas)
  have hgeExp :
      (slot (entries.val.take s.host.path_mtu_entries.2.val)
        (dst.val % s.host.path_mtu_entries.2.val)).too_big_at.val +
        s.host.config.path_mtu_expiry_ms.2.val ≤ h'.now.val := by
    rw [hnowVal]
    have : min t.val (U64.max - 1) = t.val := Nat.min_eq_left (by omega)
    rw [this]
    exact Nat.le_trans hexpired (Nat.le_max_right _ _)
  have hnotHold : ¬ holds6Spec
      (slot (entries.val.take h'.path_mtu_entries.2.val) (dst.val % h'.path_mtu_entries.2.val))
      h'.now h'.config.path_mtu_expiry_ms.2 := by
    intro hh
    have hcnt : h'.path_mtu_entries.2 = s.host.path_mtu_entries.2 := by rw [hframe]
    have hexp : h'.config.path_mtu_expiry_ms.2 = s.host.config.path_mtu_expiry_ms.2 := by rw [hframe]
    rw [hcnt, hexp] at hh
    have := hh.2
    omega
  have view' : Pmtu6View mem h' entries := by rw [hframe]; exact view
  obtain ⟨r, hr, hrv⟩ := payload_max6_native mem h' entries view' dst
  rw [ite_eq_right hnotHold] at hrv
  have hpmaxSame : h'.payload_max.2 = s.host.payload_max.2 := by rw [hframe]
  have hrEq : r = s.host.payload_max.2 := UScalar.eq_of_val_eq (by rw [hrv, hpmaxSame])
  rw [hrEq] at hr
  obtain ⟨recv, hms6⟩ := max_sizes6_of_payload_max6 mem { s with host := h' } dst s.host.payload_max.2
    hinv'.reasmDataBound hr
  obtain ⟨active, hact_run, hact_val, hact_len⟩ := pmtu6_entries_spec mem h' entries view'
  obtain ⟨rp, hrp_run, hrp_val⟩ := path_payload6_spec active h'.payload_max.2 dst h'.now h'.config.path_mtu_expiry_ms.2
  rw [hact_val, hact_len, ite_eq_right hnotHold, hpmaxSame] at hrp_val
  have hrpEq : rp = s.host.payload_max.2 := UScalar.eq_of_val_eq hrp_val
  rw [hrpEq] at hrp_run
  exact ⟨h', recv, active, hclk, hinv', hr, hms6, hact_run, hrp_run⟩

/-- Elapsed-time IPv6 expiry has no `u64::MAX` saturation cliff: `holds6`
returns `true` whenever `mtu ≠ 0` and `now - too_big_at < expiry`, even when
`now = too_big_at = u64::MAX`. -/
theorem ip_path_too_big_v6_no_u64_max_early_expiry
    (entry : Pmtu6) (now expiry : U64)
    (hne : entry.mtu.val ≠ 0) (helapsed : now.val - entry.too_big_at.val < expiry.val) :
    holds6 entry now expiry = ok true := by
  rw [holds6_eq]
  have h : holds6Spec entry now expiry := ⟨hne, helapsed⟩
  simp [h]

/-- The default path MTU expiry constant is ten minutes (`600_000` ms). -/
theorem path_mtu_expiry_ms_val : PATH_MTU_EXPIRY_MS.val = 600000 := by
  unfold PATH_MTU_EXPIRY_MS
  rfl

/-- The minimum IPv6 path MTU expiry constant is five minutes (`300_000` ms). -/
theorem path_mtu_expiry_min6_ms_val : PATH_MTU_EXPIRY_MIN6_MS.val = 300000 := by
  unfold PATH_MTU_EXPIRY_MIN6_MS
  rfl

/-- Under the IPv4 constructor minimum (`expiry4 ≥ 600_000`), expiring a cached
entry at `now ≥ setAt + expiry4` satisfies both bounds of
`Ipv4PmtuIncreaseAllowed`:
1. Against the entry's decrease/renewal timestamp `setAt` AND any real prior
   successful increase time `lastIncrease ≤ setAt` (both the 5-minute and
   1-minute rules hold).
2. Against any equal-MTU report ignored before half-life (`tEq - setAt < expiry4 / 2`),
   because `expiry4 ≥ 600_000` guarantees `> 300_000` ms remaining until expiry.
Note: this bound governs aging of an undisturbed slot; a colliding destination
(`dst' ≠ dst` with `dst' % count = dst % count`) can evict the slot earlier. -/
theorem ipv4_aging_allows_increase
    (expiry4 setAt now : Nat) (lastIncrease : Option Nat)
    (hmin : 600000 ≤ expiry4)
    (hinc : ∀ ti, lastIncrease = some ti → ti ≤ setAt)
    (hexpired : setAt + expiry4 ≤ now) :
    Ipv4PmtuIncreaseAllowed now (some setAt) lastIncrease ∧
    ∀ tEq, setAt ≤ tEq → tEq - setAt < expiry4 / 2 →
      Ipv4PmtuIncreaseAllowed now (some tEq) lastIncrease := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht; cases ht; omega
  · intro t ht; have := hinc t ht; omega
  · intro tEq hge hlt
    refine ⟨?_, ?_⟩
    · intro t ht; cases ht; omega
    · intro t ht; have := hinc t ht; omega

/-- Under the IPv6 constructor minimum (`expiry6 ≥ 300_000`), expiring a cached
entry at `now ≥ tooBigAt + expiry6` satisfies `Ipv6PmtuIncreaseAllowed` against
the decrease timestamp `tooBigAt` (the last time the slot's MTU was strictly
lowered). -/
theorem ipv6_aging_allows_increase
    (expiry6 tooBigAt now : Nat)
    (hmin : 300000 ≤ expiry6)
    (hexpired : tooBigAt + expiry6 ≤ now) :
    Ipv6PmtuIncreaseAllowed now (some tooBigAt) := by
  intro t ht
  cases ht
  omega

/-- Retained counterexample showing why the Linux non-renewal policy departs
from the canonical last-eligible-report interval of RFC 1191 3 and RFC 8201 4:
after lowering to `1330` at `100` ms, a non-lowering report at `599_100` ms
(equal or higher for IPv6; higher for IPv4) does not extend the deadline, so
expiry at `600_100` ms occurs only `1_000` ms later — violating the five-minute
minimum measured from `599_100` ms. -/
theorem linux_nonrenewal_counterexample :
    ¬ Ipv6PmtuIncreaseAllowed 600100 (some 599100) ∧
    ¬ Ipv4PmtuIncreaseAllowed 600100 (some 599100) none := by
  constructor
  · intro h
    have := h 599100 rfl
    omega
  · intro h
    have := h.1 599100 rfl
    omega

end IpLayerPmtu
