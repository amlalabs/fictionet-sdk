import IpLayer.Lemmas.LowerPmtu4
import IpLayer.Lemmas.Pmtu6Records
import DatagramsInterface.Effect.Length
import IpLayer.Effect.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem lower_path_plateau_from
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (corrected : U16)
    (plateaus : Std.Array U16 9#usize) (floor : ∀ x ∈ plateaus.val, 68 ≤ (x : U16).val) :
    ∀ (fuel : Nat) (index : Usize), 9 - index.val ≤ fuel →
      ∃ mtu : U16,
        v4.lower_path_loop mem h dst corrected plateaus index =
          Host.lower_pmtu4 mem h dst mtu ∧
        mtu.val = ((plateaus.val.drop index.val |>.map UScalar.val).find?
          (fun p => p < corrected.val)).getD 68 ∧ 68 ≤ mtu.val := by
  have hlen : plateaus.val.length = 9 := by simp
  intro fuel
  induction fuel with
  | zero =>
    intro index remain
    have past : ¬ index < 9#usize := by
      change ¬ index.val < 9
      omega
    refine ⟨68#u16, ?_, ?_, by decide⟩
    · unfold v4.lower_path_loop
      simp [lift, show ¬ index.val < 9 from past]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ fuel ih =>
    intro index remain
    by_cases live : index < 9#usize
    · have below : index.val < 9 := live
      obtain ⟨p, hp, hval⟩ := ok_of_spec (Array.index_usize_spec plateaus index
        (by simpa [Array.length] using below))
      have hidx : index.val < plateaus.val.length := by omega
      have drop : plateaus.val.drop index.val = p :: plateaus.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons hidx, hval]
      by_cases take : p < corrected
      · refine ⟨p, ?_, ?_, ?_⟩
        · unfold v4.lower_path_loop
          simp [lift, below, hp, show p.val < corrected.val from take]
        · have lt : p.val < corrected.val := take
          simp [drop, lt]
        · rw [hval]
          exact floor _ (List.getElem_mem hidx)
      · obtain ⟨next, hn, hnv⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hnext : next.val = index.val + 1 := hnv
        obtain ⟨mtu, run, value, bound⟩ := ih next (by omega)
        refine ⟨mtu, ?_, ?_, bound⟩
        · unfold v4.lower_path_loop
          simp [lift, below, hp, show ¬ p.val < corrected.val from take, hn, run]
        · have nlt : ¬ p.val < corrected.val := take
          simpa [drop, List.find?_cons, nlt, hnext] using value
    · refine ⟨68#u16, ?_, ?_, by decide⟩
      · unfold v4.lower_path_loop
        simp [lift, show ¬ index.val < 9 from live]
      · have nlt : ¬ index.val < 9 := live
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl

/-- Search the configured legacy MTU plateaus down to the IPv4 minimum. -/
theorem lower_path_plateau
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32) (corrected : U16) :
    ∃ mtu : U16,
      v4.lower_path_loop mem h dst corrected
        (Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16,
          1492#u16, 1006#u16, 508#u16, 296#u16]) 0#usize =
        Host.lower_pmtu4 mem h dst mtu ∧
      mtu.val = ([32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296].find?
        (fun p => p < corrected.val)).getD 68 ∧ 68 ≤ mtu.val := by
  let plateaus : Std.Array U16 9#usize :=
    Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16,
      1492#u16, 1006#u16, 508#u16, 296#u16]
  have floor : ∀ x ∈ plateaus.val, 68 ≤ (x : U16).val := by
    intro x hx
    simp [plateaus, Array.make_val] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hvalues : plateaus.val.map UScalar.val =
      [32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296] := by
    simp only [plateaus, Array.make_val, List.map_cons, List.map_nil]
    rfl
  obtain ⟨mtu, run, value, bound⟩ :=
    lower_path_plateau_from mem h dst corrected plateaus floor 9 0#usize (by decide)
  exact ⟨mtu, run, by simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hvalues] using value, bound⟩

/-- The IPv4 receive limit is the data one reassembly slot holds, or the
payload the link carries whole when that is more, at most 65,515 octets; the
send limit uses the cache entry for the remote address when the entry matches
and has not expired. -/
theorem max_sizes4_native
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (query : U32 × U32 × U8)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (entries : Slice PathMtu4) (view : Pmtu4View mem s.host entries) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      ans.1.val = min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 ∧
      ans.2.val =
        if holds4 (pathSlot4 entries s.host.path_mtu_entries.1.val query.2.1) query.2.1
            s.host.now s.host.config.path_mtu_expiry_ms.1 then
          min (s.host.config.mtu.val - 20) ((pathSlot4 entries s.host.path_mtu_entries.1.val query.2.1).mtu.val - 20)
        else s.host.config.mtu.val - 20 := by
  -- The receive size does not need the MTU bounds: it is capped at 65,515 octets.
  have _ := hlo
  have _ := hhi
  have hlenMax : LENGTH_MAX = 65535#usize := IpEffect.LENGTH_MAX_eq
  have hhdr4 : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq
  obtain ⟨r, hr, hrv⟩ := payload_max4_native mem s.host entries view query.2.1
  obtain ⟨reassembly, hlen, hlenv⟩ := DatagramsEffect.length_val s.reasm.data_max
  obtain ⟨d, hd, hdv, -⟩ :=
    ok_of_spec (UScalar.sub_spec (x := (65535#usize : Usize)) (y := 20#usize) (by scalar_tac))
  have h20 : (20#usize : Usize).val = 20 := rfl
  have h65535 : (65535#usize : Usize).val = 65535 := rfl
  rw [h65535, h20] at hdv
  rcases query with ⟨src, dst, tos⟩
  dsimp only at hr hrv
  rcases hp : s.host.payload_max with ⟨link, other⟩
  have hlink : link.val = s.host.config.mtu.val - 20 := by rw [← hpayload, hp]
  let receive := if reassembly > link then reassembly else link
  have hreceive : (if reassembly > link then ok reassembly else ok link) = ok receive := by
    by_cases h : reassembly > link <;> simp [receive, h]
  let cap : U32 := UScalar.cast .U32 d
  have hcap : cap.val = 65515 := by
    have hlt : 65515 < 2 ^ UScalarTy.U32.numBits := by decide
    simp only [cap]
    rw [UScalar.cast_val_eq, hdv, Nat.mod_eq_of_lt hlt]
  let receive1 := if receive > cap then cap else receive
  have hreceive1 : (if receive > cap then ok cap else ok receive) = ok receive1 := by
    by_cases h : receive > cap <;> simp [receive1, h]
  have hrun : Ip.max_sizes4 mem s now (src, dst, tos) = ok (receive1, r) := by
    unfold Ip.max_sizes4
    rw [hlenMax, hhdr4, hp]
    simp only [Std.uncurry_apply_pair]
    rw [hlen, bind_ok, hreceive, bind_ok, hd, bind_ok, lift, bind_ok, hreceive1, bind_ok, hr, bind_ok]
  have hrecv : receive.val = max reassembly.val link.val := by
    simp only [receive]
    split_ifs with h
    · have : link.val < reassembly.val := h
      omega
    · have : ¬ link.val < reassembly.val := h
      omega
  have hrecv1 : receive1.val = min receive.val 65515 := by
    simp only [receive1]
    split_ifs with h
    · have : cap.val < receive.val := h
      omega
    · have : ¬ cap.val < receive.val := h
      omega
  refine ⟨(receive1, r), hrun, ?_, by rw [hrv, hpayload]⟩
  show receive1.val = _
  rw [hrecv1, hrecv, hlenv, hlink]
  omega

/-- A successful transport query reads its send ceiling from the IPv4 cache. -/
theorem max_sizes4_send_result {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {src dst : U32} {tos : U8}
    {sizes : U32 × U32} (run : Ip.max_sizes4 mem s now (src, dst, tos) = ok sizes) :
    Host.payload_max4 mem s.host dst = ok sizes.2 := by
  unfold Ip.max_sizes4 at run
  rcases hp : s.host.payload_max with ⟨link, other⟩
  rw [hp] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, cache, run⟩ := Library.bind_ok_inv run
  obtain rfl := Result.ok_injective run
  exact cache

/-- The native query answers the IPv4 maximum-size rule under the cache
reading at `s.host.now`. The caller establishes the floor of each occupied slot. -/
theorem max_sizes4_observed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (query : U32 × U32 × U8)
    (cfg : HostConfig) (paths : HostPaths)
    (hlo : 576 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (hrcv : cfg.emtu4 = min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 + 20)
    (hsnd : paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
      s.host.config.mtu.val)
    (entries : Slice PathMtu4) (view : Pmtu4View mem s.host entries)
    (floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → min 552 s.host.config.mtu.val ≤ row.mtu.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.MaxSizesWithPmtu4 cfg paths
        (ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now s.host.config.path_mtu_expiry_ms.1)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val := by
  obtain ⟨ans, hquery, hr, hs⟩ := max_sizes4_native mem s now query hlo hhi hpayload entries view
  refine ⟨ans, hquery, rfl, ?_, ?_⟩
  · change ans.1.val + 20 = cfg.emtu4
    omega
  · change ans.2.val + 20 =
      (ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now s.host.config.path_mtu_expiry_ms.1).limit
        (paths.sendLimit cfg
          ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩)
        (addr4 (natBytes 4 query.2.1.val))
    rw [hsnd, addr4_natBytes, ipv4CacheAt_limit, hs]
    split
    · rename_i h
      have := pathSlot4_floor entries _ _ floor h.1
      omega
    · omega

/-- The IPv6 MTU uses the last accepted link value, or the configured initial value. -/
def hostMtu6
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if h.link_mtu6 = 0#u32 then h.config.mtu.val else h.link_mtu6.val

theorem host_mtu6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ m, Host.mtu6 mem h = ok m ∧ m.val = hostMtu6 h := by
  by_cases hv : h.link_mtu6 = 0#u32
  · exact ⟨h.config.mtu, by simp [Host.mtu6, hv], by simp [hostMtu6, hv]⟩
  · exact ⟨UScalar.cast .Usize h.link_mtu6, by simp [Host.mtu6, hv],
      by simpa only [hostMtu6, hv, ↓reduceIte] using U32.cast_Usize_val_eq h.link_mtu6⟩

/-- The IPv6 cache is disabled when no buckets are configured. -/
theorem too_big6_disabled
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (d : U128) (mtu : U32)
    (disabled : h.path_mtu_entries.2.val = 0) :
    Host.too_big6 mem h now d mtu = ok h := by
  rcases capacity : h.path_mtu_entries with ⟨count4, count6⟩
  have zero : count6.val = 0 := by simpa [capacity] using disabled
  simp [Host.too_big6, capacity, zero]

/-- The effective IPv6 path estimate at `now`, falling back to the link MTU
when the selected bucket is empty or expired. -/
def activeEstimate6 (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entries : Slice Pmtu6) (now : U64) (d : U128) : Nat :=
  let entry := slot (entries.val.take h.path_mtu_entries.2.val) (d.val % h.path_mtu_entries.2.val)
  if holds6Spec entry now h.config.path_mtu_expiry_ms.2 then entry.mtu.val else hostMtu6 h

/-- A Packet Too Big updates the selected IPv6 bucket only when the reported MTU
is strictly below the current active estimate (treating expired entries as the
link MTU); equal or larger reports leave the host and its timestamp untouched. -/
structure TooBig6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (d : U128) (mtu : U32)
    (entries : Slice Pmtu6) (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (updated : Slice Pmtu6) : Prop where
  run : Host.too_big6 mem h now d mtu = ok out
  frame : out = { h with pmtu6 := out.pmtu6, has_pmtu6 := out.has_pmtu6 }
  view : Pmtu6View mem out updated
  lowered : mtu.val < activeEstimate6 h entries now d →
    out.has_pmtu6 = true ∧
    updated.val.take h.path_mtu_entries.2.val =
      (entries.val.take h.path_mtu_entries.2.val).set (d.val % h.path_mtu_entries.2.val) ⟨mtu, now⟩
  other_slots : ∀ j : Nat, j ≠ d.val % h.path_mtu_entries.2.val →
    slot (updated.val.take h.path_mtu_entries.2.val) j =
      slot (entries.val.take h.path_mtu_entries.2.val) j
  unchanged : activeEstimate6 h entries now d ≤ mtu.val →
    out = h ∧ updated = entries

theorem too_big6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (d : U128) (mtu : U32)
    (hmtu : h.config.mtu.val < 2 ^ 32) (positive : 0 < h.path_mtu_entries.2.val)
    (entries : Slice Pmtu6) (view : Pmtu6View mem h entries) :
    ∃ out updated, TooBig6Post mem h now d mtu entries out updated := by
  obtain ⟨linkMtu, hlink, linkVal⟩ := host_mtu6_spec mem h
  have linkBound : linkMtu.val < 2 ^ 32 := by
    rw [linkVal]
    unfold hostMtu6
    split
    · exact hmtu
    · exact h.link_mtu6.hBounds
  let count := h.path_mtu_entries.2
  obtain ⟨rem, hash, indexVal⟩ := bucket6_spec d count positive
  let index := UScalar.cast .Usize rem
  have slotEq : index.val = d.val % count.val := indexVal
  have indexInCache : index.val < count.val := by rw [slotEq]; exact Nat.mod_lt _ positive
  have indexInArena := Nat.lt_of_lt_of_le indexInCache view.fits
  obtain ⟨e, read, value⟩ := ok_of_spec (Slice.index_usize_spec entries index indexInArena)
  have inSlot : e = slot (entries.val.take count.val) index.val := by
    rw [value, slot, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt indexInCache,
      List.getElem?_eq_getElem indexInArena]
    rfl
  let expiry := h.config.path_mtu_expiry_ms.2
  let est : U32 := if holds6Spec e now expiry then e.mtu else UScalar.cast .U32 linkMtu
  have estVal : est.val = activeEstimate6 h entries now d := by
    unfold activeEstimate6
    change est.val = if holds6Spec (slot (entries.val.take count.val) (d.val % count.val)) now expiry
      then (slot (entries.val.take count.val) (d.val % count.val)).mtu.val else hostMtu6 h
    rw [← slotEq, ← inSlot]
    by_cases hlive : holds6Spec e now expiry
    · simp [est, hlive]
    · simp only [est, hlive, ↓reduceIte, UScalar.cast_val_eq]
      change linkMtu.val % 2 ^ 32 = hostMtu6 h
      rw [Nat.mod_eq_of_lt linkBound, linkVal]
  rcases capacity : h.path_mtu_entries with ⟨count4, count6⟩
  rcases expiries : h.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
  have enabled : count6 ≠ 0#usize := fun hz => by
    have : count6.val = 0 := by rw [hz]; rfl
    have hpos : 0 < count6.val := by simpa [capacity] using positive
    omega
  have hashRun : d % UScalar.cast .U128 count6 = ok rem := by simpa [count, capacity] using hash
  have hhold : holds6 e now exp6 = ok (decide (holds6Spec e now expiry)) := by
    simpa [expiry, expiries] using holds6_eq e now exp6
  have hpre : Host.too_big6 mem h now d mtu =
      (if mtu >= est then ok h
       else do
         let (s1, as_mut_back) ← mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst.as_mut h.pmtu6
         let s2 ← Slice.update s1 index ({ mtu := mtu, too_big_at := now } : Pmtu6)
         ok { h with pmtu6 := as_mut_back s2, has_pmtu6 := true }) := by
    have hestRun : (if decide (holds6Spec e now expiry) = true then ok e.mtu else ok (UScalar.cast .U32 linkMtu)) =
        (ok est : Result U32) := by
      by_cases hlive : holds6Spec e now expiry <;> simp [est, hlive]
    unfold Host.too_big6
    simp only [capacity, Std.uncurry_apply_pair, enabled, ↓reduceIte, hlink, lift, bind_ok, hashRun,
      ← show index = UScalar.cast .Usize rem from rfl, view.read, read, expiries, hhold, hestRun]
  by_cases hge : mtu >= est
  · have hgeVal : activeEstimate6 h entries now d ≤ mtu.val := by
      have : est.val ≤ mtu.val := hge
      omega
    refine ⟨h, entries, ?_, rfl, view, fun hlt => by omega, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    rw [hpre, ite_eq_left hge]
  · have hltVal : mtu.val < activeEstimate6 h entries now d := by
      have : ¬ est.val ≤ mtu.val := hge
      omega
    obtain ⟨arena, back, law⟩ := laws.lawP6.fields_at h.pmtu6
    have eq := law.ref_eq.symm.trans view.read
    rw [ok.injEq] at eq
    subst arena
    let row : Pmtu6 := ⟨mtu, now⟩
    obtain ⟨updated, update, updateEq⟩ := ok_of_spec (Slice.update_spec entries index row indexInArena)
    have sameSize : updated.length = entries.length := by rw [updateEq]; simp
    let out := { h with pmtu6 := back updated, has_pmtu6 := true }
    have htake : updated.val.take h.path_mtu_entries.2.val =
        (entries.val.take h.path_mtu_entries.2.val).set (d.val % h.path_mtu_entries.2.val) ⟨mtu, now⟩ := by
      change updated.val.take count.val = (entries.val.take count.val).set (d.val % count.val) ⟨mtu, now⟩
      rw [updateEq, Slice.set_val_eq, ← slotEq, List.take_set]
    refine ⟨out, updated, ?_, rfl, ?_, fun _ => ⟨rfl, htake⟩, ?_, fun hge' => by omega⟩
    · rw [hpre, ite_eq_right hge]
      simp only [law.mut_eq, bind_ok, Std.uncurry_apply_pair, update, out, row]
    · exact ⟨law.back_ref updated sameSize, by simpa [out, sameSize] using view.fits, by simp [out]⟩
    · intro j hne
      rw [htake, slot_set_ne _ (Ne.symm hne)]

end IpLayerPmtu
