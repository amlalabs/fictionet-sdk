import IpLayer.Effect.PathPayload6
import IpLayer.Effect.Pmtu6Entries
import FictionetLayerIp.Groups.Host_payload_max6
import FictionetLayerIp.Groups.path_payload6

/-! Read the IPv6 send payload ceiling and its owed-queue correspondence. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What fits the path does not depend on the messages owed. -/
theorem payload_max6_with_icmp (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U128) :
    Host.payload_max6 mem { host with icmp } dst = Host.payload_max6 mem host dst := by
  unfold Host.payload_max6 Host.pmtu6_entries
  rfl

/-- IPv6 output uses the selected unexpired bucket, subject to the current link ceiling. -/
theorem payload_max6_native (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) (dst : U128) :
    let count := host.path_mtu_entries.2.val
    let entry := slot (entries.val.take count) (dst.val % count)
    ∃ r, Host.payload_max6 mem host dst = ok r ∧
      r.val = if holds6Spec entry host.now host.config.path_mtu_expiry_ms.2
        then min (entry.mtu.val - 40) host.payload_max.2.val
        else host.payload_max.2.val := by
  dsimp only
  rcases payload : host.payload_max with ⟨v4, v6⟩
  cases learned : host.has_pmtu6 with
  | false =>
    have noEstimate :
        (slot (entries.val.take host.path_mtu_entries.2.val)
          (dst.val % host.path_mtu_entries.2.val)).mtu.val = 0 := by
      unfold slot
      rw [List.getD_eq_getElem?_getD]
      cases selected : (entries.val.take host.path_mtu_entries.2.val)[dst.val % host.path_mtu_entries.2.val]? with
      | none => rfl
      | some row =>
        change row.mtu.val = 0
        rw [view.empty learned row (List.mem_of_getElem? selected)]
        rfl
    exact ⟨v6, by simp [Host.payload_max6, payload, learned], by simp [holds6Spec, noEstimate]⟩
  | true =>
    obtain ⟨active, read, prefixVal, count⟩ := pmtu6_entries_spec mem host entries view
    rcases expiries : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    obtain ⟨r, run, value⟩ := path_payload6_spec active v6 dst host.now exp6
    refine ⟨r, by simp [Host.payload_max6, payload, learned, read, expiries, run], ?_⟩
    rw [prefixVal, count] at value
    exact value

/-- The owed queue reads only buckets that may contain a learned estimate.
When no IPv6 path MTU has been learned, `path_payload6` returns the link
ceiling at every clock `now'`. -/
theorem owed_cache6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : Slice Pmtu6)
    (view : Pmtu6View mem host entries) :
    let count := if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize
    ∃ active,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := count } = ok active ∧
      (∀ dst, path_payload6 active host.payload_max.2 dst host.now host.config.path_mtu_expiry_ms.2 =
        Host.payload_max6 mem host dst) ∧
      (host.has_pmtu6 = false → ∀ dst now',
        path_payload6 active host.payload_max.2 dst now' host.config.path_mtu_expiry_ms.2 =
          Host.payload_max6 mem host dst) := by
  dsimp only
  cases learned : host.has_pmtu6
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨active, read, _, size⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } entries (Nat.zero_le _))
    refine ⟨active, read, ?_, ?_⟩
    · intro dst
      rcases payload : host.payload_max with ⟨v4, v6⟩
      have empty : active.length = 0 := size
      simp [Host.payload_max6, payload, learned, path_payload6_empty, empty]
    · intro _ dst now'
      rcases payload : host.payload_max with ⟨v4, v6⟩
      have empty : active.length = 0 := size
      simp [Host.payload_max6, payload, learned, path_payload6_empty, empty]
  · simp only [↓reduceIte]
    obtain ⟨active, run, _, _⟩ := pmtu6_entries_spec mem host entries view
    have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := host.path_mtu_entries.2 } = ok active := by
      simpa [pmtu6_entries_eq, view.read, bind_ok] using run
    refine ⟨active, read, ?_, fun h => by cases h⟩
    intro dst
    rcases payload : host.payload_max with ⟨v4, v6⟩
    rcases expiries : host.config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    simp [Host.payload_max6, payload, learned, run, expiries]

end IpLayerPmtu
